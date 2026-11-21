#!/usr/bin/env python3
"""Render the fixed scalar determinant updates used by a BIIR proof stage."""

import argparse
from fractions import Fraction
import sys

from port_n10_biir_signs import ROOT, NAMESPACE, LABELS, EDGES, HULL, lean_bracket

sys.path.insert(0, str(ROOT / "n10" / "hand"))
from audit_c1_iirtt_lifted import SIX_AREAS
from c1_iirtt_tables import Tables
from n6_contact_rows import RegionGeometry


SOURCE = ROOT / "n10" / "hand" / "N6_BIIR_CORE_TABLES"
DEST = ROOT / "Heilbronn" / "Ten" / "SixBoundary" / "LowerUpperPairSide" / "AreaTables"


def rat(x):
    x = Fraction(x)
    return "(" + str(x) + ")"


def flag(b):
    return "true" if b else "false"


def args(word):
    return " ".join(str(LABELS.index(v)) for v in word)


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def wrapped(items, width):
    return ",\n   ".join(", ".join(items[i:i + width]) for i in range(0, len(items), width))


def proof_list(items):
    if not items:
        return "List.forall_mem_nil _"
    return f"⟨{wrapped(items,1)},List.forall_mem_nil _⟩"


def scalar_slice(area, requested=None):
    """Keep the transitive dependencies of the contradiction or exported endpoints."""
    end = area["end"]
    if end:
        if end.get("kind") in ("bary_zero","bary_budget"):
            outputs = end["sources"]
        elif "kind" not in end:
            outputs = [end["lower"], end["upper"]]
        else:
            raise ValueError(end["kind"])
    else:
        last = {(v["triangle"], v["side"]): ref for ref, v in area["initial"].items()}
        last.update({(v["triangle"], v["side"]): v["id"] for v in area["updates"]})
        outputs = [last[t, side] for t in area["final"] for side in ("lo", "hi")
                   if requested is None or (t,side) in requested]
        if requested is not None:
            assert len(outputs) == len(requested)
    required = set(outputs)
    updates = []
    for step in reversed(area["updates"]):
        if step["id"] in required:
            updates.append(step)
            required.update(step["sources"])
    initial = {key: value for key, value in area["initial"].items() if key in required}
    assert required <= set(initial) | {row["id"] for row in updates}
    return initial, list(reversed(updates)), outputs


def endpoint(entry):
    return (f"⟨areaIndex {lean_bracket(entry['triangle'])},"
            f"{flag(entry['side'] == 'lo')},{rat(entry['value'])}⟩")


def box_polynomial(word, orient):
    return lean_list(f"({rat(c * orient)},{lean_list(map(str, monomial))})"
                     for monomial, c in SIX_AREAS[word].items())


def seed_proof(entry, signs):
    t, value, witness = [entry[n] for n in ("triangle", "value", "witness")]
    orientation = RegionGeometry.sign(signs, t)
    assert orientation in (-1, 1)
    sg, lower = flag(orientation == 1), entry["side"] == "lo"
    if witness[0] == "cost":
        assert lower
        ps = lean_list(str(LABELS.index(p)) for p in witness[1])
        return (f"UpperPairSidePair.cost_seed S.domain hs {lean_bracket(t)} {sg} {ps} {rat(value)}"
                " (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)")
    if witness[0] == "biir_right_cap":
        assert not lower and t in ("BCE", "EFS", "ACS")
        cap = {"BCE":"S.right_cap_ceilings.1", "EFS":"S.right_cap_ceilings.2", "ACS":"S.acs_ceiling"}[t]
        return (f"UpperPairSidePair.cap_seed hs {lean_bracket(t)} {sg} {rat(value)}"
                " (by decide) (by decide +kernel) (by\n"
                f"        have hc := {cap}\n"
                "        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢\n"
                "        unfold sarea at hc ⊢\n"
                "        linarith only [hc])")
    if witness[0] == "biir_core_contact_cap":
        assert not lower and orientation == 1
        axis, side, field = {"ABF":(4,2,"1"), "ABE":(3,2,"2.1"), "AEF":(0,1,"2.2.1"),
                             "BEF":(1,1,"2.2.2.1"), "EFH":(3,1,"2.2.2.2.1"),
                             "CEF":(4,1,"2.2.2.2.2")}[t]
        return (f"UpperPairSidePair.cap_seed hs {lean_bracket(t)} true {rat(value)}"
                " (by decide) (by decide +kernel) (by\n"
                f"        have hc := S.contact_caps.{field}\n"
                f"        have hb := (hbox {axis}).{side}\n"
                "        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢\n"
                "        linarith only [hb,hc])")
    assert witness[0] == ("box_min" if lower else "box")
    poly = box_polynomial(t, -orientation if lower else orientation)
    return (f"box_seed hbox hs {lean_bracket(t)} {sg} {flag(lower)}\n"
            f"      {poly} {rat(value)} (by decide) (by decide +kernel) (by decide +kernel)\n"
            "      (by\n"
            "        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]\n"
            "        all_goals ring)\n"
            "      (by decide +kernel)")


def equation(item, out, signs):
    kind, *relation = item["rel"]
    witness = item["witness"]
    tag = witness[0]
    t, lower = out["triangle"], out["side"] == "lo"
    sign = lambda word: RegionGeometry.sign(signs, word)
    if kind == "fan":
        _, outer, point = witness
        positive = (sign(outer) > 0) == ((t == outer) == lower)
        return f".fan {lean_bracket(outer)} {args(point)}", flag(positive)
    if kind == "plu":
        a, b, c, d, e = witness[1]
        products = [(a+b+c, a+d+e, 1), (a+b+d, a+c+e, -1), (a+b+e, a+c+d, 1)]
        coefficient = next(s * sign(x) * sign(y) for x, y, s in products
                           if t in (RegionGeometry.key(x), RegionGeometry.key(y)))
        return f".plucker ⟨{args(witness[1]).replace(' ', ',')}⟩", flag((coefficient > 0) == lower)
    if tag == "affine_quad":
        return f".affine ({args(witness[1]).replace(' ', ',')})", flag(witness[2] > 0)
    if tag == "six":
        i, j, a, b, c, p = witness[1]
        products = [(a+b+c,i+j+p,1),(p+b+c,i+j+a,-1),(a+p+c,i+j+b,-1),(a+b+p,i+j+c,-1)]
        coefficient = next(s * sign(x) * sign(y) for x,y,s in products
                           if len(set(x)) == len(set(y)) == 3 and
                           t in (RegionGeometry.key(x), RegionGeometry.key(y)))
        return f".six {args(witness[1])}", flag((coefficient > 0) == lower)
    raise ValueError((tag, relation))


def linear_relation(item, signs):
    kind, terms, rhs = item["rel"]
    assert kind == "linear"
    tag, *w = item["witness"]
    sgn = lambda word: RegionGeometry.sign(signs, word)
    literal = lean_list([f"({rat(-Fraction(rhs))},[])"] + [
        f"({rat(Fraction(c) * sgn(t))},[{lean_bracket(t)}])" for t,c in terms.items()
    ])
    if tag == "n6_order":
        projection = {"ea":"1", "he":"2.1", "fb":"2.2.1", "cf":"2.2.2"}[w[0]]
        proof = f"S.contact_orders.{projection}"
    elif tag == "central_quad_cap":
        proof = f"S.central_quad_ceilings.{'1' if tuple(w) == ('HCE', 'HEF') else '2'}"
    elif tag == "biir_triangle_spread":
        tri, pair, isolated = w
        i = tri.index(isolated)
        tri = tri[i:] + tri[:i]
        if sgn(tri) < 0:
            tri = tri[0] + tri[2] + tri[1]
        if sgn(tri[0] + pair) > 0:
            pair = pair[::-1]
        proof = (f"triangle_spread_of_signs S.domain hs {args(tri+pair)} (by decide)"
                 + " (by decide +kernel)" * 5)
    elif tag == "biir_pentagon_area":
        hull, pair = w
        if sgn(hull[:3]) < 0:
            hull = hull[::-1]
        proof = f"(pentagon_occupancy_of_signs S.domain hs {args(hull+pair)}" + " (by decide +kernel)"*4 + ").1"
    elif tag == "biir_core_quad_cap":
        hull, _ = w
        field = {"ABEF":"1", "CFHS":"2.1", "EFHS":"2.2"}["".join(sorted(hull))]
        proof = f"(S.contact_quad_caps hbox).{field}"
    elif tag == "biir_core_quad_spread":
        hull, diagonal, cap_source = w
        diag = set(hull[diagonal::2])
        if sgn(hull[:3]) < 0:
            hull = hull[::-1]
        if set(hull[1::2]) != diag:
            hull = hull[1:]+hull[:1]
        a,b,c,d = hull
        sd,sa = flag(sgn(b+d+'Q')>0),flag(sgn(a+c+'Q')>0)
        proof = (f"(quad_diagonal_of_signs S.domain hs {args(hull+'QR')} {sd} {sa}"
                 + " (by decide +kernel)"*5 + ")")
        if cap_source is None:
            proof += ".1"
        else:
            if cap_source[0]=='container_quad':
                assert "".join(sorted(hull)) == 'CEFH'
                cap = "S.central_quad_ceilings.1"
            else:
                field = {"ABEF":"1", "CFHS":"2.1", "EFHS":"2.2"}["".join(sorted(hull))]
                cap = f"(S.contact_quad_caps hbox).{field}"
            proof += (f".2 (by\n      have hc := {cap}\n"
                      "      norm_num [Box.lower,Box.upper,box,max_def,pointAt,cloud,sarea] at hc ⊢\n"
                      "      linarith only [hc])")
    else:
        raise ValueError(tag)
    return literal, proof


def support_relation(item, signs):
    kind, x, y, z, k = item["rel"]
    assert kind == "support"
    tag, hull, *detail = item["witness"]
    k = Fraction(k)
    sgn = lambda word: RegionGeometry.sign(signs, word)
    literal = lean_list([
        f"({rat(sgn(x)*sgn(y))},[{lean_bracket(x)},{lean_bracket(y)}])",
        f"({rat(-k*sgn(x))},[{lean_bracket(x)}])",
        f"({rat(k*sgn(z))},[{lean_bracket(z)}])",
    ])
    if tag == "support_pent":
        named = " ".join(f"({v} := {args(p)})" for v,p in zip("abcde",hull))
        proof = (f"S.domain.pentagon_support hs {named} (sg := {flag(sgn(hull[:3]) > 0)})"
                 " (by decide) (by decide +kernel)")
    elif tag == "biir_pentagon_support":
        if sgn(hull[:3]) < 0:
            hull = hull[::-1]
        proof = f"(pentagon_occupancy_of_signs S.domain hs {args(hull+detail[0])}" + " (by decide +kernel)"*4 + ").2"
    elif tag == "pentagon_initial":
        return literal, initial_pentagon(hull, *detail, signs)
    elif tag == "support_quad":
        occupants, rate = detail
        a,b,c,d = hull
        orient = sgn(hull[:3])
        ps = lean_list(str(LABELS.index(p)) for p in occupants)
        sg = flag(orient > 0)
        standard = {"29/5":0,"1142/125":1,"299/31":2}
        if rate in standard:
            named = " ".join(f"({v} := {args(p)})" for v,p in zip("abcd",hull))
            proof = (f"S.domain.quad_support hs {named} (sg := {sg}) (ps := {ps})"
                     f" (i := {standard[rate]}) (by decide +kernel)")
        else:
            def occupants_in(u,v,w):
                return [LABELS.index(p) for p in occupants
                        if all(sgn(t+p)==orient for t in (u+v,v+w,w+u))]
            zs,ws = occupants_in(a,c,d),occupants_in(b,c,d)
            k,l = [(1,3,Fraction(694,93))[len(ps)] for ps in (zs,ws)]
            proof = (f"opposite_triangle_support S.domain hs {args(hull)} {sg} {ps}"
                     f" {lean_list(map(str,zs))} {lean_list(map(str,ws))} {rat(rate)} {rat(k)} {rat(l)}"
                     + " (by decide +kernel)"*3 + " (by norm_num)"*3
                     + " (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])"*2)
    else:
        raise ValueError(tag)
    return literal, proof


def quad_relation(item, signs):
    _, x, y, cost = item["rel"]
    _, hull, occupants = item["witness"]
    sgn = lambda word: RegionGeometry.sign(signs, word)
    if sgn(hull[:3]) < 0:
        hull = hull[::-1]
    q = "(" + args(hull).replace(" ", ",") + ")"
    ps = lean_list(str(LABELS.index(p)) for p in occupants)
    terms = lean_list(f"({rat(co)},[{lean_bracket(t)}])" for co,t in [(sgn(x),x), (sgn(y),y)])
    terms = terms[:-1] + f", ({rat(-Fraction(cost))},[])]"
    proof = f"S.domain.quad_checked hs (q := {q}) (ps := {ps}) (by decide +kernel)"
    return terms, proof


def initial_pentagon(hull, floors, endpoints, gain, signs, use_export=False):
    """Get the support coefficient from the three recorded ear floors and a diagonal gap."""
    from port_n10_biir_deductions import determinant

    sgn = lambda word: RegionGeometry.sign(signs, word)
    if sgn(hull[:3]) < 0:
        hull = hull[::-1]
        floors = floors[::-1]
    a,b,c,d,e = hull

    def endpoint_read(row, name):
        t, side, value, witness = row
        data = dict(triangle=t, side=side, value=value, witness=witness)
        seed = (f"exported_hold S hbox hs ({endpoint(data)} : Endpoint) (by decide +kernel)"
                if use_export else seed_proof(data, signs))
        t_args = f"{lean_bracket(t)} {flag(sgn(t) > 0)}"
        return f"""  have {name} := {seed}
  simp [Endpoint.Holds] at {name}
  rw [← signed_areaVars_index {t_args} hs (by decide) (by decide +kernel)] at {name}
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at {name}
"""

    proof = f"""by
      have hp := pentagon_convex_of_signs hs (a := {args(a)}) (b := {args(b)})
        (c := {args(c)}) (d := {args(d)}) (e := {args(e)}) (by decide +kernel)
"""
    roots = []
    for i,(row, ear) in enumerate(zip(floors,(a+b+c,b+c+d,c+d+e))):
        assert row[0] == RegionGeometry.key(ear)
        root = rat(row[4])
        roots.append(root)
        proof += "".join("    " + line + "\n" for line in endpoint_read(row[:4],f"he{i}").splitlines())
        proof += f"""      have h{i} : ({root} : ℝ)^2 ≤ {determinant(ear)} := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he{i}]
"""
    if Fraction(gain) > 0:
        lower, upper = endpoints[:2] if Fraction(endpoints[0][2])-Fraction(endpoints[1][2]) == Fraction(gain) else endpoints[2:]
        for row,name in ((lower,"hl"),(upper,"hu")):
            proof += "".join("    " + line + "\n" for line in endpoint_read(row,name).splitlines())
        proof += f"""      have hg : {rat(gain)} ≤ {determinant(a+b+e)} - {determinant(a+b+d)} := by
        norm_num [pointAt,cloud,sarea]
        linarith only [hl,hu]
"""
        gap = "(fun _ => hg)"
    else:
        gap = "(fun hd => hd.le)"
    proof += (f"      exact PentagonSupport.ear_product_bound hp (u := {roots[0]}) (v := {roots[1]})\n"
              f"        (w := {roots[2]}) (g := {rat(gain)}) h0 h1 h2 (by norm_num) {gap}")
    return proof


def write_area_stage(edges, node, stage_index, requested=None, tables=None):
    tables = tables or Tables(SOURCE / edges)
    stage = tables.node(node)[0][stage_index]
    fast = edges == "CS_FH"
    replay_module = "FastAreaReplay" if fast else "AreaReplay"
    replay_name = "replayFast" if fast else "replay"
    area = stage["area"] or dict(initial={}, updates=[], final={}, end=None)
    signs = stage["signs"]
    initial, updates, outputs = scalar_slice(area,requested)
    seeds = list(reversed([endpoint(entry) for entry in initial.values()]))
    seed_proofs = list(reversed([seed_proof(entry, signs) for entry in initial.values()]))
    ledger = list(initial)
    relations = {}
    groups = []
    segment, bounds = [], []
    for step in updates:
        rel = area["relations"][step["relation"]]
        if rel["rel"][0] == "bary":
            _, hull, point, axis = rel["witness"]
            if RegionGeometry.sign(signs, hull) < 0:
                hull = hull[0] + hull[2] + hull[1]
            rule = (f".barycentric ⟨{lean_bracket(hull)}, {args(point + axis).replace(' ', ',')},"
                    f" {flag(step['rule'] == 'bary_hi')}⟩")
        else:
            if rel["witness"][0] in ("n6_order", "central_quad_cap", "biir_triangle_spread",
                                        "biir_pentagon_area", "biir_core_quad_cap", "biir_core_quad_spread"):
                key = ("linear", *linear_relation(rel, signs))
            elif rel["rel"][0] == "support":
                key = ("support", *support_relation(rel, signs))
            elif rel["rel"][0] == "quad":
                key = ("quad", *quad_relation(rel, signs))
            else:
                key = ("equation", *equation(rel, step, signs))
            rid = relations.setdefault(key, len(relations))
            rule = f".polynomial {rid}"
        refs = lean_list(str(len(ledger) - 1 - ledger.index(r)) for r in step["sources"])
        conclusion = endpoint(step)
        if rel["rel"][0] == "support":
            _, x, y, z, rate = rel["rel"]
            support = ", ".join(f"areaIndex {lean_bracket(t)}" for t in (x,y,z))
            segment.append(f".support {rid} ⟨{support}, {rat(rate)}⟩ {refs} {conclusion}")
        else:
            segment.append(f".regular ⟨{rule},{refs},{conclusion}⟩")
        bounds.insert(0, conclusion)
        ledger.append(step["id"])
        if len(segment) == 12:
            groups.append((segment, bounds))
            segment, bounds = [], []
    if segment:
        groups.append((segment, bounds))

    facts = [f"Bracket.fact {lean_bracket(t)} {flag(direction > 0)}" for t, direction in signs.items()]
    row_box = lean_list(f"({rat(lo)},{rat(hi)})" for lo,hi in stage["box"])
    more_imports = []
    if stage["terminal"] and stage["terminal"][0] in ("gp", "biir_core_arc_cap"):
        name = "UpperPairSidePair.Costs" if stage["terminal"][0]=="gp" else "LowerUpperPairSide.ArcCapacity"
        more_imports.append(f"public import Heilbronn.Ten.SixBoundary.{name}")
    if stage["terminal"] and stage["terminal"][0] == "quad_area_cap" and stage["terminal"][-1][0] in ('biir_core_quad_cap','biir_abef'):
        more_imports.append(f"public import {NAMESPACE}.ContactCeilings")
    if any("contact_caps" in proof for proof in seed_proofs) or any("contact_quad_caps" in proof for _,_,proof in relations):
        more_imports.append(f"public import {NAMESPACE}.ContactCeilings")
    if any("opposite_triangle_support" in proof for _,_,proof in relations):
        more_imports.append(f"public import {NAMESPACE}.QuadRelations")
    if any("quad_diagonal_of_signs" in proof for _,_,proof in relations):
        more_imports.append(f"public import {NAMESPACE}.QuadSpread")
    section = f"""module

public import {NAMESPACE}.{replay_module}
{chr(10).join(more_imports)}

/-! The scalar stage {edges}/{node}-{stage_index} from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace {NAMESPACE}.AreaTables.{edges.replace('_', '')}.{node.capitalize()}Stage{stage_index}

open IntervalCertificate Cover SignTrace AreaReplay{' FastAreaReplay' if fast else ''}
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := {row_box}

def facts : List SFact :=
  [{wrapped(facts,3)}]

def seeds : List Endpoint :=
  [{wrapped(seeds,3)}]

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact {proof_list(seed_proofs)}
"""
    clause_proofs = []
    with_box = False
    for (kind, rel, sign), index in relations.items():
        if kind == "equation":
            section += f"""
def relation{index} : Relation := {rel}

def clause{index} : Clause := [(relation{index}.index facts {sign}).getD []]
"""
            clause_proofs.append(f"UpperPairSidePair.equation_clause hs relation{index} {sign} (by decide) (by decide +kernel)")
        else:
            uses_box = "hbox" in sign
            with_box |= uses_box
            box_parameter = "(hbox : box.Holds phys) " if uses_box else ""
            simplify = ",Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ" if kind == 'quad' else ""
            if sign.startswith('(S.contact_quad_caps'):
                simplify += ",Box.lower,Box.upper,box,max_def"
            if '.quad_support' in sign:
                simplify += ",OneCorner.LowerCentralSidePair.supportRate"
            section += f"""
def terms{index} : SignedPoly := {rel}

def clause{index} : Clause := [(terms{index}.index facts).getD []]

theorem clause{index}_holds (S : Setting a h b c e f X)
    {box_parameter}(hs : AllHold (SFact.Holds W) facts) : (clause{index}).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms{index} ?_ (by decide +kernel)
  have hc := {sign}
  norm_num [terms{index},SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea{simplify}] at hc ⊢
  unfold sarea at hc ⊢
  {'nlinarith' if kind == 'support' else 'linarith'} only [hc]
"""
            clause_proofs.append(f"clause{index}_holds S {'hbox ' if uses_box else ''}hs")
    geometry = any(kind != "equation" for kind, _, _ in relations)
    setting = "(S : Setting a h b c e f X) " if geometry else ""
    box_parameter = "(hbox : box.Holds phys) " if with_box else ""
    section += f"""
def clauses : List Clause :=
  {lean_list(f'clause{i}' for i in range(len(relations)))}

theorem clauses_hold {setting}{box_parameter}(hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact {proof_list(clause_proofs)}
"""
    old = "seeds"
    for j, (segment, bounds) in enumerate(groups):
        section += f"""
def steps{j} : List Step :=
  [{wrapped(segment,2)}]

def state{j} : List Endpoint :=
  [{wrapped(bounds,3)}] ++ {old}

theorem steps{j}_checked : {replay_name} facts clauses {old} steps{j} = some state{j} := by decide +kernel
"""
        old = f"state{j}"
    end = area["end"]
    by_id = initial | {u["id"]:u for u in updates}
    forwards = ["  have hb0 := seeds_hold S hbox hs"]
    forwards += [f"  have hb{j+1} := {replay_name}_sound hs hx hr hb{j} steps{j}_checked" for j in range(len(groups))]
    header = f"""  have hx := S.domain.area_vars
  have hr := clauses_hold {'S ' if geometry else ''}{'hbox ' if with_box else ''}hs
{chr(10).join(forwards)}"""
    if end and end.get("kind") == "bary_zero":
        rel = area["relations"][end["relation"]]
        _, hull, p, axis = rel["witness"]
        if RegionGeometry.sign(signs, hull) < 0:
            hull = hull[0] + hull[2] + hull[1]
        assert p in axis and rel['rel'][1] is None
        direction = flag(end['side'] == 'hi')
        limit = Fraction(end['value']) if end['side'] == 'hi' else -Fraction(end['value'])
        section += f"""
def zeroTest : BaryTest := ⟨{lean_bracket(hull)}, {args(p + axis).replace(' ', ',')}, {direction}⟩

def zeroInputs : List Endpoint := [{wrapped([endpoint(by_id[key]) for key in outputs],3)}]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
{header}
  have hsub : zeroInputs.all ({old}.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb{len(groups)} e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some {rat(limit)} := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh
"""
    elif end and end.get("kind") == "bary_budget":
        parts = []
        for n,reference in enumerate(outputs):
            row = by_id[reference]
            t = lean_bracket(row['triangle'])
            sg = flag(RegionGeometry.sign(signs,row['triangle'])>0)
            parts.append(f"""  have he{n} := hb{len(groups)} ({endpoint(row)} : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at he{n}
  rw [← signed_areaVars_index {t} {sg} hs (by decide) (by decide +kernel)] at he{n}
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he{n}""")
        section += f"""
theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
{header}
{chr(10).join(parts)}
  linarith only [{', '.join(f'he{n}' for n in range(len(outputs)))}]
"""
    elif end:
        lower, upper = end["lower"], end["upper"]
        section += f"""
theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
{header}
  exact false_of_endpoints (l := {len(ledger)-1-ledger.index(lower)}) (u := {len(ledger)-1-ledger.index(upper)})
    (index := areaIndex {lean_bracket(end['triangle'])}) (low := {rat(by_id[lower]['value'])})
    (high := {rat(by_id[upper]['value'])}) hb{len(groups)}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
    elif stage["terminal"] and stage["terminal"][0] == "area_cap":
        _, t, occupants, upper, witness = stage["terminal"]
        yield_cost = len(occupants)
        lower = f"(OneCorner.Pentagon.triangleCost {yield_cost})"
        low_seed = seed_proof(dict(triangle=t, side="lo", value="93/1000", witness=["cost", occupants]), signs)
        if yield_cost:
            low_seed = low_seed.replace("(93/1000)", lower)
        upper_proof = seed_proof(dict(triangle=t, side="hi", value=upper, witness=witness), signs)
        section += f"""
theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hl := {low_seed}
  have hu := {upper_proof}
  norm_num [Endpoint.Holds,OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ] at hl hu
  linarith only [hl,hu]
"""
    elif stage["terminal"] and stage["terminal"][0] == "gp":
        _, order = stage["terminal"]
        a,b,c,d,e = order
        sg = flag(RegionGeometry.sign(signs,a+b+c)*RegionGeometry.sign(signs,a+d+e)>0)
        plucker = "⟨" + args(order).replace(" ",", ") + "⟩"
        section += f"""
theorem excluded (_S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  exact UpperPairSidePair.same_plucker_sign_false W {plucker} {sg}
    (Product.read_sound hs (by decide +kernel)) (Product.read_sound hs (by decide +kernel))
    (Product.read_sound hs (by decide +kernel))
"""
    elif stage["terminal"] and stage["terminal"][0] == "biir_core_arc_cap":
        from port_n10_biir_deductions import sign_test, triangle_edges
        _, triangle, edge, p = stage["terminal"]
        u,v = map(EDGES.index,edges.split('_'))
        i,j,k = map(HULL.index,triangle)
        first = flag(edge==edges.split('_')[0])
        tests = ", ".join(sign_test('hs',t,1) for t in triangle_edges(triangle,p))
        section += f"""
theorem excluded (S : Setting a h b c e f X) (hc : Crosses (hull a h b c e f X) (X 1) (X 2) {u} {v})
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : False := by
  apply S.farther_not_inside hc {first} (i := {i}) (j := {j}) (k := {k})
    (by decide) (by decide) (by decide) (by decide) (by decide) (S.small_triangle_ceiling (by decide))
  exact ⟨{tests}⟩
"""
    elif stage["terminal"] and stage["terminal"][0] in ("unsigned_box","clearance_gap"):
        _, t, upper, positive_witness, negative, negative_witness = stage["terminal"]
        assert positive_witness[0] == negative_witness[0] == "box"
        i,j,k = args(t).split()
        section += f"""
theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : False := by
  let p : IntervalCertificate.Polynomial := {box_polynomial(t,1)}
  let n : IntervalCertificate.Polynomial := {box_polynomial(t,-1)}
  have hu := IntervalCertificate.Polynomial.le_of_corners (p := p) (by decide +kernel)
    box.lower box.upper phys {rat(upper)} (fun i _ => hbox i) (by decide +kernel)
  have hl := IntervalCertificate.Polynomial.le_of_corners (p := n) (by decide +kernel)
    box.lower box.upper phys {rat(negative)} (fun i _ => hbox i) (by decide +kernel)
  have hc := S.domain.abs_clearance (a := {i}) (b := {j}) (c := {k})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [le_abs'] at hc
  norm_num [IntervalCertificate.Polynomial.eval,physical,p,n,pointAt,cloud,sarea] at hu hl hc
  rcases hc with hc | hc <;> linarith only [hc,hu,hl]
"""
    elif stage["terminal"] and stage["terminal"][0] == "quad_area_cap":
        from port_n10_biir_deductions import quad_cap_false
        _, hull, pts, value, witness = stage["terminal"]
        proof = quad_cap_false(hull,pts,value,witness,signs)
        section += f"""
theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
{proof}
"""
    else:
        section += f"""
def exported : List Endpoint :=
  [{wrapped([endpoint(by_id[key]) for key in outputs],3)}]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
{header}
  have hsub : exported.all ({old}.contains) = true := by decide +kernel
  intro e he
  exact hb{len(groups)} e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
"""
    section += f"""

end {NAMESPACE}.AreaTables.{edges.replace('_', '')}.{node.capitalize()}Stage{stage_index}
"""
    path = DEST / edges.replace("_", "") / f"{node.capitalize()}Stage{stage_index}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text() != section:
        path.write_text(section)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges")
    parser.add_argument("node")
    parser.add_argument("stage", type=int)
    ns = parser.parse_args()
    write_area_stage(ns.edges, ns.node, ns.stage)
