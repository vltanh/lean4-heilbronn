#!/usr/bin/env python3
"""Transcribe the IRRT sign deductions and interval tables into Lean."""

import argparse
from fractions import Fraction
import json
import subprocess

from port_n10_two_lower_side import (
    ROOT, args, bracket, fact, flag, get, orientation, put, rational, tuple_indices, write,
)

OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/UpperSidePairTop"
NAMESPACE = "Heilbronn.Ten.SixBoundary.UpperSidePairTop"

READ = """
const fs = require('fs');
const {readN6IRRTTables, irrtTableFiles} = require('./n10/hand/check_n6_irrt.js');
const dir = 'n10/hand/n6_irrt_tables/';
const index = fs.readFileSync(dir+'INDEX.md', 'utf8');
const files = Object.fromEntries(irrtTableFiles(index).map(f => [f,fs.readFileSync(dir+f,'utf8')]));
console.log(JSON.stringify(readN6IRRTTables(index,files)));
"""


def packet():
    return json.loads(subprocess.check_output(["node", "-e", READ], cwd=ROOT))


def signs(node):
    return [fact(word, sg > 0) for word, sg in node["assign"].items()]


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def polyadd(*polys):
    result = {}
    for p in polys:
        for ids, value in p.items():
            result[ids] = result.get(ids, 0) + value
    return {ids: v for ids, v in result.items() if v}


def polyscale(p, k):
    return {ids: v*k for ids, v in p.items() if v*k}


def polymul(p, q):
    return polyadd(*({tuple(sorted(i+j)): v*w}
                     for i, v in p.items() for j, w in q.items()))


def determinant(word, sg=1):
    coords = dict(zip("ABCEFHPQRS", [
        ({}, {(0,):1}), ({(1,):1}, {}), ({(2,):1}, {}),
        ({():1}, {(3,):1}), ({(4,):1}, {():1}), ({}, {(5,):1}),
        *[({(i,):1},{(i+1,):1}) for i in range(6,14,2)],
    ]))
    (ax,ay),(bx,by),(cx,cy) = [coords[t] for t in word]
    minus = lambda p,q: polyadd(p,polyscale(q,-1))
    return polyscale(minus(polymul(minus(bx,ax),minus(cy,ay)),
                           polymul(minus(by,ay),minus(cx,ax))),sg)


def polynomial(terms):
    return lean_list(f"({rational(Fraction(v))},{lean_list(map(str,ids))})"
                     for ids, v in terms.items())


def bound_source(box, word, sg, value):
    return (
        f"unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) {box} {args(word)} {flag(sg > 0)}\n"
        f"      {polynomial(determinant(word,sg))} ({rational(Fraction(value))})\n"
        f"      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)\n"
        f"      (by decide +kernel) (by decide +kernel) hbox"
    )


def triangle_inside(word, label, tbl="hs"):
    return (f"(triangleTests_sound (a := {args(word[0])}) (b := {args(word[1])}) "
            f"(c := {args(word[2])}) (x := {args(label)}) {tbl} (by decide +kernel))")


def area_cost(word, pts, known, tbl="hs"):
    tri = orientation(word, known)
    name = {
        1:"p.one_cost",
        2:"p.two_cost",
        3:"p.three_cost",
    }[len(pts)]
    return (f"{name} {args(tri+pts)} (by decide) " +
            " ".join(triangle_inside(tri,z,tbl) for z in pts))


def hold_assumptions(node):
    return f"""def assumptions : List SFact := {lean_list(signs(node))}

def starting : List SFact := assumptions ++ startingSigns
"""


def sign_module(node, phase="initial", box="initialBox"):
    """Split deductions into exact Plücker traces separated by geometric steps."""
    geo = node["physical"]["geometry"] if phase == "initial" and node["kind"] != "geometry" else node["geometry"]
    known = dict(initial)
    for word, sg in node["assign"].items():
        put(known,word,sg)
    output = [hold_assumptions(node)] if phase == "initial" else []
    chunks = []
    trace = []
    for step in geo["steps"]:
        if step[0] == "plu":
            _, rel, word, sg = step
            trace.append(f"(⟨{tuple_indices(rel)}⟩, {fact(word,sg > 0)})")
            put(known,word,sg)
            continue
        if trace:
            chunks.append(("trace",trace))
            trace = []
        _, outer, occupants, x, word, sg, value, source = step
        assert source[0] == "box", source
        chunks.append(("capacity",(outer,occupants,x,word,sg,value,dict(known))))
        put(known,word,sg)
    if trace:
        chunks.append(("trace",trace))
    assert known == geo["kn"]
    source = "starting"
    offsets = []
    for step_idx, (kind, content) in enumerate(chunks):
        prefix = "initial" if phase == "initial" else "refined"
        stem = f"{prefix}Step{step_idx}"
        before = source
        source = f"{stem}Signs"
        if kind == "trace":
            output.append(f"""def {stem} : List (Plucker × SFact) :=
  [{(",\n    ").join(content)}]

def {source} : List SFact := (applyTrace {before} {stem}).getD []

theorem {stem}_checked : applyTrace {before} {stem} = some {source} := by
  decide +kernel
""")
            offsets.append(f"  have hs{step_idx+1} := applyTrace_sound hs{step_idx} {stem}_checked")
            continue
        outer, occupants, x, word, sg, value, prior = content
        output.append(capacity_step(stem, before, source, box, outer, occupants, x, word, sg, value, prior))
        offsets.append(f"  have hs{step_idx+1} := {stem}_sound p hbox hs{step_idx}")
    name = "derived" if phase == "initial" else "refinedSigns"
    theorem = "signs_hold" if phase == "initial" else "refinedSigns_hold"
    has_capacity = any(k=="capacity" for k,_ in chunks)
    box_arg = f"    (hbox : {box}.Holds z)\n" if phase != "initial" and has_capacity else ""
    ensure_box = "  have hbox := p.initialBox_holds\n" if phase == "initial" and has_capacity else ""
    output.append(f"""def {name} : List SFact := {source}

theorem {theorem} (p : Placement a h b c e f X)
{box_arg}    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) {name} := by
{ensure_box}  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
{chr(10).join(offsets)}
  exact hs{len(chunks)}
""")
    return known, "\n".join(output)


def area(word):
    return "sarea " + " ".join(f"(V {n})" for n in args(word).split())


def capacity_step(stem, before, after, box, outer, occupants, x, word, sg, value, known):
    tri = orientation(outer,known)
    outer_sg = get(known,outer)
    assert sg == -outer_sg
    raw = area(word)
    tests = []
    for i,j in zip(tri,tri[1:]+tri[:1]):
        edge = i+j+x
        if sorted(edge) != sorted(word):
            tests.append(sign_proof(edge,1))
        elif edge == word:
            assert sg < 0
            tests.append("hn")
        else:
            assert edge == word[1]+word[0]+word[2] and sg > 0
            tests.append(f"(show 0 < {area(edge)} from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn)")
    n = len(occupants)+1
    method = {1:"one", 2:"two", 3:"three"}[n]
    checks = " ".join(triangle_inside(tri,z) for z in occupants)
    ordinate = f"0 < {raw}" if sg > 0 else f"{raw} < 0"
    nonzero = "hne" if sg > 0 else "hne.symm"
    return f"""def {after} : List SFact := {fact(word,sg > 0)} :: {before}

theorem {stem}_sound (p : Placement a h b c e f X) (hbox : {box}.Holds z)
    (hs : AllHold (SFact.Holds W) {before}) : AllHold (SFact.Holds W) {after} := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change {ordinate}
    have hne := p.area_ne {args(word)} (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') {nonzero}
    have hinside : InTriangle (V {args(x)}) (V {args(tri[0])}) (V {args(tri[1])}) (V {args(tri[2])}) :=
      ⟨{', '.join(tests)}⟩
    have hl := p.{method}_cost {args(tri+occupants+x)} (by decide) {checks} hinside
    have hu := {bound_source(box,outer,outer_sg,value)}
    simp only [{'ite_true' if outer_sg > 0 else 'Bool.false_eq_true,ite_false'}] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf
"""


def module_header(name, imports=()):
    return f"""module

public import {NAMESPACE}.Costs
{chr(10).join(f'public import {module}' for module in imports)}
/-! The fixed sign and coordinate row `{name}` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace {NAMESPACE}.{name}

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

"""


def geometric_terminal(node, known):
    kind, word, pts, value, source = node["geometry"]["terminal"]
    assert kind == "area_cap" and source[0] == "box" and len(pts) == 2
    sg = get(known,word)
    tri = orientation(word,known)
    return f"""
/-- Inside the actual triangle `{word}`, the two named points violate its area cap. -/
theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hbox := p.initialBox_holds
  have hu := {bound_source("initialBox",word,sg,value)}
  have hl := {area_cost(word,pts,known)}
  change sarea (V {args(tri[0])}) (V {args(tri[1])}) (V {args(tri[2])}) ≤
    (({rational(Fraction(value))} : ℚ) : ℝ) at hu
  norm_num at hu
  linarith only [hl,hu]
"""



def sign_proof(word, sg, tbl="hs"):
    return (f"(show OrientHolds {flag(sg > 0)} (Bracket.eval W {bracket(word)}) "
            f"from Bracket.read_sound {tbl} (by decide +kernel))")


def pos_tests(words, tbl="hs"):
    return "⟨" + ", ".join(sign_proof(w,1,tbl) for w in words) + "⟩"


def cost_fact(word, pts, known, tbl="hs"):
    if len(pts):
        return area_cost(word,pts,known,tbl)
    sg = get(known,word)
    return (f"p.signed_clearance {args(word)} (by decide) (by decide) (by decide) "
            f"{flag(sg > 0)} {sign_proof(word,sg,tbl)}")


def support_fact(factor, relations, known):
    source = factor["source"]
    kind = source[0]
    if kind == "fixed":
        facts = {"h_e": "p.anchors.2.2.2.2.2.2.2.1",
                 "c_f": "p.anchors.2.2.2.2.2.2.2.2.2",
                 "f_b": "p.anchors.2.2.2.2.2.2.2.2.1",
                 "side_support": "p.side_support", "lower_contacts": "p.lower_diagonal_area",
                 "top_budget": "p.top_budget", "inner_x_lower": "p.inner_coordinates.1",
                 "inner_y_lower": "p.inner_coordinates.2.2.1",
                 "inner_y_upper": "p.inner_coordinates.2.2.2"}
        return ["have hb := " + facts[source[1]]]
    if kind == "area_initial":
        _, word, side, value, witness = source
        assert side == "lo" and witness[0] == "cost"
        return ["have hb := " + cost_fact(word, witness[1], known)]
    assert kind == "relation"
    item = relations[str(source[1])]
    witness = item["witness"]
    if witness[0] == "quad":
        _, hull, occupants = witness
        hd = (f"p.{'one' if len(occupants) == 1 else 'two'}_quad_cost "
              f"{args(hull+occupants)} (by decide)")
        tests = []
        if len(occupants) == 2:
            tests.append(pos_tests([(hull+hull)[i:i+3] for i in range(4)]))
        for x in occupants:
            tests.append(pos_tests([i+j+x for i,j in zip(hull,hull[1:]+hull[:1])]))
        return ["have hb := " + hd + " " + " ".join(tests)]
    _, line, _, _, direction = witness
    assert witness[0] == "barycentric" and direction in ("lower","upper")
    choose = "min" if direction == "lower" else "max"
    projection = "1" if direction == "lower" else "2"
    lines = [f"have hb := (p.barycentric_line (V {args(line[0])}) (V {args(line[1])})).{projection}"]
    total = " + ".join(f"{choose} (3*{area(line+v)}) (5*{area(line+v)})" for v in "CER")
    y = f"11*{area(line+'S')}"
    lines.append(f"change {total if direction=='lower' else y} ≤ {y if direction=='lower' else total} at hb")
    simp = [f"sarea_self{j}" for i,j in zip(line,["₁₃","₂₃"]) if i in "CER"]
    if simp:
        simp += ["mul_zero",f"{choose}_self"]
    for label in "CER":
        if label in line:
            continue
        word = line+label
        sg = get(known,word)
        assert sg
        if sg > 0:
            lines.append(f"have hc{label} : 3*Bracket.eval W {bracket(word)} ≤ 5*Bracket.eval W {bracket(word)} := by")
            lines.append(f"  have hd : 0 < Bracket.eval W {bracket(word)} := {sign_proof(word,1)}")
            lines.append("  linarith only [hd]")
            side = "left" if direction == "lower" else "right"
        else:
            lines.append(f"have hc{label} : 5*Bracket.eval W {bracket(word)} ≤ 3*Bracket.eval W {bracket(word)} := by")
            lines.append(f"  have hd : Bracket.eval W {bracket(word)} < 0 := {sign_proof(word,-1)}")
            lines.append("  linarith only [hd]")
            side = "right" if direction == "lower" else "left"
        lines.append(f"change {'3' if sg > 0 else '5'}*sarea (V {args(line[0])}) (V {args(line[1])}) (V {args(label)}) ≤ "
                     f"{'5' if sg > 0 else '3'}*sarea (V {args(line[0])}) (V {args(line[1])}) (V {args(label)}) at hc{label}")
        simp.append(f"{choose}_eq_{side} hc{label}")
    lines.append(f"simp only [{', '.join(simp)}] at hb")
    return lines


def physical_factors(physical, known):
    entries = list(physical["factors"].items())
    defs, proofs, indices = [], [], {}
    for n, (source_idx, factor) in enumerate(entries):
        indices[int(source_idx)] = n
        factor_name = f"factor{n}"
        defs.append(f"def {factor_name} : Polynomial := " +
                    polynomial({tuple(ids):value for ids,value in factor["terms"]}))
        fixed = factor["source"][0] == "fixed"
        proof = [f"theorem factor{n}_nonneg (p : Placement a h b c e f X)"]
        if not fixed:
            proof.append(f"    (hs : AllHold (SFact.Holds W) derived) :")
        else:
            proof[-1] += " :"
        proof.append(f"    0 ≤ {factor_name}.eval z := by")
        proof.extend("  "+line for line in support_fact(factor,physical["relations"],known))
        proof.append(f"  norm_num [{factor_name},IntervalCertificate.Polynomial.eval,"
                     f"coords,physical,sixConfig,nConfig,sarea] at hb ⊢")
        proof.append("  nlinarith only [hb]")
        proofs.append("\n".join(proof))
    proofs.extend([
        "theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :",
        "    ∀ F ∈ factors, 0 ≤ F.eval z := by",
        "  simp only [factors,List.forall_mem_cons]",
        "  exact ⟨"+", ".join(f"factor{n}_nonneg p"+(" hs" if f["source"][0] != "fixed" else "")
                              for n,(_,f) in enumerate(entries))+",List.forall_mem_nil _⟩",
    ])
    defs.append("def factors : List Polynomial := " +
                lean_list(f"factor{n}" for n,_ in enumerate(entries)))
    return "\n\n".join(defs)+"\n\n"+"\n\n".join(proofs[:-4])+"\n\n"+"\n".join(proofs[-4:]), indices


def box_definition(name, box):
    return f"def {name} : Box := " + lean_list(
        "(" + rational(lo) + "," + rational(hi) + ")" for lo,hi in box)


def physical_steps(node, indices):
    physical = node["physical"]
    box = physical["box"]
    chunks = []
    trace = []
    variables = "abcefhpquvrwjk"
    for step in physical["trace"]["steps"]:
        axis = variables.index(step["target"])
        assert list(map(Fraction,box[axis])) == list(map(Fraction,step["old"]))
        for side, value in enumerate(step["new"]):
            if Fraction(value) != Fraction(box[axis][side]):
                trace.append(f"⟨{indices[step['factor']]},{axis},{flag(side==0)},{rational(value)}⟩")
        box = box[:axis]+[step["new"]]+box[axis+1:]
        if len(trace) >= 16:
            chunks.append((trace,box))
            trace = []
    if trace:
        chunks.append((trace,box))
    definitions = []
    forwards = []
    old = "initialBox"
    boxvar = "hbase"
    for chunk, (trace, box) in enumerate(chunks):
        result = f"box{chunk}"
        definitions.extend([
            box_definition(result,box),
            f"def cuts{chunk} : List Cut := " + lean_list(trace),
            f"theorem cuts{chunk}_checked : refineBox factors {old} cuts{chunk} = some {result} := by\n  decide +kernel",
        ])
        forwards.append(f"  have hbox{chunk} := refineBox_sound {boxvar} hf cuts{chunk}_checked")
        boxvar = f"hbox{chunk}"
        old = result
    core = "\n\n".join(definitions)
    if node["kind"] != "physical":
        core += f"\n\ndef refinedBox : Box := {old}"
        old = "refinedBox"
    proof = f"""theorem refined (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) : {old}.Holds z := by
  have hf := factors_nonneg p hs
  have hbase := p.initialBox_holds
{chr(10).join(forwards)}
  exact {boxvar}
"""
    if node["kind"] != "physical":
        return core + "\n\n" + proof
    factor = indices[physical["trace"]["contradiction"]["factor"]]
    return core + "\n\n" + proof + f"""
/-- The last printed coordinate constraint is negative at all endpoints. -/
theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hbox := refined p hs
  exact factor{factor}.false_of_corners (by decide +kernel) {old}.lower {old}.upper z
    (fun i _ => hbox i) (factor{factor}_nonneg p{' hs' if list(physical["factors"].values())[factor]["source"][0]!='fixed' else ''})
    (by decide +kernel)
"""


def unsigned(word, known):
    if word == "ZERO":
        return "(0 : ℝ)"
    return ("(-(" if get(known,word)<0 else "(")+area(word)+("))" if get(known,word)<0 else ")")


def bound_statement(side, term, value):
    q = rational(Fraction(value))
    return f"{q} ≤ {term}" if side == "lo" else f"{term} ≤ {q}"


def affine(coefficients, constant, known):
    return " + ".join([f"({rational(Fraction(constant))} : ℝ)"] +
                     [f"{rational(Fraction(v))}*{unsigned(t,known)}" for t,v in coefficients.items()])


def scalar_initial(entry, box, known):
    word, side, val, source = (entry[k] for k in ("triangle","side","value","witness"))
    lhs = bound_statement(side,unsigned(word,known),val)
    remedy = "  norm_num [sarea] at hb ⊢\n  nlinarith only [hb]"
    bridge = []
    if word == "ZERO":
        return lhs, ["norm_num"]
    if side == "lo":
        assert source[0] == "cost"
        hb = cost_fact(word,source[1],known)
    elif source[0] == "box":
        hb = bound_source(box,word,get(known,word),val)
        remedy = "  norm_num at hb ⊢\n  linarith only [hb]"
    elif source[0] == "side_outer":
        hb = "p.outer_ceiling"
        bridge = [f"change {area('ECR')} < 341/1000 at hb"]
    elif source[0] == "side_fan":
        projection, literal = {"CRS":("1","CRS"),"ERS":("2.1","RES"),"CES":("2.2","ECS")}[word]
        hb = "p.fan_ceiling."+projection
        bridge = [f"change {area(literal)} ≤ 31/200 at hb"]
    elif source[0] == "outer_bottom":
        hb = "p.bottom_ear_ceiling"
        remedy = "  norm_num [sixConfig,nConfig,sarea] at hb ⊢\n  nlinarith only [hb]"
    else:
        raise ValueError(source)
    return lhs, [f"have hb := {hb}"] + bridge + [l[2:] for l in remedy.splitlines()]


def scalar_relation(item, known):
    kind,*terms = item["rel"]
    if kind == "fan":
        lhs = unsigned(terms[0],known) + " = " + " + ".join(unsigned(t,known) for t in terms[1:])
        return lhs, ["simp [sarea]; ring"]
    if kind == "plu":
        x1,x2,y1,y2,z1,z2 = [unsigned(t,known) for t in terms]
        return f"{x1}*{x2} = {y1}*{y2} + {z1}*{z2}", ["simp [sarea]; ring"]
    if kind == "linear":
        coefficients, rhs = terms
        expr = affine(coefficients,-Fraction(rhs),known)
        if item["witness"][0] == "barycentric":
            proof = support_fact({"source":["relation",0]},{"0":item},known)
            proof.extend(["norm_num [sarea] at hb ⊢", "nlinarith only [hb]"])
            return f"0 ≤ {expr}", proof
        assert item["witness"][0] == "affine_quad"
        return f"{expr} = 0", ["simp [sarea]; ring"]
    elif kind == "quad":
        val = terms[2]
        expr = unsigned(terms[0],known)+" + "+unsigned(terms[1],known)
        proof = support_fact({"source":["relation",0]},{"0":item},known)
        proof.extend(["norm_num [sarea] at hb ⊢", "nlinarith only [hb]"])
        return f"{rational(val)} ≤ {expr}", proof
    raise ValueError(kind)


def positive_word(word,known):
    sg = get(known,word)
    proof = sign_proof(word,sg)
    if sg > 0:
        return proof
    return f"neg_pos.mpr {proof}"


def scalar_update(row, item, records, known):
    kind,*terms = item["rel"]
    index = row["relation"]
    sources = {records[ref]["triangle"]: (records[ref]["side"],records[ref]["value"],"h"+ref)
               for ref in row["sources"]}
    target = row["triangle"]
    side = row["side"]
    lhs = bound_statement(side,unsigned(target,known),row["value"])
    if kind in ("fan","linear","quad"):
        return lhs, [f"linarith only [hr{index}, {', '.join('h'+ref for ref in row['sources'])}]"]
    if kind == "bary":
        _,line,_,_,_ = item["witness"]
        is_lower = row["rule"] == "bary_lo"
        method = "lower" if is_lower else "upper"
        vertices = "CER"
        actual = []
        checks = []
        for label in vertices:
            if label in line:
                actual.append(Fraction(0))
                selfproof = "₁₃" if label == line[0] else "₂₃"
                checks.append(f"(by change {bound_statement('lo' if is_lower else 'hi',area(line+label),0)}; "
                              f"rw [sarea_self{selfproof}])")
                continue
            canonical = "".join(sorted(line+label))
            _, coeff, ref = sources[canonical]
            sign = get(known,line+label)
            actual.append(sign*Fraction(coeff))
            det = area(line+label)
            goal = bound_statement("lo" if is_lower else "hi",det,actual[-1])
            checks.append(f"(show {goal} from by norm_num [sarea] at {ref} ⊢; nlinarith only [{ref}])")
        extreme = (min if is_lower else max)(actual)
        constants = " ".join(f"({rational(v)})" for v in actual+[extreme])
        rhs = "3*("+"+".join(f"({rational(v)})" for v in actual)+f")+2*({rational(extreme)})"
        lhs_alt = f"11*{area(line+'S')}"
        lines = [
            f"have hv := p.barycentric_{method} (V {args(line[0])}) (V {args(line[1])}) {constants}",
            "  " + " ".join(checks),
            "  (by norm_num) (by norm_num) (by norm_num)",
            f"change {rhs if is_lower else lhs_alt} ≤ {lhs_alt if is_lower else rhs} at hv",
            "norm_num [sarea] at hv ⊢",
            "nlinarith only [hv]",
        ]
        return lhs, lines
    assert kind == "plu"
    pairs = [terms[i:i+2] for i in (0,2,4)]
    target_index = next(i for i,pair in enumerate(pairs) if target in pair)
    partner = next(t for t in pairs[target_index] if t != target)
    prods = []
    checks = []
    for n,(i,pair) in enumerate((i,pair) for i,pair in enumerate(pairs) if i != target_index):
        x,y = pair
        px,py = unsigned(x,known),unsigned(y,known)
        sx,bx,hx = sources[x]
        sy,by,hy = sources[y]
        assert sx == sy
        prods.append(f"hp{n}")
        value = f"({rational(bx)} : ℝ)*{rational(by)}"
        if sx == "lo":
            checks.append(f"have hp{n} : {value} ≤ {px}*{py} :=")
            checks.append(f"  mul_le_mul {hx} {hy} (by norm_num) (show 0 ≤ {px} from le_of_lt ({positive_word(x,known)}))")
        else:
            checks.append(f"have hp{n} : {px}*{py} ≤ {value} :=")
            checks.append(f"  mul_le_mul {hx} {hy} (show 0 ≤ {py} from le_of_lt ({positive_word(y,known)})) (by norm_num)")
    pt = unsigned(target,known)
    partner_sign,bpartner,hpartner = sources[partner]
    assert partner_sign == ("hi" if side == "lo" else "lo")
    comparison = "mul_le_mul_of_nonneg_right"
    checks.append(f"have hp2 := {comparison} {hpartner} (show 0 ≤ {pt} from le_of_lt ({positive_word(target,known)}))")
    checks.append(f"nlinarith only [hr{index},hp0,hp1,hp2]")
    return lhs, checks


def scalar_lemma(name, goal, lines):
    return "  have "+name+" : "+goal+" := by\n" + "\n".join("    "+l for l in lines)


def scalar_terminal(node, known):
    proof = node["proof"]
    records = dict(proof["initial"])
    lemmas = []
    for ident, entry in proof["initial"].items():
        goal, lines = scalar_initial(entry,"refinedBox",known)
        lemmas.append(scalar_lemma("h"+ident,goal,lines))
    for index, entry in enumerate(proof["relations"]):
        if entry["rel"][0] != "bary":
            goal, lines = scalar_relation(entry,known)
            lemmas.append(scalar_lemma(f"hr{index}",goal,lines))
    for row in proof["updates"]:
        goal, lines = scalar_update(row,proof["relations"][row["relation"]],records,known)
        lemmas.append(scalar_lemma("h"+row["id"],goal,lines))
        records[row["id"]] = row
    lo,hi = proof["end"]["lower"],proof["end"]["upper"]
    return terminal_header(node)+ "\n".join(lemmas)+f"\n  linarith only [h{lo}, h{hi}]\n"


def terminal_header(node):
    # Materialize the final list once, since every scalar bound reads from it.
    deductions = []
    for rule, *fields in node["geometry"]["steps"]:
        if rule == "plu":
            _, word, sg = fields
        else:
            assert rule == "capacity"
            _, _, _, word, sg, _, _ = fields
        deductions.append(fact(word,sg > 0))
    expected = list(reversed(deductions)) + signs(node) + [
        fact(word,sg > 0) for word,sg in initial.items()]
    listed = ",\n    ".join(", ".join(expected[i:i+4]) for i in range(0,len(expected),4))
    return f"""
def scalarSigns : List SFact :=
  [{listed}]

theorem scalarSigns_eq : refinedSigns = scalarSigns := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hbox := refined p (signs_hold p ha)
  have hs : AllHold (SFact.Holds W) scalarSigns := scalarSigns_eq ▸ refinedSigns_hold p hbox ha
"""


def linear_terminal(node, known):
    proof = node["linear"]
    cert = proof["certificate"]
    lemmas = []
    for ident,entry in proof["initial"].items():
        goal, lines = scalar_initial(entry,"refinedBox",known)
        lemmas.append(scalar_lemma("h"+ident,goal,lines))
    for index,entry in proof["relations"].items():
        goal, lines = scalar_relation(entry,known)
        lemmas.append(scalar_lemma("hr"+index,goal,lines))
    for f in cert["factors"]:
        expr = affine(f["coefficients"], f["constant"],known)
        origin = f["origin"]
        kind = origin["kind"]
        reference = "hr"+str(origin["relation"])
        if kind == "fan":
            lines = [f"linear_combination ({-origin['direction']}) * {reference}"]
        elif kind == "linear":
            lines = [f"linear_combination -{reference}"] if proof["relations"][str(origin["relation"])]["witness"][0] == "affine_quad" else [f"linear_combination {reference}"]
        else:
            assert kind == "product_linear_envelope"
            lines = []
            for i,prod in enumerate(origin["products"]):
                bs = {b["triangle"]:b for b in prod["bounds"]}
                x,y = unsigned(prod["X"],known),unsigned(prod["Y"],known)
                l,r = bs[prod["X"]],bs[prod["Y"]]
                zx,zy = rational(l["value"]),rational(r["value"])
                diff = lambda t,z,s: f"{t}-{z}" if s=="lo" else f"{z}-{t}"
                kx,ky = diff(x,zx,l["side"]),diff(y,zy,r["side"])
                hx,hy = "h"+l["ref"],"h"+r["ref"]
                lines.append(f"have hp{i} : 0 ≤ ({kx})*({ky}) := mul_nonneg (sub_nonneg.mpr {hx}) (sub_nonneg.mpr {hy})")
            lines.append(f"linear_combination hp0 + hp1 + hp2 + ({-origin['orientation']})*{reference}")
        lemmas.append(scalar_lemma("hc"+str(f["index"]),f"0 ≤ {expr}",lines))
    expr = affine(cert["sum"]["coefficients"],cert["sum"]["constant"],known)
    total = [w+"*hc"+str(i) for i,w in cert["weights"]]
    stops = []
    for t,v in cert["sum"]["coefficients"].items():
        coeff = Fraction(v)
        if not coeff:
            continue
        end = cert["box"][t]["hi" if coeff > 0 else "lo"]
        stops.append(f"{rational(abs(coeff))}*h{end['ref']}")
    def pretty_sum(values, width=5):
        return " +\n  ".join(" + ".join(values[i:i+width]) for i in range(0,len(values),width))
    lemmas.append(scalar_lemma("hsum",f"0 ≤ {expr}",
        ("linear_combination "+pretty_sum(total)).splitlines()))
    lemmas.append(scalar_lemma("hcap",f"{expr} ≤ {rational(cert['upper'])}",
        ("linear_combination "+pretty_sum(stops)).splitlines()))
    return terminal_header(node)+"\n".join(lemmas)+"\n  linarith only [hsum,hcap]\n"


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("leaf", nargs="*", default=["rppm"])
    options = cli.parse_args()
    data = packet()
    global initial
    initial = data["initialSigns"]
    for name in options.leaf:
        node = next(n for n in data["nodes"] if n["id"] == name)
        known, geo = sign_module(node)
        if node["kind"] == "geometry":
            tail = geometric_terminal(node, known)
        else:
            factors, indices = physical_factors(node["physical"],known)
            tail = "\n" + factors + "\n\n" + physical_steps(node,indices)
            if node["kind"] in ("linear","area"):
                scalar_known, refined = sign_module(node, "refined", "refinedBox")
                tail += "\n"+refined
                terminal = (scalar_terminal if node["kind"] == "area" else linear_terminal)(node,scalar_known)
                write(OUTPUT / f"{name.capitalize()}Terminal.lean",
                      module_header(name,[NAMESPACE+"."+name.capitalize(),NAMESPACE+".ScalarBounds"])
                      + terminal + f"\nend {NAMESPACE}.{name}\n")
        write(OUTPUT / f"{name.capitalize()}.lean",
              module_header(name) + geo + tail + f"\nend {NAMESPACE}.{name}\n")


if __name__ == "__main__":
    main()
