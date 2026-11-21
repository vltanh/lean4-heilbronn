#!/usr/bin/env python3
"""Translate the top-triple manuscript's inherited boxes and exact checkable stages."""

import argparse
import re
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
sys.path.insert(0, str(HAND))

from audit_c1_top_triple_core import Core, CoreSources  # noqa: E402
from audit_c1_iirtt_lifted import area, rational_sqrt_floor  # noqa: E402
from c1_iirtt_tables import Tables  # noqa: E402
from c1_box_product_sum import terms_of_relation  # noqa: E402

MODULE = "Heilbronn.Ten.OneCorner.TopTriple"
DIRECTORY = ROOT / Path(*MODULE.split("."))
TABLES = HAND / "C1_TOP_TRIPLE_CORE_TABLES"
LABELS = "OHCDFYZPQR"


def write_data(path, content):
    exact = re.sub(r"(?<![A-Za-z0-9_])(-?\d+)/(\d+)", r"(mkRat (\1) \2)", content)
    path.write_text(exact)


def words(text):
    return ", ".join(str(LABELS.index(ch)) for ch in text)


def tup(text):
    return f"({words(text)})"


def ls(text):
    return f"[{words(text)}]"


def sg(value):
    return "true" if value > 0 else "false"


def fact(geo, word, direction):
    key, parity = geo.canonical(word)
    return f"({tup(key)}, {sg(direction * parity)})"


def lean_box(bounds):
    return "[" + ", ".join(f"({l}, {u})" for l, u in bounds) + "]"


def poly_literal(poly):
    return "[" + ", ".join(f"({c}, [{', '.join(map(str, term))}])"
                           for term, c in sorted(poly.items())) + "]"


def cap_step(hull, ps, p, target, direction, geo):
    return f"⟨{tup(hull)}, {ls(ps)}, {words(p)}, {fact(geo, target, direction)}⟩"


def sign_literals(geo, stage):
    known = geo.base()
    for triple,direction in stage["assign"].items():
        geo.put(known,triple,direction)
    result = []
    for row in stage["steps"]:
        kind, *args = row
        result.append(render_sign_step(geo,known,row))
        if kind == "mesh":
            for t,direction in geo.mesh_signs(known,*args):
                geo.put(known,t,direction)
        else:
            if kind in ("plu","extreme"):
                t,direction = args[-2:]
            elif kind in ("box_sign","clearance_sign"):
                t,direction = args[:2]
            elif kind in ("capacity","quad_capacity"):
                t,direction = args[3:5]
            else:
                if kind == "central_line":
                    _,base,point,vertex,direction = args
                elif kind == "interior_line":
                    base,point,_,vertex,direction = args
                else:
                    raise ValueError(kind)
                t = base+(vertex if vertex is not None else point)
            geo.put(known,t,direction)
    return result,known


def render_sign_step(geo, known, row):
    kind, *args = row
    if kind == "plu":
        word, target, direction = args
        return f".plucker ⟨{words(word)}⟩ {fact(geo, target, direction)}"
    if kind in ("box_sign", "clearance_sign"):
        word, direction, cap, _ = args
        return f".box {tup(word)} {sg(direction)} ({cap})"
    if kind == "capacity":
        hull, ps, p, target, direction, cap, witness = args
        assert witness[0] == "box"
        return f".capacity {cap_step(hull, ps, p, target, direction, geo)} {sg(geo.sign(known, hull))} ({cap})"
    if kind == "quad_capacity":
        hull, ps, p, target, direction, cap, witness = args
        assert witness[0] == "quad_box"
        return f".quadrilateral ⟨{tup(hull)}, {ls(ps)}, {words(p)}, {fact(geo,target,direction)}, ({cap})⟩"
    if kind == "extreme":
        hull, p, target, direction = args
        edge = next(edge for i, a in enumerate(geo.outer) for edge in [a + geo.outer[(i+1) % len(geo.outer)]]
                    if p in edge and all(t in edge or geo.sign(known, edge+t) == 1 for t in hull))
        i, j = edge
        return f".support {cap_step(hull, '', p, target, direction, geo)} {words(i)} {words(j)} true"
    if kind in ("central_line", "interior_line"):
        if kind == "central_line":
            hull, edge, p, target, direction = args
        else:
            edge, p, hull, target, direction = args
        if len(hull) == 4 and geo.sign(known,hull[:3]) < 0:
            hull = hull[0] + hull[:0:-1]
        constructor = ".triangle" if len(hull) == 3 else ".quad"
        return f".line ⟨{words(edge)}, {words(p)}, {constructor} {tup(hull)}, {words(target)}, {sg(direction)}⟩"
    if kind == "mesh":
        word, direction = args
        return f".mesh {tup(word)} {sg(direction)}"
    raise ValueError((kind, row[:3]))


def relation(entry, geo, known):
    kind, *data = entry["witness"]
    r = entry["rel"]
    if kind == "plu":
        return f".plucker ⟨{words(data[0])}⟩"
    if kind == "fan":
        return f".fan {tup(data[0])} {words(data[1])}"
    if kind == "affine_quad":
        return f".affine {tup(data[0])}"
    if kind == "six":
        return f".six {words(data[0]).replace(', ', ' ')}"
    if kind == "c1_norm":
        return ".contact " + str(["h_ge_c","h_ge_d","c_ge_f"].index(data[0]))
    if kind == "c1_central_quad_cap":
        return f".anchorQuad {sg(1 if data == ['HCF','CDF'] else -1)}"
    if kind == "quad":
        hull, ps = data
        a,b,c,d = hull
        alternate = {geo.key(a+b+d),geo.key(b+c+d)} == set(r[1:3])
        return f".quad {tup(hull)} {ls(ps)} {str(alternate).lower()}"
    if kind == "support_pent":
        hull = data[0]
        return f".supportPent {tup(hull)} {sg(geo.sign(known,hull[:3]))}"
    if kind == "support_quad":
        hull, ps, rate = data
        mode = ["29/5","1142/125","299/31"].index(rate)
        return f".supportQuad {tup(hull)} {ls(ps)} {sg(geo.sign(known,hull[:3]))} {mode}"
    if kind in ("mesh_ear", "mesh_inner"):
        word, direction, *more = data
        a,b,c,y,z,x = word
        if direction < 0:
            a,b,c,y,z,x = c,a,b,y,x,z
        else:
            a,b = b,a
        ears = [geo.key(t) for t in (a+b+z,b+c+x,c+a+y)]
        i = ears.index(more[0]) if kind == "mesh_ear" else 3
        return f".mesh {tup(word)} {sg(direction)} {i}"
    raise ValueError((kind, entry["witness"]))


def seed(row, geo, known):
    t = row["triangle"]
    witness, *data = row["witness"]
    direction = sg(geo.sign(known,t))
    if witness == "cost":
        return f".cost {tup(t)} {direction} {ls(data[0])}"
    if witness in ("box_min","box_lower"):
        return f".floor {tup(t)} {direction}"
    assert witness in ("box","unit")
    return f".cap {tup(t)} {direction} .{witness}"


def bary(entry, side, geo, known):
    _, hull, p, line = entry["witness"]
    if geo.sign(known,hull) < 0:
        hull = hull[0] + hull[:0:-1]
    return f"⟨{tup(hull)}, {words(p)}, {words(line)}, {str(side == 'hi').lower()}⟩"


def render_update(row, entry, refs, geo, known):
    lo = str(row['side'] == 'lo').lower()
    output = f"⟨areaIndex {tup(row['triangle'])}, {lo}, ({row['value']})⟩"
    kind = entry["witness"][0]
    if kind == "bary":
        test = bary(entry, row["rule"].removeprefix("bary_"), geo, known)
        reason = ".barycentric " + test
    elif entry["rel"][0] == "support":
        _, X,Y,Z,k = entry["rel"]
        if kind == "pentagon_initial":
            source = ".pentagon " + initial_ears(entry,geo,known)
        elif kind == "support_quad" and entry["witness"][-1] not in ("29/5","1142/125","299/31"):
            _, hull, points, rate = entry["witness"]
            a,b,c,d = hull
            first = "".join(p for p in points if geo.inside(known,a+c+d,p))
            second = "".join(p for p in points if geo.inside(known,b+c+d,p))
            source = f".opposite ⟨{tup(hull)}, {sg(geo.sign(known,hull[:3]))}, {ls(points)}, {ls(first)}, {ls(second)}, {rate}⟩"
        else:
            source = ".relation (" + relation(entry,geo,known) + ")"
        reason = f".support ({source}) ⟨areaIndex {tup(X)}, areaIndex {tup(Y)}, areaIndex {tup(Z)}, {k}⟩"
    else:
        reason = f".relation ({relation(entry,geo,known)})"
    return f"⟨{reason}, [{', '.join(str(refs[r]) for r in row['sources'])}], {output}⟩"


def initial_ears(entry,geo,known):
    _, hull, floors, endpoints, gain = entry["witness"]
    def signed_seed(row):
        t, side, value, proof = row[:4]
        constructor = seed({"triangle": t, "witness": proof},geo,known)
        return f"⟨.seed ({constructor}), ({value})⟩"
    roots = ", ".join(row[4] for row in floors)
    binders = ", ".join(signed_seed(row) for row in floors+endpoints)
    return f"⟨{tup(hull)}, {sg(geo.sign(known,hull[:3]))}, ({roots}), {binders}⟩"


def last_endpoints(ar):
    endpoint = {}
    for key, row in ar["initial"].items():
        endpoint[(row["triangle"],row["side"])] = key
    for row in ar["updates"]:
        endpoint[(row["triangle"],row["side"])] = row["id"]
    return endpoint


def proof_slice(ar, needed, geo, known):
    updates = {row["id"]:row for row in ar["updates"]}
    needed = list(needed)
    keep = set()
    while needed:
        key = needed.pop()
        if key in keep:
            continue
        keep.add(key)
        if key in updates:
            needed.extend(updates[key]["sources"])
    seed_names = [key for key in ar["initial"] if key in keep]
    step_names = [key for key in updates if key in keep]
    refs = {key:i for i,key in enumerate(seed_names+step_names)}
    seeds = [f"({seed(ar['initial'][key],geo,known)}, ({ar['initial'][key]['value']}))" for key in seed_names]
    area_steps = [render_update(updates[key],ar["relations"][updates[key]["relation"]],refs,geo,known)
                  for key in step_names]
    join = ",\n    ".join
    records = []
    for key in seed_names+step_names:
        row = ar["initial"][key] if key in ar["initial"] else updates[key]
        t = sorted(map(LABELS.index,row["triangle"]))
        a,b,c = t
        records.append(f"⟨{100*a+10*b+c}, {str(row['side']=='lo').lower()}, ({row['value']})⟩")
    return f"⟨[{join(seeds)}], #[{join(area_steps)}]⟩",refs,records


TOP_FACTORS = {
    "top_ear_p":"earP", "top_ear_q":"earQ", "top_extreme_budget":"extremeBudget",
    "top_extreme_sum":"extremeSum", "top_deficits":"deficits", "top_p_budget":"budgetP",
    "top_q_budget":"budgetQ", "top_r_budget":"budgetR", "top_inner_dx":"innerX",
    "top_inner_dy":"innerY", "top_inner_bary_px":"baryPX", "top_inner_bary_py":"baryPY",
    "top_inner_bary_qx":"baryQX", "top_inner_bary_qy":"baryQY",
}


def coordinate_source(name, ar, endpoint, refs, geo, known):
    if name.startswith(("lo_","hi_")):
        side, t = name.split("_",1)
        return f".endpoint {refs[endpoint[(t,side)]]} {tup(t)} {sg(geo.sign(known,t))}"
    if name.startswith(("quad_","linear_")):
        rel = ar["relations"][int(name.split("_")[1])]
        return f".relation ({relation(rel,geo,known)})"
    simple = {"order_hc":".order", "order_hd":".height", "order_cf":".width",
              "top_cost":".topCost", "lower_sum":".lowerSum"}
    if name in simple:
        return simple[name]
    if name in TOP_FACTORS:
        return f".top .{TOP_FACTORS[name]}"
    raise ValueError(("physical source",name))


def render_stage(word, st):
    geo = Core(word, st)
    signs,known = sign_literals(geo,st)
    ar = st["area"]
    output = st["coordinate"]
    factors = list(dict.fromkeys(row["factor"] for row in output["trace"]))
    if output["contradiction"]:
        factors = list(dict.fromkeys(factors + [output["contradiction"]["factor"]]))
    endpoint = last_endpoints(ar)
    needed = []
    used_ears = {}
    for name in factors:
        if name.startswith(("lo_","hi_")):
            side, word3 = name.split("_",1)
            needed.append(endpoint[(word3,side)])
        elif name.startswith(("pent_hiX_","pent_hiY_")):
            rel = ar["relations"][int(name.rsplit("_",1)[1])]
            _, hull = rel["witness"]
            a,b,c,d,e = hull
            fields = [(a+b+c,"lo"),(b+c+d,"lo"),(c+d+e,"lo"),
                      (a+b+e,"lo"),(a+b+d,"hi"),(a+d+e,"lo"),(b+d+e,"hi"),
                      (a+b+e if name.startswith("pent_hiX") else a+d+e,"hi")]
            fields = [(geo.key(t),side) for t,side in fields]
            needed.extend(endpoint[field] for field in fields)
            used_ears[name] = (hull,fields)
    area,refs,records = proof_slice(ar,needed,geo,known)
    cuts = []
    current_box = [list(pair) for pair in st["box"]]
    cut_boxes = [lean_box(current_box)]
    for row in output["trace"]:
        i = factors.index(row["factor"])
        j = row["target"]
        for k, (old,new) in enumerate(zip(row["old"],row["new"],strict=True)):
            if Fraction(old) != Fraction(new):
                cuts.append(f"⟨{i}, {j}, {str(k == 0).lower()}, ({new})⟩")
                current_box[j][k] = new
                cut_boxes.append(lean_box(current_box))
    sources = CoreSources(word,st)
    polynomials = []
    for name in factors:
        if name in used_ears:
            hull, fields = used_ears[name]
            roots = ", ".join(str(rational_sqrt_floor(sources.bounds[t][0])) for t,_ in fields[:3])
            bound_refs = [f"⟨.record {refs[endpoint[(t,side)]]}, {sources.bounds[t][side == 'hi']}⟩"
                          for t,side in fields]
            p = f"⟨{tup(hull)}, {sg(geo.sign(known,hull[:3]))}, ({roots}), {', '.join(bound_refs[:7])}⟩"
            source = f".pentagon ⟨{p}, {str(name.startswith('pent_hiX')).lower()}, {bound_refs[7]}⟩"
        else:
            source = coordinate_source(name,ar,endpoint,refs,geo,known)
        polynomials.append(f"⟨{source}, {poly_literal(sources[name])}⟩")
    final = lean_box(zip(output["low"],output["high"],strict=True))
    join = ",\n    ".join
    stage = f"""⟨[{join(signs)}],
   {area},
   ⟨[{join(polynomials)}],
    [{join(cuts)}],
    {final}⟩⟩"""
    end = None if not output["contradiction"] else factors.index(output["contradiction"]["factor"])
    return stage,end,len(signs),update_count(ar,refs),records,cut_boxes,len(polynomials)


def global_tables(word):
    tables = Tables(TABLES / word)
    globals_, lift = tables.node("global")
    assert lift is None and len(globals_) == 2
    model = word.replace("bittt-pmmp", "bittt")
    name = model + "Global"
    lower = "(fun _ => S.lower rfl)" if model == "bittt" else "(by intro e; cases e)"
    first, first_end, *_ = render_stage(word, globals_[0])
    second, second_end, *_ = render_stage(word, globals_[1])
    assert first_end is second_end is None
    content = f"""module

public import {MODULE}.Stages

/-! Two unconditional coordinate contractions before the sign tree. -/

@[expose] public section

namespace {MODULE}

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates)
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 32768

def {name}First : Stage :=
  {first}

def {name}Second : Stage :=
  {second}

theorem {name}First_checked :
    {name}First.check .{model} (coarseBox Scope.{model}.chamber Scope.{model}.hasLower) (initial .{model}) = true := by
  decide +kernel

theorem {name}Second_checked :
    {name}Second.check .{model} {name}First.coordinate.final (initial .{model}) = true := by
  decide +kernel
theorem {name}_box {{h c d f : ℝ}} {{Y Z P Q R : Point}} (S : Setting .{model} h c d f Y Z P Q R) :
    {name}Second.coordinate.final.Holds (tableCoordinates Scope.{model}.hasLower (coordinates h c d f Y Z P Q R)) := by
  have box := S.toFrame.coarse_box S.word Scope.{model}.hasLower {lower}
  have first := Stage.sound S box S.initial_signs {name}First_checked
  exact Stage.sound S first S.initial_signs {name}Second_checked

end {MODULE}
"""
    write_data(DIRECTORY / f"{model.capitalize()}Global.lean",content)


def render_geometry(geo, known, terminal):
    kind, *args = terminal
    if kind == "cluster":
        hull, r, sector, inside = args
        a,b = sector[:2]
        c = next(ch for ch in hull if ch not in (a,b))
        return ".cluster " + words(a+b+c+r+inside).replace(", ", " ")
    if kind == "gp":
        return f".plucker ⟨{words(args[0])}⟩"
    if kind == "unsigned_box":
        triangle, positive, _, negative, _ = args
        return f".unsigned {tup(triangle)} ({positive}) ({negative})"
    if kind == "area_cap":
        triangle, ps, cap, _ = args
        return f".capacity {tup(triangle)} {sg(geo.sign(known,triangle))} {ls(ps)} ({cap})"
    if kind == "quad_area_cap":
        hull, ps, cap, _ = args
        return f".quadrilateral {tup(hull)} {ls(ps)} ({cap})"
    if kind == "mesh":
        word, direction, _, _ = args
        return f".mesh {tup(word)} {sg(direction)}"
    raise ValueError((kind,terminal))


def ends(position):
    return list(map(list,zip(position["low"],position["high"],strict=True)))


def same_box(x,y):
    return [list(map(Fraction,p)) for p in x] == [list(map(Fraction,p)) for p in y]


def area_terminal(word, st, signs, geo, known):
    ar = st["area"]
    final = ar["end"]
    if "lower" in final:
        needed = [final["lower"],final["upper"]]
        payload,refs,records = proof_slice(ar,needed,geo,known)
        terminal = f".interval {refs[final['lower']]} {refs[final['upper']]}"
    else:
        assert final["kind"] == "bary_zero"
        payload,refs,records = proof_slice(ar,final["sources"],geo,known)
        test = bary(ar["relations"][final["relation"]],final["side"],geo,known)
        terminal = f".baryZero {test} [{', '.join(str(refs[r]) for r in final['sources'])}]"
    return f"⟨[{signs}],\n    {payload}, {terminal}⟩",update_count(ar,refs),records


def weighted_terminal(word, stage, lift, signs, geo, known):
    ar = stage["area"]
    endpoint = last_endpoints(ar)
    source = CoreSources(word,stage)
    needed = set()
    factors = []
    indices = {}
    weights = []

    def area_atom(t):
        return f".area {tup(t)} {sg(geo.sign(known,t))}"

    def named_index(name):
        if name.startswith("v"):
            return int(name[1:])
        t = sorted(map(LABELS.index,name))
        a,b,c = t
        needed.update([endpoint[(name,"lo")],endpoint[(name,"hi")]])
        return 14+100*a+10*b+c

    def term(q, names):
        atoms = ", ".join(area_atom(t) for t in names)
        return f"({q}, [{atoms}])"

    def identity(entry, orientation):
        rel = entry["rel"]
        if rel[0] == "linear":
            assert entry["witness"][0] == "affine_quad"
            coeff = [(Fraction(co),[t]) for t,co in rel[1].items()]
            coeff.append((-Fraction(rel[2]),[]))
        elif rel[0] == "fan":
            coeff = [(1 if i==0 else -1,[t]) for i,t in enumerate(rel[1:])]
        else:
            coeff = [(Fraction(q),[a]+([b] if b else [])) for q,a,b in terms_of_relation(rel)]
        return ".identity [" + ", ".join(term(Fraction(orientation)*q, ts) for q,ts in coeff if q) + "]"

    def use_factor(key, body):
        if key not in indices:
            indices[key] = len(factors)
            factors.append(body)
        return indices[key]

    def coordinate_factor(name):
        if name.startswith(("lo_","hi_")):
            side,t = name.split("_",1)
            needed.add(endpoint[(t,side)])
        return lambda refs: "⟨" + coordinate_source(name,ar,endpoint,refs,geo,known) + ", " + poly_literal(source[name]) + "⟩"

    def envelope(name):
        _, index, direction, bits = name.split("_")
        row = ar["relations"][int(index)]
        direction = int(direction)
        products = []
        linear = []
        for bit,(weight,a,b) in zip(bits,terms_of_relation(row["rel"]),strict=True):
            q = Fraction(weight)*direction
            if b is None:
                linear.append(term(q,[a]))
                continue
            low = "lo" if bit=="0" else "hi"
            high = ("hi" if bit=="0" else "lo") if q>0 else low
            ai,bi = endpoint[(a,low)],endpoint[(b,high)]
            needed.update((ai,bi))
            products.append((q,a,b,ai,bi))
        raw = f"some ({relation(row,geo,known)})" if row["rel"][0]=="support" else "none"
        def render(refs):
            rows = [f"⟨{q}, {tup(a)}, {tup(b)}, {sg(geo.sign(known,a))}, {sg(geo.sign(known,b))}, {refs[ai]}, {refs[bi]}⟩"
                    for q,a,b,ai,bi in products]
            return f".envelope ⟨[{', '.join(rows)}], [{', '.join(linear)}], {raw}⟩"
        return render

    def bound(index, side):
        return use_factor(("cube",index,side),lambda _: f".endpoint {index} {str(side==0).lower()}")

    if lift["mode"] == "unit_cube":
        for weight, row in lift["weights"]:
            name,*rest = row
            if name == "cube":
                arguments = [bound(i,side) for i,side in zip(*rest,strict=True)]
            else:
                if name.startswith("envelope_"):
                    index = use_factor(name,envelope(name))
                else:
                    f = coordinate_factor(name)
                    index = use_factor(name,lambda refs,f=f: f".physical {f(refs)}")
                arguments = [index]
                if rest:
                    arguments.append(bound(*rest))
            weights.append(f"({weight}, [{', '.join(map(str,arguments))}])")
        area_stage, refs, records = proof_slice(ar,needed,geo,known)
        fs = ",\n    ".join(f(refs) for f in factors)
        terminal = f".unit ⟨[{fs}], [{', '.join(weights)}]⟩"
    else:
        poly = {():Fraction(lift["constant"])}
        poly.update({tuple(sorted(named_index(v) for v in m.split("*"))):Fraction(q)
                     for m,q in lift["residual"].items()})
        for weight,row in lift["weights"]:
            kind,*args = row
            if kind == "rectangle":
                a,b,corner = args
                lowerA,lowerB = [(True,True),(False,False),(True,False),(False,True)][corner]
                f = f".rectangle {named_index(a)} {named_index(b)} {str(lowerA).lower()} {str(lowerB).lower()}"
            elif kind == "point_area":
                [t] = args
                direction = 1 if weight>0 else -1
                p = area(stage,t)
                terms = [f"({direction*q}, [{', '.join('.coordinate '+str(i) for i in mon)}])"
                         for mon,q in sorted(p.items())]
                terms.append(term(-direction,[t]))
                f = ".identity [" + ", ".join(terms) + "]"
            elif kind == "relation":
                e = ar["relations"][args[0]]
                eq = e["rel"][0] in ("bary","fan","plu","balance") or e["witness"][0]=="affine_quad"
                if eq:
                    f = identity(e,1 if weight>0 else -1)
                else:
                    assert weight>0
                    f = f".relation ({relation(e,geo,known)})"
            elif kind in ("physical_bound","physical_endpoint"):
                body = coordinate_factor(args[0])
                extra = f"some ({args[1]}, {str(args[2]=='lo').lower()})" if len(args)==3 else "none"
                factors.append(lambda refs,body=body,extra=extra: f".physical {body(refs)} ({extra})")
                weights.append(abs(weight))
                continue
            else:
                raise ValueError(row)
            factors.append(lambda _,f=f: f)
            weights.append(abs(weight))
        area_stage, refs, records = proof_slice(ar,needed,geo,known)
        fs = ",\n    ".join(f(refs) for f in factors)
        selected = ", ".join(str(refs[i]) for i in sorted(needed,key=refs.__getitem__))
        terminal = f".lift ⟨[{fs}], [{', '.join(map(str,weights))}], {poly_literal(poly)}, [{selected}]⟩"
    return f"⟨[{signs}], {area_stage}, {terminal}⟩",update_count(ar,refs),records


def update_count(area, refs):
    return sum(row["id"] in refs for row in area["updates"])


def pieces(total, size):
    return [(i,min(size,total-i)) for i in range(0,total,size)]


def sign_check(name, sign_count, scope, box, facts):
    chunks = []
    facts_prev = f"{name}Facts0"
    result = [f"def {facts_prev} : List SFact := {facts}\n"]
    proofs = []
    for j,(start,count) in enumerate(pieces(sign_count,8),1):
        chunk = f"{name}SignData{j}"
        after = f"{name}Facts{j}"
        check = f"{name}Signs{j}_checked"
        result.append(f"""def {chunk} : List SignStep := ({name}.signs.drop {start}).take {count}
def {after} : List SFact := {chunk}.reverse.flatMap SignStep.facts ++ {facts_prev}
theorem {check} :
    replaySigns {scope} {box} {facts_prev} {chunk} = some {after} := by
  decide +kernel
""")
        chunks.append(chunk)
        proofs.append(check)
        facts_prev = after
    base = f"""theorem {name}Signs_checked :
    replaySigns {scope} {box} {name}Facts0 {name}.signs = some {facts_prev} := by
"""
    if len(chunks)>1:
        # Right association matches the recursive replay decomposition.
        term = chunks[-1]
        for chunk in reversed(chunks[:-1]):
            term = f"{chunk} ++ ({term})"
        composition = proofs[-1]
        for verified in reversed(proofs[:-1]):
            composition = f"replaySigns_compose {verified} ({composition})"
        base += f"""  let chunks := {term}
  have hSteps : chunks = {name}.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns {scope} {box} {name}Facts0 steps = some {facts_prev})
    hSteps ({composition})
"""
    elif chunks:
        base += f"  exact {proofs[0]}\n"
    else:
        base += "  rfl\n"
    result.append(base)
    return result,facts_prev


def check_list(name, xs, check, length):
    slices = pieces(length,8)
    result = []
    proofs = []
    for j,(start,count) in enumerate(slices):
        part = f"{name}{j}_checked"
        result.append(f"""theorem {part} :
    (listSlice {xs} ({start},{count})).all {check} = true := by
  decide +kernel
""")
        proofs.append(part)
    if not proofs:
        body = "  decide +kernel"
    else:
        body = f"""  apply list_all_of_slices {slices}
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, {', '.join(proofs)}]"""
    result.append(f"theorem {name}_checked : {xs}.all {check} = true := by\n{body}\n")
    return result


def area_check(name, count, records, scope, box, facts):
    slices = pieces(count,12)
    if not slices:
        return [f"theorem {name}Area_checked : {name}.area.check {scope} {box} {facts} = true := by\n  decide +kernel\n"]
    seed_check = f"(fun (kind,v) => seedCheck {scope} {box} {facts} v kind)"
    declarations = check_list(name+"Seeds",f"{name}.area.seeds",seed_check,len(records)-count)
    record_name = name + "Records"
    endpoints = ",\n    ".join(records)
    declarations.append(f"""def {record_name} : Array Endpoint := #[{endpoints}]
theorem {record_name}_eq : {record_name} = {name}.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl
""")
    checked = []
    for j,(start,count) in enumerate(slices):
        check = f"{name}Area{j}_checked"
        declarations.append(f"""theorem {check} :
    {name}.area.checkSlice {scope} {box} {facts} {record_name} ({start},{count}) = true := by
  decide +kernel
""")
        checked.append(check)
    declarations.append(f"""theorem {name}Area_checked :
    {name}.area.check {scope} {box} {facts} = true := by
  apply AreaStage.check_of_slices {record_name} {slices} {record_name}_eq (by decide +kernel) {name}Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, {', '.join(checked)}]
""")
    return declarations


def name_box(name, box):
    symbol = name+"Input"
    return [f"def {symbol} : Box := {box}\n"],symbol


def coordinate_check(name, scope, box, facts, records, cut_boxes, nf):
    check = f"(CoordinateFactor.check {scope} {box} {facts} {records})"
    result = check_list(name+"Factors",f"{name}.coordinate.factors",check,nf)
    cuts = pieces(len(cut_boxes)-1,5)
    polynomials = f"({name}.coordinate.factors.map CoordinateFactor.polynomial)"
    previous = box
    chunks = []
    proofs = []
    for j,(start,count) in enumerate(cuts,1):
        chunk = f"{name}CutData{j}"
        after = f"{name}CutBox{j}"
        check = f"{name}Cut{j}_checked"
        result.append(f"""def {chunk} : List Cut := ({name}.coordinate.updates.drop {start}).take {count}
def {after} : Box := {cut_boxes[start+count]}
theorem {check} : fastRefineBox {polynomials} {previous} {chunk} = some {after} := by
  decide +kernel
""")
        chunks.append(chunk)
        proofs.append(check)
        previous = after
    proof = f"""theorem {name}Cuts_checked :
    fastRefineBox {polynomials} {box} {name}.coordinate.updates = some {name}.coordinate.final := by
"""
    if len(chunks)>1:
        term = chunks[-1]
        for chunk in reversed(chunks[:-1]):
            term = f"{chunk} ++ ({term})"
        composition = proofs[-1]
        for verified in reversed(proofs[:-1]):
            composition = f"fastRefineBox_compose {verified} ({composition})"
        proof += f"""  let chunks := {term}
  have hUpdates : chunks = {name}.coordinate.updates := by rfl
  have hFinal : {previous} = {name}.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox {polynomials} {box} updates = some {name}.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox {polynomials} {box} chunks = some final)
      hFinal ({composition}))
"""
    elif chunks:
        proof += f"  exact {proofs[0]}\n"
    else:
        proof += "  rfl\n"
    result.append(proof)
    result.append(f"""theorem {name}Coordinate_checked :
    {name}.coordinate.check {scope} {box} {facts} {records} = true := by
  exact CoordinateStage.check_of_parts {name}Factors_checked {name}Cuts_checked
""")
    return result


def stage_check(name, scope, box, facts, sn, an, records, cut_boxes, nf):
    result,box = name_box(name,box)
    signs,end = sign_check(name,sn,scope,box,facts)
    result.extend(signs)
    result.extend(area_check(name,an,records,scope,box,end))
    refs = f"{name}Records" if an else f"{name}.area.records"
    result.extend(coordinate_check(name,scope,box,end,refs,cut_boxes,nf))
    coordinate_proof = f"{name}Records_eq ▸ {name}Coordinate_checked" if an else f"{name}Coordinate_checked"
    result.append(f"""theorem {name}_checked : {name}.check {scope} {box} {facts} = true := by
  exact Stage.check_of_parts {name}Signs_checked {name}Area_checked ({coordinate_proof})
""")
    return result


def leaf_check(name, kind, scope, box, facts, sn, an, records):
    result,box = name_box(name,box)
    signs,end = sign_check(name,sn,scope,box,facts)
    result.extend(signs)
    check = f"{kind}.check_of_parts {name}Signs_checked"
    if kind != "GeometricLeaf":
        result.extend(area_check(name,an,records,scope,box,end))
        check += f" {name}Area_checked"
    cached = f"  rw [← {name}Records_eq]\n" if an else ""
    result.append(f"""theorem {name}_checked : {name}.check {scope} {box} {facts} = true := by
  apply {check}
{cached}  decide +kernel
""")
    return result


def checked_module(path, description, declarations):
    source = f"""module

public import {MODULE}.Branches

/-! {description} -/

@[expose] public section

noncomputable section
namespace {MODULE}

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

""" + "\n".join(declarations) + f"\nend {MODULE}\n"
    write_data(path,source)


def full_tree(word, splits_only=False, tree_only=False):
    model = word.replace("bittt-pmmp","bittt")
    tables = Tables(TABLES / word)
    globals_, _ = tables.node("global")
    start = ends(globals_[-1]["coordinate"])
    declarations = []
    imports = set()
    scope = f".{model}"
    modules = DIRECTORY / "Tables" / model.capitalize()
    internal = modules / "Internal"
    internal.mkdir(parents=True,exist_ok=True)
    if not tree_only:
        for old in internal.glob("*.lean"):
            old.unlink()
    if not splits_only and not tree_only:
        for old in modules.glob("*.lean"):
            old.unlink()

    def facts_term(path):
        result = f"(initial {scope})"
        for triple, positive in path:
            result = f"(Bracket.fact {tup(triple)} {str(positive).lower()} :: {result})"
        return result

    def check_term(label, bounds, path):
        return f"{label}.check {scope} {lean_box(bounds)} {facts_term(path)}"

    def emit(name, entry_box, path):
        label = model + "_node_" + name
        kind, split, spec = tables.tree[name]
        if kind == "split" and spec == "coarse":
            stages = []
            lift = None
        else:
            stages,lift = tables.node(name)
        current = entry_box
        wrap = []
        proofs = []
        node_data = []
        facts = facts_term(path)
        checked = []

        for index, stage in enumerate(stages):
            if not same_box(current,stage["box"]):
                wide = lean_box(stage["box"])
                wrap.append((f".enlarge {wide}", f"outwardCheck {lean_box(current)} {wide}"))
                current = stage["box"]
            if "coordinate" in stage:
                payload, terminal, sn, an, records, cut_boxes, nf = render_stage(word,stage)
                stage_label = label + "Stage" + str(index)
                node_data.append(f"def {stage_label} : Stage :=\n  {payload}\n")
                proofs.extend(stage_check(stage_label,scope,lean_box(current),facts,sn,an,records,cut_boxes,nf))
                if terminal is None:
                    condition = f"{stage_label}.check {scope} {stage_label}Input {facts}"
                    wrap.append((f".refine {stage_label}", condition))
                    checked.append((condition,f"{stage_label}_checked"))
                    current = ends(stage["coordinate"])
                else:
                    assert index == len(stages)-1 and kind == "coordinate"
                    leaf = label+"End"
                    node_data.append(f"def {leaf} : CoordinateLeaf := ⟨{stage_label}, {terminal}⟩\n")
                    proofs.append(f"""theorem {leaf}_checked : {leaf}.check {scope} {lean_box(current)} {facts} = true := by
  apply CoordinateLeaf.check_of_parts {stage_label}_checked
  decide +kernel
""")
                    body = f".coordinateEnd {leaf}"
        children = []
        child_boxes = []
        conditions = []
        if kind == "split":
            left_path = path+[(split,False)]
            right_path = path+[(split,True)]
            neg = emit(name+"m",current,left_path)
            pos = emit(name+"p",current,right_path)
            body = f".sign {tup(split)} {neg} {pos}"
            conditions.append(f"labelsOK {ls(split)}")
            conditions.extend([check_term(neg,current,left_path),check_term(pos,current,right_path)])
            children = [neg,pos]
            child_boxes = [current,current]
        elif kind == "coordinate_split":
            i, cut = split
            low = current.copy()
            high = current.copy()
            low[i] = [current[i][0],cut]
            high[i] = [cut,current[i][1]]
            below = emit(name+"L",low,path)
            above = emit(name+"H",high,path)
            body = f".coordinate {i} ({cut}) {below} {above}"
            conditions.extend([check_term(below,low,path),check_term(above,high,path)])
            children = [below,above]
            child_boxes = [low,high]
        elif kind in ("area","geometry","lift"):
            stage = stages[-1]
            geo = Core(word,stage)
            sign_rows,known = sign_literals(geo,stage)
            signs = ",\n    ".join(sign_rows)
            leaf = label + "End"
            if kind == "geometry":
                leaf_kind = "GeometricLeaf"
                payload = f"⟨[{signs}],\n   {render_geometry(geo,known,stage['terminal'])}⟩"
                n = 0
                records = []
                body = f".geometry {leaf}"
            elif kind == "area":
                leaf_kind = "AreaLeaf"
                payload,n,records = area_terminal(word,stage,signs,geo,known)
                body = f".area {leaf}"
            else:
                leaf_kind = "WeightedLeaf"
                payload,n,records = weighted_terminal(word,stage,lift,signs,geo,known)
                body = f".weighted {leaf}"
            node_data.append(f"def {leaf} : {leaf_kind} :=\n  {payload}\n")
            proofs.extend(leaf_check(leaf,leaf_kind,scope,lean_box(current),facts,len(sign_rows),n,records))
        elif kind != "coordinate":
            raise ValueError((kind,name))
        assert (lift is None) == (kind != "lift")
        if not children:
            box_term = lean_box(current) if kind == "coordinate" else leaf+"Input"
            condition = f"{leaf}.check {scope} {box_term} {facts}"
            conditions.append(condition)
            checked.append((condition,f"{leaf}_checked"))
        else:
            checked.extend(
                (condition,f"Branch.check_at_box (updated := {lean_box(box)}) {child}_checked (by decide +kernel)")
                for condition,child,box in zip(conditions[-len(children):],children,child_boxes,strict=True)
            )
        for prefix,_ in reversed(wrap):
            body = f"{prefix} ({body})"
        node_data.extend(proofs)
        if children and node_data:
            part = name.capitalize()
            if not tree_only:
                checked_module(internal / f"{part}.lean",f"Refinements at split {name} in the {model} table.",node_data)
            imports.add(f"{MODULE}.Tables.{model.capitalize()}.Internal.{part}")
            node_data = []
        node_data.append(f"def {label} : Branch :=\n  {body}\n")
        proof = f"theorem {label}_checked : {check_term(label,entry_box,path)} = true := by\n"
        expression = " && ".join(conditions)
        for _,check in reversed(wrap):
            expression = f"{check} && ({expression})"
        available = []
        for i,(condition,earlier) in enumerate(checked):
            name_check = f"hCheck{i}"
            proof += f"  have {name_check} : ({condition}) = true := {earlier}\n"
            available.append(name_check)
        proof += f"  change ({expression}) = true\n"
        proof += "  rw [" + ", ".join(available) + "] <;> decide +kernel\n"
        node_data.append(proof)
        if not children:
            name_module = f"{MODULE}.Tables.{model.capitalize()}.{name.capitalize()}"
            if not splits_only and not tree_only:
                checked_module(modules / f"{name.capitalize()}.lean",f"Checked leaf {name} of the {model} table.",node_data)
            imports.add(name_module)
        else:
            declarations.extend(node_data)
        return label

    root = emit("r",start,[])
    leaf_imports = "\n".join("public import " + x for x in sorted(imports))
    if model == "bittt":
        conclusion = """theorem bittt_excludes : ExcludesLowerWord := by
  intro h c d f Y Z P Q R S hw hy ho
  let T : Setting .bittt h c d f Y Z P Q R := ⟨S,hw,fun _ => hy,fun _ => ho⟩"""
    else:
        order = "ho rfl" if model == "mmpm" else "by rcases e with e | e <;> cases e"
        conclusion = f"""theorem {model}_excludes : ExcludesWord .{model} := by
  intro h c d f Y Z P Q R S hw ho
  let T : Setting .{model} h c d f Y Z P Q R := ⟨S,hw,(by intro e; cases e),fun e => {order}⟩"""
    out = f"""module

public import {MODULE}.{model.capitalize()}Global
public import {MODULE}.Branches
public import {MODULE}.Coverage
{leaf_imports}

/-! The inherited boxes, sign tree and leaf certificates of the {model} chamber. -/

@[expose] public section

noncomputable section
namespace {MODULE}

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)
open Pentagon (labelsOK)
open CentralPairSidePairTop (outwardCheck)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

""" + "\n".join(declarations) + f"""
theorem {model}Tree_checked :
    {root}.check .{model} {model}GlobalSecond.coordinate.final (initial .{model}) = true :=
  {root}_checked

{conclusion}
  exact Branch.sound T ({model}Global_box T) T.initial_signs {model}Tree_checked

end {MODULE}
"""
    write_data(DIRECTORY / f"{model.capitalize()}Tree.lean",out)
    if word == "mmmm" and not splits_only and not tree_only:
        for chart in ("rmmmmpmmmm", "rmmmmpmmp", "rmmpppppp"):
            partition_chart(word,chart)


def partition_chart(word, chart):
    """Place consecutive groups of checked declarations in separate Lean modules."""
    model = word.replace("bittt-pmmp","bittt").capitalize()
    directory = DIRECTORY / "Tables" / model
    chart_path = directory / f"{chart.capitalize()}.lean"
    source = chart_path.read_text()
    starts = list(re.finditer(r"^(?:def|theorem) [a-zA-Z_]",source,re.M))
    if not starts:
        previous = directory / f"{chart.capitalize()}Parts"
        parts = list(previous.glob("Part*.lean"))
        if parts:
            return
        raise ValueError(f"generate the chart before partitioning it: {chart}")
    header = source[:starts[0].start()]
    end = source.rindex(f"end {MODULE}")
    declared = [source[first.start():(starts[i+1].start() if i+1<len(starts) else end)]
                for i,first in enumerate(starts)]
    parts = directory / f"{chart.capitalize()}Parts"
    parts.mkdir(exist_ok=True)
    for previous in parts.glob("Part*.lean"):
        previous.unlink()
    prior = f"{MODULE}.Branches"
    for j,(first,count) in enumerate(pieces(len(declared),18)):
        text = header.replace(f"public import {MODULE}.Branches",f"public import {prior}")
        (parts / f"Part{j}.lean").write_text(text + "".join(declared[first:first+count]) + f"end {MODULE}\n")
        prior = f"{MODULE}.Tables.{model}.{parts.name}.Part{j}"
    chart_path.write_text(f"module\n\npublic import {prior}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=("mmmm","mmpm","ppmp","bittt-pmmp"))
    parser.add_argument("--tree", action="store_true", help="emit the complete chamber tree")
    parser.add_argument("--partition", metavar="CHART", help="partition a generated chart into checked modules")
    parser.add_argument("--splits-only", action="store_true", help="keep generated leaf modules")
    parser.add_argument("--tree-only", action="store_true", help="rewrite the checked case assembly without changing checks")
    args = parser.parse_args()
    if args.partition:
        partition_chart(args.word,args.partition)
    elif args.tree_only:
        full_tree(args.word,tree_only=True)
    else:
        global_tables(args.word)
        if args.tree or args.splits_only:
            full_tree(args.word,args.splits_only)
