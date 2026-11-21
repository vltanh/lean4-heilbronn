#!/usr/bin/env python3
"""Transcribe the physical coordinate refinements following a BIIR area stage."""

import argparse
from fractions import Fraction
from itertools import product
from math import floor, ceil, prod

from port_n10_biir_areas import SOURCE, DEST, NAMESPACE, Tables, RegionGeometry
from port_n10_biir_areas import lean_bracket, linear_relation, quad_relation, initial_pentagon, rat, flag, lean_list, wrapped
from audit_c1_iirtt_lifted import rational_sqrt_floor
from audit_n6_biir import right_contact_ranges
from audit_n6_biir_core import REFINED_RIGHT, UPPER_SUMS, staged_sources
from port_n10_biir_axes import projected_premise
from port_n10_biir_lower import lower_placement, retained_lower, upper_sum
from port_n10_biir_envelopes import envelope


def physical_poly(poly):
    return lean_list(f"({rat(c)},{lean_list(map(str, xs))})" for xs,c in poly.items())


def rational_box(box):
    return lean_list(f"({rat(a)},{rat(b)})" for a,b in box)


def read_box(index, side):
    return (f"(by have hh := (hbox {index}).{'1' if side == 'lower' else '2'}; "
            "norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)")


def area_bound(word, side, stage, source, name):
    sign = RegionGeometry.sign(stage["signs"], word)
    lower = side == "lo"
    value = source.bounds[word][not lower]
    t = lean_bracket(word)
    return f"""  have {name} := exported_hold S hbox hs
    (⟨areaIndex {t},{flag(lower)},{rat(value)}⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at {name}
  rw [← signed_areaVars_index {t} {flag(sign > 0)} hs (by decide) (by decide +kernel)] at {name}
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at {name}"""


def contact_refinement(name, stage, source):
    inputs = [(0,"a",True),(1,"b",True),(2,"c",False),(4,"f",False),(5,"h",False),(13,"(X 3).2",True)]
    values = [source.box[i][not low] for i,_,low in inputs]
    bound_names = [f"hr{i}" for i in range(6)]
    eL,eU = source.box[3]
    jU = source.box[12][1]
    lines = ["  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors",
             "  have hj := (S.free_open 3).2.1.le", "  have hk := (S.free_open 3).2.2.1.le"]
    for (i,coord,low),value,bound in zip(inputs,values,bound_names):
        inequality = f"{rat(value)} ≤ {coord}" if low else f"{coord} ≤ {rat(value)}"
        lines.append(f"  have {bound} : {inequality} := {read_box(i,'lower' if low else 'upper')}")
    lines += [f"  have heL : {rat(eL)} ≤ e := {read_box(3,'lower')}",
              f"  have heU : e ≤ {rat(eU)} := {read_box(3,'upper')}",
              f"  have hjU : (X 3).1 ≤ {rat(jU)} := {read_box(12,'upper')}"]
    costs = {word: source.bounds[word][0] for word in ('ABC','ABH','BCS','CES','EFH')}
    forms = {'ABC':'(c-b)*a', 'ABH':'(h-a)*b', 'BCS':'(c-b)*(X 3).2',
             'CES':'e*((X 3).1-c)-(1-c)*(X 3).2','EFH':'1-e-(1-f)*(h-e)'}
    for word,value in costs.items():
        lines.append(area_bound(word,'lo',stage,source,'ha'+word))
        lines.append(f"  have h{word} : {rat(value)} ≤ {forms[word]} := by nlinarith only [ha{word}]")

    def endpoint(k,value,proof):
        old = values[k]
        if (value <= old if inputs[k][2] else old <= value):
            return
        _,coord,low = inputs[k]
        values[k] = value
        new = bound_names[k] + "'"
        bound_names[k] = new
        inequality = f"{rat(value)} ≤ {coord}" if low else f"{coord} ≤ {rat(value)}"
        lines.append(f"  have {new} : {inequality} := {proof}")

    def outward(value,lower):
        return Fraction((floor if lower else ceil)(10**6*value),10**6)

    for _ in range(4):
        a,b,c,f,h,k = values
        endpoint(3,c,f"hfc.trans {bound_names[2]}")
        f = values[3]
        if 1-eL-costs['EFH'] < 0 or c <= b:
            break
        raw = eL+(1-eL-costs['EFH'])/(1-f)
        endpoint(4,outward(raw,False),f"(refine_height heL heh (hb.le.trans hbf) {bound_names[3]} (by norm_num) hEFH).trans (by norm_num)")
        for index,word,positive in [(0,'ABC','ha.le'),(5,'BCS','hk')]:
            raw = costs[word]/(c-b)
            endpoint(index,outward(raw,True),f"le_trans (by norm_num) (refine_floor (upper := {rat(c-b)}) (by norm_num)\n"
                     f"    (by linarith only [{bound_names[2]},{bound_names[1]}]) {positive} h{word})")
        a,b,c,f,h,k = values
        if h <= a or eU <= k:
            break
        raw = costs['ABH']/(h-a)
        endpoint(1,outward(raw,True),f"le_trans (by norm_num) (refine_floor (upper := {rat(h-a)}) (by norm_num)\n"
                 f"    (by linarith only [{bound_names[4]},{bound_names[0]}]) hb.le hABH)")
        raw = 1-(costs['CES']+eL*(1-jU))/(eU-k)
        endpoint(2,outward(raw,False),f"(refine_contact_upper (by norm_num) heL heU hjU hj {bound_names[5]} hc.le (by norm_num) hCES).trans (by norm_num)")
    endpoint(3,values[2],f"hfc.trans {bound_names[2]}")
    index,_ = REFINED_RIGHT[name]
    field = next(i for i,data in enumerate(inputs) if data[0] == index)
    assert values[field] == source.right_refinement[index]
    lines += ["  norm_num [IntervalCertificate.Polynomial.eval,physical]",f"  linarith only [{bound_names[field]}]"]
    return "\n".join(lines)


def bound_proof(name, stage, source):
    if name in REFINED_RIGHT:
        return contact_refinement(name,stage,source)
    if name.startswith("biir_core_axis_"):
        return projected_premise(name,stage,source,read_box,area_bound)
    if name in UPPER_SUMS:
        return upper_sum(name,stage,source,read_box,area_bound)
    if name.startswith("biir_retained_lower_"):
        return retained_lower(name,stage,source,read_box,area_bound,physical_poly)
    if name.startswith("envelope_"):
        return envelope(name,stage,source,area_bound,physical_poly)
    if name.startswith("biir_central_") or name == "biir_lower_ear_cost":
        return lower_placement(name,stage,source,read_box)
    if name in ("lower_cost","lower_sum","biir_lower_sum"):
        if name == "lower_cost":
            proof = "S.lower_support_cost"
        elif name == "lower_sum":
            proof = "S.lower_coordinate_sum S.anchors.2.2.2.2.2.1.le S.anchors.2.2.1.le"
        else:
            maximum = max(source.box[2][1],source.box[5][1])
            hC,hH = (source.box[i][1] for i in (2,5))
            proof = f"""S.lower_coordinate_sum (M := {rat(maximum)})
    ((show c ≤ {rat(hC)} from {read_box(2,'upper')}).trans (by norm_num))
    ((show h ≤ {rat(hH)} from {read_box(5,'upper')}).trans (by norm_num))"""
        return f"""  have hc := {proof}
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hc ⊢
  linarith only [hc]"""
    if name.startswith(("lo_", "hi_")):
        side, word = name.split("_")
        return f"""{area_bound(word,side,stage,source,'hb')}
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]"""

    if name.startswith("order_"):
        hn = {"order_ea":"hae", "order_he":"heh", "order_fb":"hbf", "order_cf":"hfc"}[name]
        return f"""  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [{hn}]"""

    if name in ("biir_right_occupied_cost", "biir_right_span", "biir_left_span"):
        right = name != "biir_left_span"
        edge,direction = ("BE",-1) if right else ("AF",1)
        labels = 'PQR' if name == "biir_right_occupied_cost" else 'QR'
        p = next(p for p in labels if RegionGeometry.sign(stage["signs"],edge+p) == direction)
        i = 'PQR'.index(p)
        lemma = {"biir_right_occupied_cost":"occupied_right_cost", "biir_right_span":"right_wing_span",
                 "biir_left_span":"left_wing_span"}[name]
        return f"""  have hd := Bracket.read_sound hs (b := {lean_bracket(edge+p)}) (sg := {flag(direction>0)}) (by decide +kernel)
  have hc := S.{lemma} {i} hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]"""

    if name in ("right_cost", "right_actual", "biir_right_x"):
        proof = {"right_cost":"S.right_contact_cost", "right_actual":"S.ear_bounds.right_box_cost",
                 "biir_right_x":"S.right_abscissa"}[name]
        return f"""  have hb := {proof}
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]"""

    if name == "biir_right_contact_span":
        return """  have hc := S.right_contact_span
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hc]"""

    if name in ("biir_b_floor", "biir_c_cap", "biir_f_cap", "biir_h_cap"):
        lo, hi = source.box[3]
        rows = [row for row in right_contact_ranges() if lo <= row[1] and row[0] <= hi]
        blo, chi, hhi = min(row[2] for row in rows), max(row[3] for row in rows), max(row[4] for row in rows)
        field = {"biir_b_floor":"1", "biir_c_cap":"2.1", "biir_f_cap":"2.2.1", "biir_h_cap":"2.2.2"}[name]
        return f"""  have hb := S.contact_band_bounds (eLo := {rat(lo)}) (eHi := {rat(hi)})
    (bLo := {rat(blo)}) (cHi := {rat(chi)}) (hHi := {rat(hhi)})
    ⟨{read_box(3, "lower")},{read_box(3, "upper")}⟩ (by decide +kernel)
  have hm := hb.{field}
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]"""

    if name in ("biir_right_x_chord", "biir_right_x_span"):
        b_floor, c_cap, e_cap, k_floor = (source.box[1][0],source.box[2][1],source.box[3][1],source.box[13][0])
        field = 1 if name == "biir_right_x_chord" else 2
        return f"""  have hbl : {rat(b_floor)} ≤ b := {read_box(1, "lower")}
  have hcu : c ≤ {rat(c_cap)} := {read_box(2, "upper")}
  have hspan : c-b ≤ ({rat(c_cap-b_floor)} : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := {rat(e_cap)}) (kL := {rat(k_floor)})
    {read_box(3, "upper")} hspan {read_box(13, "lower")}).{field}
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]"""

    if name in ("biir_spanHA", "biir_spanBC"):
        pair = name[-2:]
        p,q = (RegionGeometry.key(v+"QR") for v in pair)
        total = source.bounds[p][0]+source.bounds[q][0]
        direction = source.across(pair)
        width, anchor, distance, bounds = (("h-a","hah","((X 2).1-(X 1).1)","AEH") if pair=='HA' else
                                          ("c-b","hbc","((X 2).2-(X 1).2)","BCF"))
        if direction < 0:
            distance = f"-{distance}"
        maximum = source.bounds[bounds][1]
        return f"""  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
{area_bound(p,'lo',stage,source,'hp')}
{area_bound(q,'lo',stage,source,'hq')}
{area_bound(bounds,'hi',stage,source,'hu')}
  have hd : ({rat(total)} : ℝ) ≤ ({width})*({distance}) := by nlinarith only [hp,hq]
  have hm : {width} ≤ ({rat(maximum)} : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < {rat(total)}) (sub_pos.mpr {anchor}) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]"""

    if name.startswith("linear_"):
        index = int(name.split("_")[1])
        _, proof = linear_relation(stage["area"]["relations"][index], stage["signs"])
        return f"""  have hc := {proof}
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]"""

    if name.startswith("quad_"):
        index = int(name.split("_")[1])
        _, proof = quad_relation(stage["area"]["relations"][index], stage["signs"])
        return f"""  have hc := {proof}
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]"""

    if name.startswith(("pent_hiX_", "pent_hiY_")):
        mode, index = name.rsplit("_",1)
        rel = stage["area"]["relations"][int(index)]
        x, y, z, rate = source.pent(int(index))
        hi, positive = (x,y) if mode == "pent_hiX" else (y,x)
        t = lean_bracket(hi)
        u = lean_bracket(positive)
        signs = stage["signs"]
        sg = lambda word: flag(RegionGeometry.sign(signs,word) > 0)
        hull = rel["witness"][1]
        a,b,c,d,e = hull
        canon = RegionGeometry.key
        floors = [[tri,"lo",source.bounds[tri][0],None,rational_sqrt_floor(source.bounds[tri][0])]
                  for tri in map(canon,(a+b+c,b+c+d,c+d+e))]
        endpoints = [[tri,side,source.bounds[tri][side=="hi"],None]
                     for tri,side in [(x,"lo"),(z,"hi"),(y,"lo"),(canon(b+d+e),"hi")]]
        gain = rate - sum(row[-1] for row in floors)**2
        support = initial_pentagon(hull,floors,endpoints,gain,signs,use_export=True)
        return f"""  have hc := {support}
  have hb := exported_hold S hbox hs (⟨areaIndex {t},false,{rat(source.bounds[hi][1])}⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index {t} {sg(hi)} hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea {sg(positive)} (Bracket.eval W {u}) := by
    rw [signed_areaVars_index {u} {sg(positive)} hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex {u})).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]"""

    raise ValueError("Unsupported coordinate premise " + name)


def render_coordinate_stage(edges, node, n, table=None):
    table = table or Tables(SOURCE / edges)
    stage = table.node(node)[0][n]
    row = stage["coordinate"]
    source = staged_sources(tuple(edges.split("_")), stage)
    factor_indices = {}
    steps, completed = [], []
    current = [list(pair) for pair in source.box]
    for cut in row["trace"]:
        new_low, new_high = map(type(source.box[0][0]), cut["new"])
        index = cut["target"]
        assert current[index] == list(map(type(new_low), cut["old"]))
        factor = factor_indices.setdefault(cut["factor"], len(factor_indices))
        if new_low != current[index][0]:
            steps.append(f"⟨{factor},{index},true,{rat(new_low)}⟩")
        if new_high != current[index][1]:
            steps.append(f"⟨{factor},{index},false,{rat(new_high)}⟩")
        current[index] = [new_low,new_high]
        if len(steps) >= 8:
            completed.append((steps,rational_box(current)))
            steps = []
    if steps:
        completed.append((steps,rational_box(current)))

    contradiction = row["contradiction"]
    terminal_index = None
    if contradiction:
        assert contradiction["kind"] == "empty-endpoint-union"
        terminal_index = factor_indices.setdefault(contradiction["factor"],len(factor_indices))
        factor = source[contradiction["factor"]]
        used = sorted({i for monomial in factor for i in monomial})
        upper = max(sum(c*prod(vertex[positions[i]] for i in monomial) for monomial,c in factor.items())
                    for positions in [dict(zip(used,range(len(used))))]
                    for vertex in product(*(current[i] for i in used)))
        assert upper < 0

    tag = f"{node.capitalize()}Stage{n}"
    target = f"{NAMESPACE}.AreaTables.{edges.replace('_','')}.{tag}"
    proofs = {name:bound_proof(name,stage,source) for name in factor_indices}
    extra_imports = []
    if set(factor_indices) & REFINED_RIGHT.keys():
        extra_imports.append("ContactRefinement")
    if any("contact_quad_caps" in proof for proof in proofs.values()):
        extra_imports.append("ContactCeilings")
    if any("quad_diagonal_of_signs" in proof for proof in proofs.values()):
        extra_imports.append("QuadSpread")
    if any("occupied_right_cost" in proof or "_wing_span" in proof for proof in proofs.values()):
        extra_imports.append("OccupiedRight")
    if any("crossing_of_signs" in proof for proof in proofs.values()):
        extra_imports.append("AxisDirections")
    if any("S.right_contact_span" in proof for proof in proofs.values()):
        extra_imports.append("RightContactSpan")
    if any("lower_budget" in proof or "upper_sum_of_floors" in proof for proof in proofs.values()):
        extra_imports.append("LowerCuts")
    if any("opposite_triangle_support" in proof for proof in proofs.values()):
        extra_imports.append("QuadRelations")
    if any(any(word in proof for word in ('S.central_strip','S.lower_ear_cost','S.lower_support_cost','S.lower_coordinate_sum'))
           for proof in proofs.values()):
        extra_imports.append("LowerPlacement")
    extra_import = "".join(f"\npublic import {NAMESPACE}.{name}" for name in extra_imports)
    document = f"""module

public import {target}
public import {NAMESPACE}.BoxCosts{extra_import}

/-! The coordinate refinements following {edges}/{node}-{n}. -/

@[expose] public section

noncomputable section
namespace {target}.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X
"""
    factor_proofs = []
    for name,index in factor_indices.items():
        proof = proofs[name]
        uses_setting = "S." in proof or "S hbox" in proof
        uses_box = "hbox" in proof
        uses_signs = " hs" in proof
        settings = ["S" if uses_setting else "_S", "hbox" if uses_box else "_hbox", "hs" if uses_signs else "_hs"]
        document += f"""
def factor{index} : Polynomial := {physical_poly(source[name])}

theorem factor{index}_nonneg ({settings[0]} : Setting a h b c e f X)
    ({settings[1]} : box.Holds phys) ({settings[2]} : AllHold (SFact.Holds W) facts) :
    0 ≤ factor{index}.eval phys := by
  unfold factor{index}
{proof}
"""
        factor_proofs.append(f"factor{index}_nonneg S hbox hs")
    factor_body = (f"  simp only [factors,List.forall_mem_cons]\n"
                   f"  exact ⟨{wrapped(factor_proofs,1)},List.forall_mem_nil _⟩"
                   if factor_proofs else "  exact List.forall_mem_nil _")
    document += f"""
def factors : List Polynomial := {lean_list(f'factor{j}' for j in range(len(factor_indices)))}

theorem factors_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
{factor_body}
"""
    old = "box"
    for j,(cuts,new) in enumerate(completed):
        document += f"""
def cuts{j} : List Cut :=
  [{wrapped(cuts,2)}]

def state{j} : Box := {new}

theorem cuts{j}_checked : refineBox factors {old} cuts{j} = some state{j} := by decide +kernel
"""
        old = f"state{j}"
    forwards = ["  exact hbox"]
    if completed:
        forwards = ["  have hf := factors_nonneg S hbox hs"]
        forwards += [f"  {'exact' if j == len(completed)-1 else 'have h'+str(j)+' :='} refineBox_sound"
                     f" {'hbox' if j==0 else 'h'+str(j-1)} hf cuts{j}_checked" for j in range(len(completed))]
    document += f"""
theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : {old}.Holds phys := by
{chr(10).join(forwards)}
"""
    if terminal_index is not None:
        document += f"""
theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hb := refined S hbox hs
  have h0 := factor{terminal_index}_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor{terminal_index})
    (by decide +kernel) {old}.lower {old}.upper phys {rat(upper)} (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]
"""
    document += f"\nend {target}.Coordinates\n"
    path = DEST / edges.replace("_", "") / tag / "Coordinates.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(document)
    return document


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges")
    parser.add_argument("node")
    parser.add_argument("stage", type=int)
    ns = parser.parse_args()
    render_coordinate_stage(ns.edges, ns.node, ns.stage)
