#!/usr/bin/env python3
"""Transcribe the BRTT geometric factors and initial coordinate replays."""

import argparse
from fractions import Fraction
import sys

from port_n10_brtt_signs import (
    BASE, DEST, LABELS, ROOT, bracket, known_sign, lean_list, read_catalogue,
    write_context,
)

sys.path.insert(0, str(ROOT / "n10" / "hand"))
from audit_c1_iirtt_lifted import SIX_AREAS


def rat(value):
    return f"({Fraction(value)})"


def box(low, high):
    return lean_list(f"({rat(a)},{rat(b)})" for a, b in zip(low, high, strict=True))


def signed_cap(word, value, ctxt):
    orientation = known_sign(ctxt["known"], word)
    sign = str(orientation > 0).lower()
    poly = lean_list(f"({rat(c*orientation)},[{','.join(map(str, axes))}])"
                     for axes,c in SIX_AREAS[word].items())
    if Fraction(value) == 1:
        square = " ".join(f"(S.domain.square_physical ⟨{LABELS.index(ch)},by decide⟩)" for ch in word)
        return f"""  have hbound : sgArea {sign} (Bracket.eval W {bracket(word)}) ≤ 1 := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := {bracket(word)}) (sg := {sign}) (by decide +kernel))]
    exact Nine.ThreeInteriorTriangles.abs_sarea_le_one {square}
"""
    return f"""  have hbound : sgArea {sign} (Bracket.eval W {bracket(word)}) ≤ {rat(value)} := by
    let p : Polynomial := {poly}
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys {rat(value)}
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
"""


def support(source, ctxt):
    tag,hull,*rest = source
    named = " ".join(f"({name} := {LABELS.index(ch)})" for name,ch in zip('abcde',hull))
    if tag == 'pentagon':
        return f"S.domain.pentagon_support hs {named} (sg := true) (by decide) (by decide +kernel)"
    assert tag == 'quad'
    occupants,rate = rest
    rate = Fraction(rate)
    if rate == Fraction(1457,250):
        assert len(occupants) == 1
        points = ' '.join(str(LABELS.index(ch)) for ch in hull+occupants[0])
        return f"endpoint_support_checked S.domain hs {points} (by decide +kernel) (by decide +kernel)"
    a,b,c,d = hull
    inside = lambda u,v,w,p: all(known_sign(ctxt['known'],e+p) > 0 for e in (u+v,v+w,w+u))
    zs = [p for p in occupants if inside(a,c,d,p)]
    ws = [p for p in occupants if inside(b,c,d,p)]
    costs = [1,3,Fraction(694,93)]
    k,l = costs[len(zs)],costs[len(ws)]
    if (rate-k-l)**2 > 4*k*l:
        raise ValueError(f"Quadrilateral support at rate {rate} needs the endpoint bound")
    ids = ' '.join(str(LABELS.index(ch)) for ch in hull)
    pi,zi,wi = (lean_list(str(LABELS.index(ch)) for ch in pts) for pts in (occupants,zs,ws))
    return (f"LowerUpperPairSide.opposite_triangle_support S.domain hs {ids} true {pi} {zi} {wi}\n"
            f"    {rat(rate)} {rat(k)} {rat(l)} (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
            "    (by norm_num) (by norm_num) (by norm_num)\n"
            "    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])")


def render_factor(entry, ctxt, positive, table, catalogue, context):
    tag, *data = entry["why"]
    if tag == "actual-area":
        tri, occupants = data
        sign = str(known_sign(ctxt["known"], tri) > 0).lower()
        ps = lean_list(str(LABELS.index(ch)) for ch in occupants)
        return f"""  have ht' := S.domain.triangle_checked hs (t := {bracket(tri)}) (sg := {sign})
    (ps := {ps}) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']"""
    if tag == "anchor-cap":
        tri, cap, axis, occupants = data
        field = {("ABC",1): "1", ("ABE",0): "2.1", ("ABF",0): "2.2.1",
                 ("ABH",0): "2.2.2.1", ("ACF",0): "2.2.2.2.1", ("ACH",0): "2.2.2.2.2.1",
                 ("AEF",0): "2.2.2.2.2.2.1", ("BCH",0): "2.2.2.2.2.2.2.1",
                 ("BCH",1): "2.2.2.2.2.2.2.2.1", ("BEF",0): "2.2.2.2.2.2.2.2.2.1",
                 ("CEF",0): "2.2.2.2.2.2.2.2.2.2.1", ("EFH",0): "2.2.2.2.2.2.2.2.2.2.2"}[cap,axis]
        sign = str(known_sign(ctxt["known"], tri) > 0).lower()
        ps = lean_list(str(LABELS.index(ch)) for ch in occupants)
        return f"""  have hcost := S.domain.triangle_checked hs (t := {bracket(tri)}) (sg := {sign})
    (ps := {ps}) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := {bracket(tri)}) (sg := {sign}) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := {bracket(cap)}) (t := {bracket(tri)})
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.{field}
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]"""
    if tag == "contact-order":
        contacts = {"ha": "hah.le", "ea": "hae", "he": "heh", "fb": "hbf", "cf": "hfc"}
        return f"""  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [{contacts[data[0]]}]"""
    if tag == "endpoint-lower":
        amount = Fraction(data[0])
        if amount == Fraction(1457, 250) * Fraction(93, 1000):
            return "  linarith only [S.lower_cost]"
        for tri, other in [("ACP", "Or.inl"), ("HBP", "Or.inr")]:
            if ctxt["known"].get("".join(sorted(tri))) is None:
                continue
            if known_sign(ctxt["known"], tri) < 0:
                return f"""  have ht' := Bracket.read_sound hs (b := {bracket(tri)}) (sg := false) (by decide +kernel)
  linarith only [S.ear_cost ({other} ht')]"""
        raise ValueError(f"Missing occupied ear for {amount}")
    if tag == "top-hull":
        sign = str(positive).lower()
        return f"""  have hv := S.top_cost {sign} ht
  norm_num [topCost] at hv
  nlinarith only [hv]"""
    if tag == "right-clearance":
        field = {"x": "1", "y": "2.1", "px": "2.2.1", "py": "2.2.2"}[data[1]]
        return f"  nlinarith only [S.right_factors.{field}]"
    if tag == "right-support" or tag == "top-right-budget":
        source = "S.right_cost"
        if ((tag == "right-support" and len(data) >= 2 and data[1] == "P") or
                (tag == "top-right-budget" and Fraction(data[0]) == Fraction(1457,250)*Fraction(93,1000))):
            source = "S.occupied_right_cost (Bracket.read_sound hs (b := (1,3,6)) (sg := false) (by decide +kernel))"
        if tag == "top-right-budget":
            source = f"S.top_right_budget ({source})"
        return f"  nlinarith only [{source}]"
    if tag == "lower-sum":
        return """  obtain ⟨_,_,_,_,_,hc,_,_,_,_⟩ := S.anchors
  have hh := (S.lower_caps (C := 1) hc.le).2
  norm_num at hh
  linarith only [hh]"""
    if tag == "lower-quad":
        return """  have hv := S.domain.quad_checked hs (q := (5,0,1,2)) (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,quadCost,Nine.QuadrilateralHull.quadArea,sarea] at hv
  nlinarith only [hv]"""
    if tag == "upper-quad":
        return "  nlinarith only [S.upper_quad_cap]"
    if tag in ("central-lower-x", "central-lower-y"):
        axis = "1" if tag.endswith("x") else "2.1"
        return f"""  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).{axis}]"""
    if tag in ("central-floor", "central-sum", "central-budget"):
        common = """  have hC := (hbox 2).2
  have hH := (hbox 5).2
  norm_num [initial,Box.lower,Box.upper,physical] at hC hH
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
"""
        signs = """  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
"""
        if tag == "central-floor":
            ax = data[0]
            contact = 1 if ax == 0 else 0
            first, second, order, dim = ("hH", "hC", "hbc", "1") if ax == 0 else ("hC", "hH", "hah", "2.2.1")
            return common + signs + f"""  have hL := (hbox {contact}).1
  norm_num [initial,Box.lower,Box.upper,physical] at hL
  have hg := LowerUpperPairSide.central_coordinate_floor {first} {second} hL (by norm_num)
    {order} (by norm_num) (S.free_open 0).{dim}.le (S.central_strip ha hb).{'1' if ax==0 else '2.1'}
  norm_num at hg
  linarith only [hg]"""
        amount = rat(data[0])
        common += f"""  have hprod : h*c ≤ {amount} := by
    nlinarith only [mul_le_mul hH hC (hb₀.trans hbc).le (by norm_num)]
"""
        if tag == "central-sum":
            return common + """  have hs' := S.lower_sum hprod
  norm_num at hs'
  linarith only [hs']"""
        return common + signs + """  have harea := (S.central_strip ha hb).2.2
  have hscale := mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (sub_pos.mpr hah).le (sub_pos.mpr hbc).le)
  nlinarith only [harea,hscale]"""
    if tag == "support-envelope":
        source,x,y,_,value = data
        ysign = str(known_sign(ctxt["known"], y)>0).lower()
        return signed_cap(x,value,ctxt) + f"""  have hbase := {support(source,ctxt)}
  have hy' : 0 ≤ sgArea {ysign} (Bracket.eval W {bracket(y)}) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := {bracket(y)}) (sg := {ysign}) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]"""
    if tag == "weighted-barycentric":
        outer,inner,weights,value,axis = data
        assert not positive and (outer,inner) == ('R','S') and all(Fraction(w)==1 for w in weights)
        value = Fraction(value)
        omega = value * Fraction(93,1000)
        lowE,lowF = (Fraction(table["initial"]["low"][i]) for i in (3,4))
        if (1-lowE)*(1-lowF) == omega:
            source = f"""  have hE := (hbox 3).1
  have hF := (hbox 4).1
  norm_num [initial,Box.lower,Box.upper,physical] at hE hF
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hm := mul_le_mul (sub_le_sub_left hE 1) (sub_le_sub_left hF 1)
    (sub_nonneg.mpr (hfc.trans_lt hc).le) (by norm_num)
  have hcap : sarea (f,1) (1,e) (X 2) ≤ {rat(value)}*(93/1000) := by
    nlinarith only [S.top_area_bound (S.free_open 2).mem,hm]
"""
        else:
            assert omega in (Fraction(5243,10000),Fraction(44287,125000))
            cost = "S.right_cost" if omega == Fraction(5243,10000) else (
                "S.occupied_right_cost (Bracket.read_sound hs (b := (1,3,6)) (sg := false) (by decide +kernel))")
            source = f"""  have hb := (lower_contacts_gt S.anchors S.clearance).2
  have hcap : sarea (f,1) (1,e) (X 2) ≤ {rat(value)}*(93/1000) := by
    linarith only [S.top_area_bound (S.free_open 2).mem,S.top_right_budget ({cost}),hb]
"""
        field = ('1','2.1','2.2.1','2.2.2')[axis]
        return source + f"  nlinarith only [(S.weighted_top ht hcap).{field}]"
    if tag == "earlier-area":
        row = data[0]
        stage,index = map(int,row['ref'].split(':'))
        earlier = f"Context{catalogue['stages'][stage]['context']}"
        tri = bracket(row['triangle'])
        sign = str(known_sign(ctxt['known'],row['triangle'])>0).lower()
        return f"""  have hs' : AllHold (SFact.Holds W) {earlier}.given := by
    have hn : {earlier}.given.all ({context}.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage{stage}Areas.bound{index} S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index {tri} {sign} hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]"""
    raise ValueError(f"Missing factor rule {entry['why']}")


def stage_name(number):
    return "RootCoordinates" if number == 0 else f"Stage{number}Coordinates"


def used_factors(table, terminal):
    used = {str(row['factor']) for row in table['steps']}
    if terminal and terminal['kind'] == 'interval':
        used.add(str(terminal['reason']['factor']))
    if terminal and terminal['kind'] == 'coordinate':
        used.update(str(row['witness']['factor']) for row in terminal['certificate']['sources']
                    if row['kind'] == 'physical')
    return {k: v for k, v in table['factors'].items() if k in used}


def write_stage(positive, catalogue, number):
    setting = "Convex" if positive else "Triangular"
    stage = catalogue["stages"][number]
    assert stage["id"] == number
    context = f"Context{stage['context']}"
    ctxt = catalogue["contexts"][stage["context"]]
    write_context(positive, stage["context"], ctxt)
    folder = f"{BASE}.Tables.{setting}"
    module = f"{folder}.{stage_name(number)}"
    orient = str(positive).lower()
    table = stage["box"]
    coordinates = catalogue["hypotheses"]["variables"]
    initial = box(table["initial"]["low"], table["initial"]["high"])
    terminal = next((t for t in catalogue["terminals"] if t["stage"] == number), None)
    interval = terminal["reason"]["factor"] if terminal and terminal["kind"] == "interval" else None
    factors = used_factors(table, terminal)
    factor_ids = {int(k): i for i, k in enumerate(factors)}
    lower_signs = {tri: known_sign(ctxt["known"], tri) if "".join(sorted(tri)) in ctxt['known'] else 0
                   for tri in ("ACP", "HBP")}
    ear = next((t for t,v in lower_signs.items() if v < 0), None)
    central = all(v > 0 for v in lower_signs.values())
    flags = f"{orient} {str(table['coarseVersion']==2).lower()} {str(bool(ear)).lower()} {str(central).lower()}"
    impossible = "(by intro h; cases h)"
    hear = impossible if not ear else (
        f"(fun _ => {'Or.inl' if ear == 'ACP' else 'Or.inr'}\n"
        f"      (Bracket.read_sound hs (b := {bracket(ear)}) (sg := false) (by decide +kernel)))")
    hcentral = impossible if not central else (
        "(fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),\n"
        "      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)")
    parent_id = table["parent"]
    start = f"coarseBox {flags}"
    extra_imports = ""
    hstart = f"  have hstart := S.coarse_box {flags} ht {hear} {hcentral}\n"
    if parent_id is not None:
        parent = stage_name(parent_id)
        parent_ctx = f"Context{catalogue['stages'][parent_id]['context']}"
        extra_imports = f"\npublic import {folder}.{parent}"
        start = f"intersectBoxes ({start}) {parent}.final"
        hstart += f"""  have hs' : AllHold (SFact.Holds W) {parent_ctx}.given := by
    have hc : {parent_ctx}.given.all ({context}.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart ({parent}.final_holds S ht hs')
"""
    earlier = sorted({int(e['why'][1]['ref'].split(':')[0]) for e in factors.values()
                      if e['why'][0] == 'earlier-area'})
    for previous in earlier:
        assert previous < number
        extra_imports += f"\npublic import {folder}.Stage{previous}Areas"
    pieces = []
    for key, entry in factors.items():
        i = factor_ids[int(key)]
        p = lean_list(f"({rat(coeff)},[{','.join(map(str, axes))}])" for axes, coeff in entry["terms"])
        proof = render_factor(entry, ctxt, positive, table, catalogue, context)
        pieces.append(f"""def factor{i} : Polynomial := {p}

theorem factor{i}_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) {context}.facts) : 0 ≤ factor{i}.eval phys := by
  norm_num [factor{i},IntervalCertificate.Polynomial.eval,physical]
{proof}
""")
    factor_names = lean_list(f"factor{i}" for i in range(len(factors)))
    factor_proofs = [f"factor{i}_nonneg S ht hbox hs" for i in range(len(factors))]
    if factor_proofs:
        factor_body = ("  simp only [factors,List.forall_mem_cons]\n  exact ⟨" +
                       ",\n    ".join(factor_proofs + ["List.forall_mem_nil _"]) + "⟩")
    else:
        factor_body = "  exact List.forall_mem_nil _"
    low, high = list(table["initial"]["low"]), list(table["initial"]["high"])
    groups = []
    cuts = []
    for row in table["steps"]:
        axis = coordinates.index(row["target"])
        assert list(map(Fraction, [low[axis],high[axis]])) == list(map(Fraction,row["old"]))
        for new, end, lower in zip(row["new"], (low, high), (True, False), strict=True):
            if Fraction(new) == Fraction(end[axis]):
                continue
            cuts.append(f"⟨{factor_ids[row['factor']]},{axis},{str(lower).lower()},{rat(new)}⟩")
            end[axis] = new
            if len(cuts) == 8:
                groups.append((cuts,box(low,high)))
                cuts = []
    if cuts:
        groups.append((cuts,box(low,high)))
    assert box(low, high) == box(table["final"]["low"],table["final"]["high"])
    state = "initial"
    proofs = []
    for i,(cuts,state_value) in enumerate(groups):
        pieces.append(f"""def cuts{i} : List Cut := {lean_list(cuts)}

def state{i} : Box := {state_value}

theorem refine{i} : refineBox factors {state} cuts{i} = some state{i} := by decide +kernel
""")
        state = f"state{i}"
        proofs.append(f"  have h{i+1} := refineBox_sound h{i} hf refine{i}\n")
    leaf = ""
    if interval is not None:
        index = factor_ids[interval]
        leaf = f"""
theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) {context}.given) : False := by
  have hs := {context}.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor{index}.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor{index}_nonneg S ht h0 hs) (by decide +kernel)
"""
    dest = DEST / setting / f"{stage_name(number)}.lean"
    text = f"""module

public import {BASE}.TopWeights
public import {BASE}.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import {folder}.{context}{extra_imports}

/-! The coordinate refinements of stage {number} in the {setting.lower()} BRTT table. -/

@[expose] public section

noncomputable section
namespace {module}

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := {initial}

theorem initial_eq : {start} = initial := by decide +kernel

{chr(10).join(pieces[:len(factors)])}
def factors : List Polynomial := {factor_names}

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) {context}.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
{factor_body}

{chr(10).join(pieces[len(factors):])}
def final : Box := {state}

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) {context}.given) : Box.Holds initial phys := by
  have hs := {context}.facts_hold S ht hgiven
{hstart}  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) {context}.given) : Box.Holds final phys := by
  have hs := {context}.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
{('  have hf := factors_nonneg S ht h0 hs' + chr(10)) if groups else ''}
{''.join(proofs)}  exact h{len(groups)}
{leaf}
end {module}
"""
    if not dest.exists() or dest.read_text() != text:
        dest.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=["triangular", "convex"])
    parser.add_argument("ids", nargs="*", type=int, default=[0])
    args = parser.parse_args()
    positive = args.kind == "convex"
    catalogue = read_catalogue(positive)
    for number in args.ids:
        write_stage(positive, catalogue, number)
