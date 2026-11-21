#!/usr/bin/env python3
"""Translate the coordinate factors using the retained BIIR lower point."""

from fractions import Fraction
from itertools import product
from math import prod

from port_n10_biir_areas import rat, RegionGeometry
from audit_c1_iirtt_lifted import add, mul, var
from audit_n6_biir_core import UPPER_SUMS


def upper_sum(name, stage, source, read_box, area_bound):
    word, coordinate = UPPER_SUMS[name]
    index = 1 + (coordinate == 10)
    cL,cU = source.box[2]
    hL,hU = source.box[5]
    maximum = max(cU,hU)
    abc,abh = (source.bounds[t][0] for t in ('ABC','ABH'))
    lower = max(Fraction(93,250),cL*hL,abc+abh+Fraction(186,1000))
    target = source.bounds[word][0]
    if lower == Fraction(93,250):
        floor = "by linarith only [S.ear_bounds.lower_box_cost]"
    elif lower == cL*hL:
        floor = f"""by
    have hcL : {rat(cL)} ≤ c := {read_box(2,'lower')}
    have hhL : {rat(hL)} ≤ h := {read_box(5,'lower')}
    have hn := mul_le_mul hhL hcL (by norm_num : (0:ℝ) ≤ {rat(cL)})
      (S.anchors.1.trans S.anchors.2.1).le
    linarith only [hn]"""
    else:
        endpoints = [area_bound(t,'lo',stage,source,'h'+t) for t in ('ABC','ABH')]
        proofs = '\n'.join('  '+line for proof in endpoints for line in proof.splitlines())
        floor = f"""by
{proofs}
    nlinarith only [hABC,hABH,S.lower_ear_sum]"""
    return f"""  have hcU : c ≤ {rat(cU)} := {read_box(2,'upper')}
  have hhU : h ≤ {rat(hU)} := {read_box(5,'upper')}
  have hx := (S.free_open {index}).1.le
  have hy := (S.free_open {index}).2.2.1.le
{area_bound(word,'lo',stage,source,'hT')}
  have hT' : {rat(target)} ≤ sarea (0,h) (c,0) (X {index}) := by
    unfold sarea
    linarith only [hT]
  have hL : {rat(lower)} ≤ h*c := {floor}
  have hsum := upper_sum_of_floors (M := {rat(maximum)}) (by norm_num)
    (by linarith only [hhU]) (by linarith only [hcU]) ⟨hx,hy⟩ hL hT'
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hsum ⊢
  linarith only [hsum]"""


def retained_lower(name, stage, source, read_box, area_bound, physical_poly):
    aL,aU = source.box[0]
    bL,bU = source.box[1]
    cL,cU = source.box[2]
    hL,hU = source.box[5]

    def span(word, contact, offset, box_span, key, expr):
        result = min(box_span,source.bounds[word][1])
        if result == box_span:
            proof = f"    linarith only [{contact},{offset}]"
        else:
            bound = area_bound(word,'hi',stage,source,'h'+word)
            proof = '\n'.join('  '+line for line in bound.splitlines())
            proof += f"\n    linarith only [h{word}]"
        return result, f"  have {key} : {expr} ≤ ({rat(result)} : ℝ) := by\n{proof}"

    h,hd = span('AEH','hhU','haL',hU-aL,'hhD','h-a')
    c,cd = span('BCF','hcU','hbL',cU-bL,'hcD','c-b')
    p,q = Fraction(93,1000)/h,Fraction(93,1000)/c
    ratio = max(aU/hL,bU/cL)
    prep = f"""  have haL : {rat(aL)} ≤ a := {read_box(0,'lower')}
  have hbL : {rat(bL)} ≤ b := {read_box(1,'lower')}
  have hcU : c ≤ {rat(cU)} := {read_box(2,'upper')}
  have hhU : h ≤ {rat(hU)} := {read_box(5,'upper')}
{hd}
{cd}
  have hp : {rat(p)} ≤ (X 0).1 := by
    have hh := refine_floor (by norm_num : (0:ℝ) < {rat(h)}) hhD (S.free_open 0).1.le S.lower_clearances.1
    linarith only [hh]
  have hq : {rat(q)} ≤ (X 0).2 := by
    have hh := refine_floor (by norm_num : (0:ℝ) < {rat(c)}) hcD (S.free_open 0).2.2.1.le S.lower_clearances.2.1
    linarith only [hh]"""
    if name.endswith(('_p','_q')):
        i = int(name.endswith('_q'))
        G,B,_ = source.lower_terms
        other = add(mul(var(1-i),G),mul(var(2 if i==0 else 5),B))
        ids = sorted({v for mon in other for v in mon})
        maximum = max(sum(co*prod(z[ids.index(j)] for j in mon) for mon,co in other.items())
                      for z in product(*(source.box[j] for j in ids)))
        assert maximum < 0
        return prep+f"""
  let bad : IntervalCertificate.Polynomial := {physical_poly(other)}
  have hb := IntervalCertificate.Polynomial.le_of_corners (p := bad)
    (by decide +kernel) box.lower box.upper phys {rat(maximum)} (fun i _ => hbox i) (by decide +kernel)
  rcases S.lower_budget_endpoints hp hq with hp | hq
  · norm_num [IntervalCertificate.Polynomial.eval,physical,bad] at hb ⊢
    nlinarith only [{'hp' if i==0 else 'hp,hb'}]
  · norm_num [IntervalCertificate.Polynomial.eval,physical,bad] at hb ⊢
    nlinarith only [{'hq,hb' if i==0 else 'hq'}]"""
    conclusion = '1' if name.endswith('_hc') else '2'
    return prep+f"""
  have haU : a ≤ {rat(aU)} := {read_box(0,'upper')}
  have hbU : b ≤ {rat(bU)} := {read_box(1,'upper')}
  have hhL : {rat(hL)} ≤ h := {read_box(5,'lower')}
  have hcL : {rat(cL)} ≤ c := {read_box(2,'lower')}
  have hn : (0:ℝ) ≤ {rat(ratio)} := by norm_num
  have ha' := mul_le_mul_of_nonneg_left hhL hn
  have hb' := mul_le_mul_of_nonneg_left hcL hn
  have hh := (S.lower_budget hp hq hn (by linarith only [haU,ha']) (by linarith only [hbU,hb'])).{conclusion}
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hh ⊢
  nlinarith only [hh]"""


def lower_placement(name, stage, source, read_box):
    signs = stage['signs']
    if name == 'biir_lower_ear_cost':
        s = Fraction(93,1000)
        occupied = [RegionGeometry.sign(signs,t)<0 for t in ('ACP','HBP')]
        costs = [s*(3 if b else 1) for b in occupied]
        target = (Fraction(12) if all(occupied) else Fraction(149,20))*s
        proofs = []
        for i,(word,factor,inside,cost) in enumerate(zip(((0,1,2),(0,1,5)),('a*(c-b)','b*(h-a)'),occupied,costs)):
            proof = f"""  have ht{i} := S.domain.triangle_checked hs (t := {word}) (sg := true)
    (ps := {'[6]' if inside else '[]'}) (by decide +kernel)
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,pointAt,cloud,Bracket.eval,sgArea,sarea] at ht{i}
  have h{i} : {rat(cost)} ≤ {factor} := by linarith only [ht{i}]"""
            proofs.append(proof)
        return '\n'.join(proofs)+f"""
  have hc := S.lower_ear_cost h0 h1 (by norm_num) (k := {rat(target-sum(costs))})
    (by norm_num) (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hc ⊢
  linarith only [hc]"""

    aL,bL = source.box[0][0],source.box[1][0]
    cU,hU = source.box[2][1],source.box[5][1]
    prep = """  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  have hstrip := S.central_strip ha hb
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
"""
    prep += f"""  have hcU : c ≤ {rat(cU)} := {read_box(2,'upper')}
  have hhU : h ≤ {rat(hU)} := {read_box(5,'upper')}
"""
    if name == 'biir_central_span':
        tail = f"""  have hc := mul_le_mul hhU hcU (hb.trans hbc).le (by norm_num : (0:ℝ) ≤ {rat(hU)})
  have hprod := mul_le_mul_of_nonneg_right hc (mul_nonneg (sub_pos.mpr hah).le (sub_pos.mpr hbc).le)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hprod,hstrip.2.2]"""
    else:
        p = name=='biir_central_p_floor'
        opt = (('b',1,bL,'hhU','hcU','hbc',hU,'1','1') if p else
               ('a',0,aL,'hcU','hhU','hah',cU,'2.2.1','2.1'))
        contact,idx,lo,h1,h2,order,hi,side,field=opt
        tail = f"""  have hL : {rat(lo)} ≤ {contact} := {read_box(idx,'lower')}
  have hf := central_coordinate_floor {h1} {h2} hL (by norm_num) {order}
    (by norm_num : (0:ℝ) < {rat(hi)}) ((S.free_open 0).{side}).le hstrip.{field}
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hf ⊢
  linarith only [hf]"""
    return prep + tail
