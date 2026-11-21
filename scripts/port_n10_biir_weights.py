#!/usr/bin/env python3
"""Translate BIIR positive sums to the common integer polynomial checker."""

import argparse
from fractions import Fraction
from math import lcm

from port_n10_biir_areas import DEST, NAMESPACE, SOURCE, Tables, lean_list, rat, support_relation, wrapped
from port_n10_biir_coordinates import area_bound, bound_proof, physical_poly
from audit_c1_iirtt_lifted import add, area, const, mul, var, scale
from audit_n6_biir_core import staged_sources


def write_weight_stage(edges, node, table=None):
    table = table or Tables(SOURCE / edges)
    stages, row = table.node(node)
    stage = stages[-1]
    source = staged_sources(tuple(edges.split("_")), stage)
    tag = f"{node.capitalize()}Stage{len(stages)-1}"
    target = f"{NAMESPACE}.AreaTables.{edges.replace('_','')}.{tag}"
    factors, sums = {}, []

    def atom(polynomial, proof):
        key = (tuple(sorted(polynomial.items())),proof)
        return factors.setdefault(key,len(factors))

    def endpoint(i, upper, unit):
        lo,hi = source.box[i]
        limit = hi if upper else lo
        polynomial = scale(add(var(i),const(-limit)), -1 if upper else 1)
        if unit:
            polynomial = scale(polynomial,1/(hi-lo))
        side = "upper" if upper else "lower"
        return atom(polynomial,f"""  have hb : {'physical a h b c e f X ' + str(i) + ' ≤ ' + rat(limit) if upper else rat(limit) + ' ≤ physical a h b c e f X ' + str(i)} := by
    have h := (hbox {i}).{'2' if upper else '1'}
    norm_num [Box.{side},box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]""")

    def premise(name):
        return atom(source[name],bound_proof(name,stage,source))

    def end(variable, upper):
        if variable.startswith('v'):
            return endpoint(int(variable[1:]),upper,False)
        return premise(("hi_" if upper else "lo_")+variable)

    def nonnegative(variable):
        if variable.startswith('v'):
            i = int(variable[1:])
            lo = source.box[i][0]
            assert lo >= 0
            return atom(var(i),f"""  have hb := (hbox {i}).1
  norm_num [IntervalCertificate.Polynomial.eval,Box.lower,box] at hb ⊢
  linarith only [hb]""")
        lo = source.bounds[variable][0]
        assert lo >= 0
        return atom(area(stage,variable),f"""{area_bound(variable,'lo',stage,source,'hb')}
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]""")

    def relation(index):
        item = stage["area"]["relations"][index]
        kind, *data = item["rel"]
        if kind in ("fan","balance","plu","bary") or item["witness"][0] == "affine_quad":
            return None
        if kind == 'support':
            x,y,z,rate = data
            px,py,pz = (area(stage,t) for t in (x,y,z))
            polynomial = add(mul(px,py),scale(px,-Fraction(rate)),scale(pz,Fraction(rate)))
            _,support = support_relation(item,stage["signs"])
            return atom(polynomial,f"""  have hc := {support}
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
     OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  nlinarith only [hc]""")
        return premise(f"{kind}_{index}")

    if row["mode"] == "unit_cube":
        assert row["roll"] == 0
        for weight, (kind,*data) in row["weights"]:
            if kind == "cube":
                indices, sides = data
                atoms = [endpoint(i,s,True) for i,s in zip(indices,sides)]
            else:
                atoms = [premise(kind)]
                if data:
                    i,s = data
                    atoms.append(endpoint(i,s,True))
            sums.append((weight,atoms))
    else:
        assert row["mode"] in (1,2) and row["roll"] == 0
        for weight, (kind,*data) in row["weights"]:
            if kind == "point_area":
                # Substitution of the actual determinant makes this identity zero.
                continue
            if kind == "rectangle":
                first,second,choice = data
                atoms = [end(first,choice in (1,3)),end(second,choice in (1,2))]
            elif kind == "relation":
                index = relation(data[0])
                if index is None:
                    continue
                atoms = [index]
            else:
                assert kind in ("physical_bound","physical_endpoint")
                atoms = [premise(data[0])]
                if kind == "physical_endpoint":
                    atoms.append(endpoint(data[1],data[2]=='hi',False))
            assert weight > 0
            sums.append((weight,atoms))
        for name, coefficient in row["residual"].items():
            coefficient = Fraction(coefficient)
            parts = name.split('*')
            for first in parts.copy():
                if first.startswith('v'):
                    continue
                assert first in source.bounds
                parts.remove(first)
                upper = coefficient > 0
                if coefficient:
                    sums.append((abs(coefficient),[end(first,upper),*(nonnegative(t) for t in parts)]))
                coefficient *= source.bounds[first][upper]

    scale_sum = lcm(*(Fraction(w).denominator for w,_ in sums))
    facts = [f"({int(w*scale_sum)},{lean_list(map(str,ats))})" for w,ats in sums]
    factor_proofs = [proof for _,proof in factors]
    extra_modules = []
    if any("refine_height" in proof or "refine_floor" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.ContactRefinement")
    if any("S.contact_quad_caps" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.ContactCeilings")
    if any("opposite_triangle_support" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.QuadRelations")
    if any("quad_diagonal_of_signs" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.QuadSpread")
    if any("occupied_right_cost" in proof or "_wing_span" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.OccupiedRight")
    if any("crossing_of_signs" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.AxisDirections")
    if any("S.right_contact_span" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.RightContactSpan")
    if any("lower_budget" in proof or "upper_sum_of_floors" in proof for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.LowerCuts")
    if any(any(word in proof for word in ('S.central_strip','S.lower_ear_cost','S.lower_support_cost','S.lower_coordinate_sum'))
           for proof in factor_proofs):
        extra_modules.append(f"public import {NAMESPACE}.LowerPlacement")
    section = f"""module

public import {target}
public import {NAMESPACE}.BoxCosts
{chr(10).join(extra_modules)}
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for {edges}/{node}. -/

@[expose] public section

noncomputable section
namespace {target}.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X
"""
    proofs = []
    for (polynomial,proof),i in factors.items():
        proofs.append(f"factor{i}_nonneg S hbox hs")
        s = "S" if "S." in proof or "S hbox" in proof else "_S"
        b = "hbox" if "hbox" in proof else "_hbox"
        t = "hs" if " hs" in proof else "_hs"
        section += f"""
def factor{i} : Polynomial := {physical_poly(dict(polynomial))}

theorem factor{i}_nonneg ({s} : Setting a h b c e f X) ({b} : box.Holds phys)
    ({t} : AllHold (SFact.Holds W) facts) : 0 ≤ factor{i}.eval phys := by
  unfold factor{i}
{proof}
"""
    section += f"""
def factors : List Polynomial := {lean_list(f'factor{i}' for i in range(len(factors)))}

def combination : Combination := ⟨{lean_list(f'.physical {i}' for i in range(len(factors)))},
  [{wrapped(facts,4)}]⟩

theorem combination_checked : combination.check factors box = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  apply Combination.false_of_check hbox ?_ combination_checked
  simp only [factors,List.forall_mem_cons]
  exact ⟨{wrapped(proofs,1)},List.forall_mem_nil _⟩

end {target}.Weights
"""
    path = DEST / edges.replace("_", "") / tag / "Weights.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(section)
    return section


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges")
    parser.add_argument("node")
    opts = parser.parse_args()
    write_weight_stage(opts.edges,opts.node)
