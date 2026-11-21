#!/usr/bin/env python3
"""Transcribe the weighted coordinate contradictions at BRTT leaves."""

from port_n10_brtt_coordinates import rat, stage_name, used_factors
from port_n10_brtt_signs import BASE, DEST, bracket, known_sign, lean_list


def write_weighted(positive, packet, terminal):
    number = terminal['stage']
    stage = packet['stages'][number]
    context = f"Context{stage['context']}"
    ctxt = packet['contexts'][stage['context']]
    kind = 'Convex' if positive else 'Triangular'
    stem = f"{BASE}.Tables.{kind}"
    module = f"{stem}.Stage{number}Weighted"
    coord = stage_name(number)
    cert = terminal['certificate']
    physical = {int(k): i for i,k in enumerate(used_factors(stage['box'], terminal))}
    refs = {str(r['witness']['ref']) for r in cert['sources'] if r['kind']=='bound'}
    area_stages = sorted({int(ref.split(':')[0]) for ref in refs})
    imports = '\n'.join(f'public import {stem}.Stage{n}Areas' for n in area_stages)
    orient = str(positive).lower()
    params = f"""(S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) {context}.given)"""
    output = [f"""module

public import {stem}.{coord}
{imports}
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage {number} of the {kind.lower()} catalogue. -/

@[expose] public section

noncomputable section
namespace {module}

open Cover SignTrace IntervalCertificate
open LowerUpperPairSide (physical cloud pointAt)
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X
"""]
    for ancestor in area_stages:
        prior = f"Context{packet['stages'][ancestor]['context']}"
        output.append(f"""theorem earlier{ancestor} (hg : AllHold (SFact.Holds W) {context}.given) :
    AllHold (SFact.Holds W) {prior}.given := by
  have he : {prior}.given.all ({context}.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))
""")
    factor_ids = {}
    proofs = []
    for i,row in enumerate(cert['sources']):
        factor_ids[row['index']] = i
        tag,w = row['kind'],row['witness']
        if tag == 'physical':
            j = physical[w['factor']]
            pol = f"{coord}.factor{j}"
            proof = f"  exact {coord}.factor{j}_nonneg S ht hi hs"
        else:
            pol = lean_list(f"({rat(c)},[{','.join(map(str,is_))}])" for is_,c in row['terms'])
            if tag == 'bound':
                n,j = map(int,w['ref'].split(':'))
                tri = bracket(w['triangle'])
                sg = str(known_sign(ctxt['known'],w['triangle'])>0).lower()
                proof = f"""  have he := Stage{n}Areas.bound{j} S ht (earlier{n} hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index {tri} {sg} hs (by decide) (by decide +kernel)] at he
  norm_num [factor{i},IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]"""
            elif tag == 'coordinate':
                d = packet['hypotheses']['variables'].index(w['variable'])
                lower = w['direction']=='lo'
                val = f"({rat(w['value'])} : ℚ)"
                # Endpoint projections carry rational casts before arithmetic normalization.
                goal = f"({val} : ℝ) ≤ phys {d}" if lower else f"phys {d} ≤ ({val} : ℝ)"
                proof = f"""  have he : {goal} := (hf {d}).{1 if lower else 2}
  norm_num [factor{i},IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]"""
            else:
                raise ValueError(tag)
        output.append(f"""def factor{i} : Polynomial := {pol}
theorem factor{i}_nonneg {params}
    (hi : Box.Holds {coord}.initial phys) (hf : Box.Holds {coord}.final phys)
    (hs : AllHold (SFact.Holds W) {context}.facts) : 0 ≤ factor{i}.eval phys := by
{proof}
""")
        proofs.append(f'factor{i}_nonneg S ht hg hi hf hs')
    products = lean_list(f"({row['weight']},[{','.join(str(factor_ids[k]) for k in row['factors'])}])"
                         for row in cert['products'])
    fs = lean_list(f'factor{i}' for i in range(len(factor_ids)))
    atoms = lean_list(f'.physical {i}' for i in range(len(factor_ids)))
    premises = ',\n    '.join(proofs)
    output.append(f"""def factors : List Polynomial := {fs}

def combination : Combination := ⟨{atoms}, {products}⟩

theorem combination_checked : combination.check factors {coord}.final = true := by decide +kernel

theorem excluded {params} : False := by
  have hi := {coord}.initial_holds S ht hg
  have hf := {coord}.final_holds S ht hg
  have hs := {context}.facts_hold S ht hg
  apply Combination.false_of_check hf ?_ combination_checked
  simp only [factors,List.forall_mem_cons]
  exact ⟨{premises},List.forall_mem_nil _⟩

end {module}
""")
    target = DEST / kind / f'Stage{number}Weighted.lean'
    proof = '\n'.join(output)
    if not target.exists() or target.read_text()!=proof:
        target.write_text(proof)
