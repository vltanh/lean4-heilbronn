#!/usr/bin/env python3
"""Transcribe the complete BRTT sign trees and their numeric dependencies."""

import argparse

from port_n10_brtt_areas import needed_bounds, write_area_stage, bound_name
from port_n10_brtt_coordinates import stage_name, used_factors, write_stage, rat
from port_n10_brtt_signs import BASE, DEST, bracket, fact, known_sign, LABELS, indices, lean_list, read_catalogue
from port_n10_brtt_weights import write_weighted


def given(tokens):
    return lean_list(fact(token[:3],token[3]=='+') for token in tokens)


def subset(need, known, proof):
    return f"""(by
      have hh : ({need}).all (({known}).contains) = true := by decide +kernel
      exact fun f hf => {proof} f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))"""


def force_proof(positive, packet, key, force, token_context):
    ref = force['upperRef']
    previous = int(ref.split(':')[0])
    source_context = f"Context{packet['stages'][previous]['context']}"
    token = force['token']
    word, inside = token[:3], token[3]=='-'
    desired = not inside
    sg = str(desired).lower()
    opp = str(inside).lower()
    ps = lean_list(str(LABELS.index(ch)) for ch in [*force['occupants'],force['point']])
    old = given(token_context)
    outer = force['outer']
    # Outer triangles in a capacity test may be written in either orientation.
    ctxt = packet['contexts'][packet['stages'][previous]['context']]
    sg_outer = str(known_sign(ctxt['known'], outer)>0).lower()
    col = 'sarea (' + ') ('.join(f'W {i}' for i in indices(word).split(',')) + ')'
    opposite = ("lt_of_le_of_ne (le_of_not_gt hneg) hn.symm" if inside else
                "lt_of_le_of_ne (le_of_not_gt hneg) hn")
    return f"""theorem force{key} (S : Setting a h b c e f X)
    (ht : OrientHolds {str(positive).lower()} (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) {old}) : SFact.Holds W ({fact(word,desired)}) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds {sg} (Bracket.eval W {bracket(word)})
  · exact hgood
  have hneg := hgood
  change ¬ ({'0 < ' + col if desired else col + ' < 0'}) at hneg
  have hn : {col} ≠ 0 := S.domain.nonzero
    (a := {LABELS.index(word[0])}) (b := {LABELS.index(word[1])}) (c := {LABELS.index(word[2])})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds {opp} (Bracket.eval W {bracket(word)}) := {opposite}
  have hg' : AllHold (SFact.Holds W) {source_context}.given :=
    {subset(source_context+'.given', old, 'hg')}
  have hs := {source_context}.facts_hold S ht hg'
  let facts := ({fact(word,inside)})::{source_context}.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro {bracket(word)} {opp} hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := {bracket(outer)}) (sg := {sg_outer})
    (ps := {ps}) (by decide +kernel)
  have hu := Stage{previous}Areas.{bound_name(ref)} S ht hg'
  rw [signed_areaVars_index {bracket(outer)} {sg_outer} hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]
"""


def write_tree(positive, packet):
    flavor = 'Convex' if positive else 'Triangular'
    stem = f'{BASE}.Tables.{flavor}'
    orient = str(positive).lower()
    terminal = {t['stage']:t for t in packet['terminals']}
    imports = set()
    methods = []
    container = {n['id']:n for n in packet['signTree']}
    nodes = sorted(container.values(), key=lambda n: n['depth'],reverse=True)
    child_name = lambda n: f"node{n['stages'][0]}"
    forms = {'area':'Areas','coordinate':'Weighted'}
    for n in nodes:
        number = n['stages'][0]
        name = child_name(n)
        assumptions = n['given'].copy()
        old = given(assumptions)
        flags = []
        prior = 'hg'
        for r,force in enumerate(n['forces']):
            previous = int(force['upperRef'].split(':')[0])
            imports.add(f'{stem}.Stage{previous}Areas')
            key = f'{number}_{r}'
            methods.append(force_proof(positive,packet,key,force,assumptions))
            proof = f'forced{r}'
            flags.append(f"  have {proof} := force{key} S ht {prior}\n")
            assumptions.insert(0,force['token'])
            flags.append(f"""  have hforce{r} : AllHold (SFact.Holds W) {given(assumptions)} :=
    List.forall_mem_cons.mpr ⟨{proof},{prior}⟩
""")
            prior = f'hforce{r}'
        if 'terminal' in n:
            t = terminal[n['terminal']]
            stage = t['stage']
            name_of_terminal = f"Stage{stage}{forms[t['kind']]}" if t['kind'] in forms else stage_name(stage)
            imports.add(f'{stem}.{name_of_terminal}')
            required = f"Context{packet['stages'][stage]['context']}.given"
            body = f"  exact {name_of_terminal}.excluded S ht {subset(required,given(assumptions),prior)}"
        else:
            word = n['split']
            a,b,c = (LABELS.index(ch) for ch in word)
            children = {container[x]['id'][-1]:container[x] for x in n['children']}
            body = f"""  have hn := S.domain.nonzero (a := {a}) (b := {b}) (c := {c})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
"""
            for sign,positive_side in (('-',False),('+',True)):
                with_decision = given([word+sign,*assumptions])
                child = children[sign]
                test = str(positive_side).lower()
                body += f"""  · have hs : AllHold (SFact.Holds W) {with_decision} :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro {bracket(word)} {test} hc,{prior}⟩
    exact {child_name(child)} S ht {subset(given(child['given']),with_decision,'hs')}
"""
        methods.append(f"""theorem {name} (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) {old}) : False := by
{''.join(flags)}{body}
""")
    header = '\n'.join(f'public import {name}' for name in sorted(imports))
    data = f"""module

{header}

/-! Exhaustive BRTT determinant splits for the {flavor.lower()} top hull. -/

@[expose] public section

noncomputable section
namespace {stem}.Branches

open Cover SignTrace
open LowerUpperPairSide (pointAt)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)
open OneCorner.Pentagon (triangleCost σ)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => pointAt a h b c e f X

{chr(10).join(methods)}
theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3))) : False :=
  {child_name(container['root'])} S ht (List.forall_mem_nil _)

end {stem}.Branches
"""
    (DEST/flavor/'Branches.lean').write_text(data)


def build_catalogue(positive, selected):
    packet = read_catalogue(positive)
    terminal = [t for t in packet['terminals'] if not selected or t['stage'] in selected]
    stage_list = set(t['stage'] for t in terminal)
    refs = set(r for t in terminal if t['kind']=='area' for r in t['ids'])
    refs.update(x['witness']['ref'] for t in terminal if t['kind']=='coordinate'
                for x in t['certificate']['sources'] if x['kind']=='bound')
    if not selected:
        refs.update(f['upperRef'] for node in packet['signTree'] for f in node['forces'])
    while True:
        needed, outputs = needed_bounds(packet,refs)
        stage_list.update(needed)
        count = len(stage_list),len(refs)
        for n in list(stage_list):
            stage = packet['stages'][n]
            tb = stage['box']
            if tb['parent'] is not None:
                stage_list.add(tb['parent'])
            t = next((t for t in terminal if t['stage']==n),None)
            refs.update(r['why'][1]['ref'] for r in used_factors(tb,t).values() if r['why'][0]=='earlier-area')
        if (len(stage_list),len(refs))==count:
            break
    for n in sorted(stage_list):
        write_stage(positive,packet,n)
    for n in sorted(needed):
        write_area_stage(positive,packet,n,needed[n],outputs[n])
    for t in terminal:
        if t['kind']=='coordinate':
            write_weighted(positive,packet,t)
    if not selected:
        write_tree(positive,packet)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind',choices=['convex','triangular'])
    parser.add_argument('stages',nargs='*',type=int)
    args = parser.parse_args()
    build_catalogue(args.kind=='convex',set(args.stages))
