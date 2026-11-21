#!/usr/bin/env python3
"""Slice and transcribe the scalar determinant ledgers in the BRTT proof."""

import argparse
from collections import defaultdict
from fractions import Fraction

from port_n10_brtt_coordinates import rat, stage_name, support, SIX_AREAS
from port_n10_brtt_signs import BASE, DEST, bracket, indices, known_sign, LABELS, lean_list, read_catalogue


def flag(value):
    return str(value).lower()


def endpoint(row):
    return f"⟨areaIndex {bracket(row['triangle'])},{flag(row['direction']=='lo')},{rat(row['value'])}⟩"


def bound_name(ref):
    return "bound" + ref.split(":")[1]


def area_rows(packet):
    return {r['id']: r for s in packet['stages'] for r in [*s['areaInitial'], *s['areaUpdates']]}


def needed_bounds(packet, outputs):
    rows = area_rows(packet)
    requested = defaultdict(set)
    needed = defaultdict(set)
    for ref in outputs:
        requested[int(ref.split(':')[0])].add(ref)
    todo = list(outputs)
    while todo:
        ref = todo.pop()
        stage = int(ref.split(':')[0])
        if ref in needed[stage]:
            continue
        needed[stage].add(ref)
        row = rows[ref]
        if row.get('source', [None])[0] == 'earlier-area':
            earlier = row['source'][1]['ref']
            assert int(earlier.split(':')[0]) < stage
            requested[int(earlier.split(':')[0])].add(earlier)
            todo.append(earlier)
        todo.extend(row.get('refs', []))
    return needed, requested


def seed_proof(row, ctxt):
    tri = row['triangle']
    label = bracket(tri)
    sg = flag(known_sign(ctxt['known'],tri)>0)
    amount = rat(row['value'])
    kind, *w = row['source']
    if kind == 'earlier-area':
        ref = w[0]['ref']
        stage = int(ref.split(':')[0])
        return f"  exact Stage{stage}Areas.{bound_name(ref)} S ht (previous{stage} hg)"
    if kind == 'occupants':
        ps = lean_list(str(LABELS.index(ch)) for ch in w[0])
        return f"""  have hp := S.domain.triangle_checked hs (t := {label}) (sg := {sg})
    (ps := {ps}) (by decide +kernel)
  rw [signed_areaVars_index {label} {sg} hs (by decide) (by decide +kernel)] at hp
  change (({amount} : ℚ) : ℝ) ≤ areaVars W (areaIndex {label})
  exact le_trans (by norm_num [triangleCost,σ]) hp"""
    assert kind == 'vertices' and row['direction'] == 'hi'
    if Fraction(row['value']) == 1:
        return f"  exact (S.domain.area_vars (areaIndex {label})).2"
    direction = known_sign(ctxt['known'],tri)
    poly = lean_list(f"({rat(c*direction)},[{','.join(map(str,axes))}])" for axes,c in SIX_AREAS[tri].items())
    return f"""  apply LowerUpperPairSide.box_seed hbox hs {label} {sg} false {poly} {amount}
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring"""


def scalar_rule(r, row, ctxt):
    """Return the fixed orientation of the equality or the explicit nonnegative relation."""
    kind = r['kind']
    t, lower = row['triangle'], row['direction']=='lo'
    sign = lambda t: known_sign(ctxt['known'],t)
    if kind == 'fan':
        sg = (sign(r['outer'])>0) == ((t==r['outer'])==lower)
        return 'equation', f".fan {bracket(r['outer'])} {indices(r['point'])}", flag(sg)
    if kind == 'four':
        co = next(x['co'] for x in r['terms'] if x['triangle']==t)
        return 'equation', f".affine ({indices(r['vertices'])})", flag((co>0)==lower)
    if kind == 'plu':
        a,b,c,d,e = r['witness']
        products = [(a+b+c,a+d+e,1),(a+b+d,a+c+e,-1),(a+b+e,a+c+d,1)]
        co = next(factor*sign(x)*sign(y) for x,y,factor in products if t in (''.join(sorted(x)),''.join(sorted(y))))
        return 'equation', f".plucker ⟨{indices(r['witness'])}⟩", flag((co>0)==lower)
    if kind == 'bary':
        w = r['witness']
        hull = w['container']
        if sign(hull) < 0:
            hull = hull[0]+hull[2]+hull[1]
        s = flag((r['targetSign']>0) != lower)
        return 'bary', f".barycentric ⟨{bracket(hull)},{indices(w['inner']+w['line'])},{s}⟩", None
    if kind == 'quad':
        terms = [(sign(t),[t]) for t in r['parts']]
        terms.append((-Fraction(*map(int,r['floor'])),[]))
        ps = lean_list(str(LABELS.index(ch)) for ch in r['occupants'])
        proof = f"S.domain.quad_checked hs (q := ({indices(r['hull'])})) (ps := {ps}) (by decide +kernel)"
    elif kind == 'support':
        x,y,z = (r[key] for key in ('X','Y','Z'))
        k = Fraction(*map(int,r['constant']))
        terms = [(sign(x)*sign(y),[x,y]),(-k*sign(x),[x]),(k*sign(z),[z])]
        proof = support(r['source'],ctxt)
    else:
        raise ValueError(kind)
    literal = lean_list(f"({rat(co)},{lean_list(bracket(t) for t in args)})" for co,args in terms)
    return kind, literal, proof


def write_area_stage(positive, packet, number, needed, outputs):
    folder = 'Convex' if positive else 'Triangular'
    stem = f"{BASE}.Tables.{folder}"
    module = f"{stem}.Stage{number}Areas"
    orient = flag(positive)
    s = packet['stages'][number]
    ctx_name = f"Context{s['context']}"
    ctxt = packet['contexts'][s['context']]
    coord = stage_name(number)
    assumptions = f"""(S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) {ctx_name}.given)"""
    seeds = [e for e in s['areaInitial'] if e['id'] in needed]
    updates = [e for e in s['areaUpdates'] if e['id'] in needed]
    earlier = sorted({int(e['source'][1]['ref'].split(':')[0]) for e in seeds if e['source'][0]=='earlier-area'})
    imports = [f"public import {stem}.Stage{n}Areas" for n in earlier]
    imports.extend([f"public import {stem}.{coord}",
                    'public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay'])
    proof = [f"""module

{chr(10).join(imports)}

/-! The scalar bounds used from stage {number} of the {folder.lower()} BRTT table. -/

@[expose] public section

noncomputable section
namespace {module}

open Cover SignTrace IntervalCertificate LowerUpperPairSide.AreaReplay LowerUpperPairSide.FastAreaReplay
open LowerUpperPairSide (physical cloud pointAt)
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index Relation SignedPoly)
open OneCorner.Pentagon (triangleCost quadCost σ)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X
local notation "facts" => {ctx_name}.facts
"""]
    for n in earlier:
        ancestor = f"Context{packet['stages'][n]['context']}"
        proof.append(f"""theorem previous{n} (hg : AllHold (SFact.Holds W) {ctx_name}.given) :
    AllHold (SFact.Holds W) {ancestor}.given := by
  have hn : {ancestor}.given.all ({ctx_name}.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
""")
    for i,e in enumerate(seeds):
        proof.append(f"""theorem seed{i} {assumptions}
    (hbox : Box.Holds {coord}.final phys) (hs : AllHold (SFact.Holds W) facts) :
    ({endpoint(e)} : Endpoint).Holds (areaVars W) := by
{seed_proof(e,ctxt)}
""")
    proof.append(f"def seeds : List Endpoint := {lean_list(endpoint(e) for e in seeds[::-1])}\n")
    methods, chunks, segment, bounds = {}, [], [], []
    ledger = [e['id'] for e in seeds]
    for e in updates:
        relation = s['relations'][str(e['why'][1])]
        key = scalar_rule(relation,e,ctxt)
        kind, rule, _ = key
        refs = lean_list(str(len(ledger)-1-ledger.index(r)) for r in e['refs'])
        if kind != 'bary':
            i = methods.setdefault(key,len(methods))
            rule = f".polynomial {i}"
        if kind == 'support':
            p = ','.join('areaIndex '+bracket(relation[k]) for k in ('X','Y','Z'))
            amount = rat(Fraction(*map(int,relation['constant'])))
            segment.append(f".support {i} ⟨{p},{amount}⟩ {refs} {endpoint(e)}")
        else:
            segment.append(f".regular ⟨{rule},{refs},{endpoint(e)}⟩")
        bounds.insert(0,endpoint(e))
        ledger.append(e['id'])
        if len(segment) == 8:
            chunks.append((segment,bounds))
            segment,bounds = [],[]
    if segment:
        chunks.append((segment,bounds))
    for (kind,lit,premise),i in methods.items():
        if kind == 'equation':
            proof.append(f"""def relation{i} : Relation := {lit}
def clause{i} : Clause := [(relation{i}.index facts {premise}).getD []]
theorem clause{i}_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause{i} :=
  UpperPairSidePair.equation_clause hs relation{i} {premise} (by decide) (by decide +kernel)
""")
        else:
            proof.append(f"""def terms{i} : SignedPoly := {lit}
def clause{i} : Clause := [(terms{i}.index facts).getD []]
theorem clause{i}_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause{i} := by
  apply UpperPairSidePair.signed_clause hs terms{i} ?_ (by decide +kernel)
  have hc := {premise}
  norm_num [terms{i},SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]
""")
    proof.append(f"def clauses : List Clause := {lean_list(f'clause{i}' for i in range(len(methods)))}\n")
    old = 'seeds'
    for i,(steps,end) in enumerate(chunks):
        new = f'state{i}'
        proof.append(f"""def steps{i} : List Step := {lean_list(steps)}
def {new} : List Endpoint := {lean_list(end)} ++ {old}
theorem checked{i} : replayFast facts clauses {old} steps{i} = some {new} := by decide +kernel
""")
        old = new
    seed_ok = [f"seed{i} S ht hg hbox hs" for i in reversed(range(len(seeds)))]
    clause_ok = [f"clause{i}_holds S hs" for i in range(len(methods))]
    def all_hold(defn, items):
        if not items:
            return '    exact List.forall_mem_nil _'
        return (f'    simp only [{defn},List.forall_mem_cons]\n    exact ⟨'+
                ',\n      '.join(items+['List.forall_mem_nil _'])+'⟩')
    proof.append(f"""def bounds : List Endpoint := {old}

theorem replay_holds {assumptions} : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := {coord}.final_holds S ht hg
  have hs := {ctx_name}.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
{all_hold('seeds',seed_ok)}
  have hc : ∀ c ∈ clauses, c.Holds (areaVars W) := by
{all_hold('clauses',clause_ok)}
{chr(10).join(f'  have h{i+1} := replayFast_sound hs S.domain.area_vars hc h{i} checked{i}' for i in range(len(chunks)))}
  exact h{len(chunks)}
""")
    data = {r['id']:r for r in seeds+updates}
    for ref in sorted(outputs,key=lambda ref:int(ref.split(':')[1])):
        proof.append(f"""theorem {bound_name(ref)} {assumptions} :
    ({endpoint(data[ref])} : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)
""")
    t = next((t for t in packet['terminals'] if t['stage']==number and t['kind']=='area'),None)
    if t and all(ref in data for ref in t['ids']):
        l,u = [len(ledger)-1-ledger.index(ref) for ref in t['ids']]
        proof.append(f"""theorem excluded {assumptions} : False :=
  false_of_endpoints (replay_holds S ht hg) (l := {l}) (u := {u})
    (index := areaIndex {bracket(t['triangle'])}) (low := {rat(t['lower'])}) (high := {rat(t['upper'])})
    (by decide +kernel) (by decide +kernel) (by norm_num)
""")
    proof.append(f"end {module}\n")
    path = DEST / folder / f"Stage{number}Areas.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    text = '\n'.join(proof)
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind',choices=['convex','triangular'])
    parser.add_argument('refs',nargs='+')
    args = parser.parse_args()
    positive = args.kind=='convex'
    packet = read_catalogue(positive)
    needed, outputs = needed_bounds(packet,args.refs)
    for number in sorted(needed):
        write_area_stage(positive,packet,number,needed[number],outputs[number])
