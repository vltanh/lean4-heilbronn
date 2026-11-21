#!/usr/bin/env python3
"""Transcribe the fixed IIRR geometry and scalar refinements into Lean."""

import argparse
from fractions import Fraction
import json
import re
import subprocess

from port_n10_two_lower_side import (
    ROOT, args, bracket, fact, flag, get, orientation, put, rational, tuple_indices, write,
)
from port_n10_irrt_tables import area, bound_source, lean_list, sign_proof, triangle_inside

OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/UpperPairSidePair"
NAMESPACE = "Heilbronn.Ten.SixBoundary.UpperPairSidePair"
SOURCE = ROOT / "n10/hand/N6_IIRR_GEOMETRY.md"

READ = """
const fs = require('fs');
require('./n10/hand/check_n6_iirr.js');
const g = fs.readFileSync('n10/hand/N6_IIRR_GEOMETRY.md','utf8');
const a = fs.readFileSync('n10/hand/N6_IIRR_AREA_CHAINS.md','utf8');
const packet = IIRR_READ_TABLES.parse(g,a);
const audit = IIRR_CHECK.check(packet);
if (!audit.complete) throw Error('incomplete fixed tree');
for(const n of Object.values(packet.nodes)) if(n.kind!=='split') n.signs = IIRR_CHECK.geometry(n);
console.log(JSON.stringify(packet));
"""


def packet():
    return json.loads(subprocess.check_output(["node", "-e", READ], cwd=ROOT))


def cap_data():
    section = SOURCE.read_text().split("## Cap catalogue",1)[1].split("## Nonnegative",1)[0]
    rows = re.findall(r"^\| (C\d+) \| ([ABCEFHPQRS]{3}) \| (-?1) \| ([0-9/]+) \| (\w+) \|",section,re.M)
    assert len(rows) == 65
    return {(word,int(sign),Fraction(value)):(ident,method) for ident,word,sign,value,method in rows}


def header(title, imports):
    modules = "\n".join("public import "+module for module in imports)
    return f"""module

{modules}

/-! {title} -/

@[expose] public section

noncomputable section
namespace {NAMESPACE}

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

"""


def finish():
    return f"\nend {NAMESPACE}\n"


def signed(word,sg):
    if sg > 0:
        return area(word)
    return "-("+area(word)+")"


def cap_module(data):
    blocks = []
    for (word,sg,value),(ident,method) in data.items():
        if method == "box":
            have = ("  have hbox := p.initialBox_holds\n  have hb := "+
                    bound_source("initialBox",word,sg,value)+"\n")
            goal = "  norm_num at hb ⊢\n  exact hb"
        elif method == "side_outer":
            have = "  have hb := p.outer_ceiling\n  change "+area("ECR")+" < 341/1000 at hb\n"
            goal = "  unfold sarea at hb ⊢\n  nlinarith only [hb]"
        elif method == "side_fan":
            proj,ori = {"CRS":("1","CRS"),"ERS":("2.1","RES"),"CES":("2.2","ECS")}[word]
            have = "  have hb := p.fan_ceiling."+proj+"\n  change "+area(ori)+" ≤ 31/200 at hb\n"
            goal = "  unfold sarea at hb ⊢\n  nlinarith only [hb]"
        else:
            assert method == "outer_bottom"
            have = "  have hb := p.bottom_ear_ceiling\n"
            goal = "  norm_num [sixConfig,nConfig,sarea] at hb ⊢\n  linarith only [hb]"
        blocks.append(f"""theorem cap{ident} (p : Placement a h b c e f X) :
    {signed(word,sg)} ≤ {rational(value)} := by
{have}{goal}
""")
    return header("The exact cap catalogue for the fixed IIRR domain.",
                  [NAMESPACE+".Costs"])+"\n".join(blocks)+finish()


def cap_call(caps,word,sg,val):
    ident,_ = caps[(word,sg,Fraction(val))]
    return "cap"+ident+" p"


def facts_tuple(proofs):
    return "⟨"+", ".join([*proofs,"List.forall_mem_nil _"])+"⟩"


def triangle_occupants(tri, label_proofs):
    occupants = lean_list(args(label) for label,_ in label_proofs)
    return f"""    have hOcc : ∀ j ∈ ({occupants} : List ℕ),
        InsideTriangle (W j) (W {args(tri[0])}) (W {args(tri[1])}) (W {args(tri[2])}) := by
      simp only [List.forall_mem_cons]
      exact {facts_tuple('Or.inl '+proof for _,proof in label_proofs)}
"""


def capacity(caps,name,before,after,record,known):
    outer, occupants, x, word, sg, value, source = record
    tri = orientation(outer,known)
    outer_sg = get(known,outer)
    assert sg == -outer_sg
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
    raw = area(word)
    ordinate = f"0 < {raw}" if sg > 0 else f"{raw} < 0"
    nonzero = "hne" if sg > 0 else "hne.symm"
    tail = []
    known_proofs = [(label,triangle_inside(tri,label)) for label in occupants]
    if n == 4:
        tail.append(triangle_occupants(tri,known_proofs).rstrip())
        tail.append(f"""    exact p.domain.no_four (a := {args(tri[0])}) (b := {args(tri[1])}) (c := {args(tri[2])})
      (r := {args(x)}) (by decide) (by simp) (by decide) (Or.inl hinside) hOcc""")
    else:
        tail.append(triangle_occupants(tri,known_proofs+[(x,"hinside")]).rstrip())
        cap = cap_call(caps,outer,outer_sg,value)
        tail.append(f"""    have hl := p.domain.triangle_cost (a := {args(tri[0])}) (b := {args(tri[1])})
      (c := {args(tri[2])}) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost {n} : ℚ) : ℝ) ≤ {area(tri)} at hl
    have hu := {cap}
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]""")
    return f"""def {after} : List SFact := {fact(word,sg > 0)} :: {before}

theorem {name}_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) {before}) : AllHold (SFact.Holds W) {after} := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change {ordinate}
    have hne := p.area_ne {args(word)} (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') {nonzero}
    have hinside : InTriangle (W {args(x)}) (W {args(tri[0])}) (W {args(tri[1])}) (W {args(tri[2])}) :=
      ⟨{', '.join(tests)}⟩
{chr(10).join(tail)}
  · exact hs f hf
"""


def step_facts(steps):
    for k,*data in steps:
        if k == "plu":
            _,w,sg = data
        else:
            assert k == "capacity"
            _,_,_,w,sg,_,_ = data
        yield fact(w,sg > 0)


def packed(items,width=4):
    return ",\n    ".join(
        ", ".join(items[i:i+width]) for i in range(0,len(items),width)
    )


def geometry(caps, base, node):
    known = dict(base)
    for word,sign in node["assign"].items():
        put(known,word,sign)
    assumed = [fact(word,sg > 0) for word,sg in node["assign"].items()]
    output = [f"def assumptions : List SFact := {lean_list(assumed)}",
              "def starting : List SFact := assumptions ++ startingSigns"]
    state = "starting"
    indices = []
    pending = []
    c = 0

    def flush():
        nonlocal c,state,pending
        if pending:
            name = f"steps{c}"
            expected = f"signs{c+1}"
            output.append(f"""def {name} : List (Plucker × SFact) :=
  [{packed([f"(⟨{tuple_indices(rel)}⟩, {fact(w,sg>0)})" for rel,w,sg in pending],2)}]

def {expected} : List SFact :=
  [{packed([fact(w,sg > 0) for _,w,sg in reversed(pending)])}] ++ {state}

theorem {name}_checked : applyTrace {state} {name} = some {expected} := by
  decide +kernel
""")
            indices.append(f"  have hs{c+1} := applyTrace_sound hs{c} {name}_checked")
            c += 1
            state = expected
            pending = []

    for kind,*data in node["steps"]:
        if kind == "plu":
            pending.append(data)
            _,word,sg = data
        else:
            assert kind == "capacity"
            flush()
            _,_,_,word,sg,_,_ = data
            expected = f"signs{c+1}"
            name = f"step{c}"
            output.append(capacity(caps,name,state,expected,data,known))
            indices.append(f"  have hs{c+1} := {name}_sound p hs{c}")
            c += 1
            state = expected
        put(known,word,sg)
    flush()
    assert known == node["signs"]
    final_facts = list(reversed(list(step_facts(node["steps"])))) + assumed + [
        fact(word,sg>0) for word,sg in base.items()]
    output.append(f"""def facts : List SFact :=
  [{packed(final_facts)}]

theorem facts_checked : {state} = facts := by decide +kernel

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
{chr(10).join(indices)}
  exact facts_checked ▸ hs{c}
""")
    return "\n\n".join(output),known


def geometric_terminal(caps,node,known):
    kind,*data = node["terminal"]
    result = ["""theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha"""]
    if kind == "area_cap":
        word,occupants,value,source = data
        tri = orientation(word,known)
        sg = get(known,word)
        result += [triangle_occupants(tri,[(w,triangle_inside(tri,w)) for w in occupants]).replace(
            "\n    ","\n  ").removeprefix("  ").rstrip(),
          f"""  have hl := p.domain.triangle_cost (a := {args(tri[0])}) (b := {args(tri[1])})
    (c := {args(tri[2])}) (by decide) (by simp) (by decide) hOcc
  have ht : 0 < sarea (W {args(tri[0])}) (W {args(tri[1])}) (W {args(tri[2])}) :=
    inTri_pos {triangle_inside(tri,occupants[0])}
  rw [abs_of_pos ht] at hl
  change ((triangleCost {len(occupants)} : ℚ) : ℝ) ≤ {area(tri)} at hl
  have hu := {cap_call(caps,word,sg,value)}
  norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
  nlinarith only [hl,hu]"""]
    elif kind == "gp":
        word = data[0]
        a,b,c,d,e = word
        sg = get(known,a+b+c)*get(known,a+d+e)
        result += [f"""  exact same_plucker_sign_false W ⟨{tuple_indices(word)}⟩ {flag(sg > 0)}
    (Product.read_sound hs (by decide +kernel)) (Product.read_sound hs (by decide +kernel))
    (Product.read_sound hs (by decide +kernel))"""]
    elif kind == "cluster":
        outer,x,fan,others = data
        assert len(others) == 2
        tri = orientation(outer,known)
        oriented = orientation(fan,known)
        if oriented[-1] != x:
            n = oriented.index(x)+1
            oriented = oriented[n:]+oriented[:n]
        assert oriented[-1] == x and oriented[:2] in (tri[:2],tri[1:],tri[2]+tri[0])
        tri = oriented[:2]+next(i for i in tri if i not in oriented)
        tests = " ".join(triangle_inside(tri,w) for w in x+others)
        hfan = " ".join(triangle_inside(oriented,w) for w in others)
        result += [f"  exact p.cluster_false {args(tri+x+others)} (by decide)\n    {tests}\n    {hfan}"]
    else:
        raise ValueError(kind)
    return "\n".join(result)+"\n"


def endpoint(word, lower, value):
    l = flag(lower)
    idx = f"areaIndex {bracket(word)}" if word != "ZERO" else "0"
    return f"⟨{idx},{l},{rational(value)}⟩"


def seed_proof(caps, word, lower, value, witness, known):
    if word == "ZERO":
        return f"zero_seed {flag(lower)}"
    sg = get(known,word)
    pol = flag(sg > 0)
    if lower:
        assert witness[0] == "cost"
        labels = lean_list(args(z) for z in witness[1])
        return (f"cost_seed p.domain hs {bracket(word)} {pol} {labels} ({rational(value)})"
                " (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)")
    cap = cap_call(caps,word,sg,value)
    return (f"cap_seed hs {bracket(word)} {pol} ({rational(value)}) (by decide)"
            f" (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact {cap})")


def eq_source(item, target, lower, known):
    kind,*terms = item["rel"]
    witness = item["witness"]
    if kind == "fan":
        outer = terms[0]
        pos = get(known,outer)
        side = pos if (target == outer) == lower else -pos
        return f"(.fan {bracket(outer)} {args(witness[2])})",flag(side > 0)
    if kind == "plu":
        w = witness[1]
        a,b,c,d,e = w
        products = [(a+b+c,a+d+e,1),(a+b+d,a+c+e,-1),(a+b+e,a+c+d,1)]
        normalized = [(x,y, s*get(known,x)*get(known,y)) for x,y,s in products]
        polarity = next(s for x,y,s in normalized
                        if target in ("".join(sorted(x)),"".join(sorted(y))))
        side = polarity if lower else -polarity
        return f"(.plucker ⟨{tuple_indices(w)}⟩)",flag(side > 0)
    if kind == "linear" and witness[0] == "affine_quad":
        return f"(.affine ({tuple_indices(witness[1])}))",flag(witness[2] > 0)
    assert kind == "quad"
    _,quad,pts = witness
    a,b,c,d = quad
    direct = sorted(["".join(sorted(a+b+c)),"".join(sorted(a+c+d))])
    alt = terms[:2] != direct
    return (f"(.quad ({tuple_indices(quad)}) {lean_list(args(p) for p in pts)} {flag(alt)})",
            "true")


def bary_coefficients(item, known):
    _,line,_,_,direction = item["witness"]
    is_lower = direction == "lower"
    props = []
    formulas = []
    data = []
    for label in "CERS":
        word = line+label
        if label in line:
            continue
        if label == "S":
            coefficient = 11 if is_lower else -11
        else:
            sg = get(known,word)
            assert sg
            small = (sg > 0) == is_lower
            coefficient = -(3 if small else 5) if is_lower else (3 if small else 5)
            det = "sarea "+" ".join(f"(W {n})" for n in args(word).split())
            relates = "3" if sg > 0 else "5"
            other = "5" if sg > 0 else "3"
            sign_type = f"0 < {det}" if sg > 0 else f"{det} < 0"
            cmp = "min" if is_lower else "max"
            # The smaller term is 3·d for d > 0 and 5·d for d < 0.
            # For the maximum, select the larger term.
            if is_lower:
                sub = "left" if sg > 0 else "right"
            else:
                sub = "right" if sg > 0 else "left"
            formulas.append(f"{cmp}_eq_{sub} hh{label}")
            props.append(f"""    have hh{label} : {relates}*{det} ≤ {other}*{det} := by
      have hd : {sign_type} := {sign_proof(word,sg)}
      linarith only [hd]""")
        data.append((coefficient,word))
    return data,props,formulas


def bary_clause(idx, item, known):
    _,line,_,_,direction = item["witness"]
    is_lower = direction == "lower"
    data,props,formulas = bary_coefficients(item,known)
    # A zero-only line cannot occur in an actual scalar relation.
    assert data
    has_zeros = [f"sarea_self{suffix}" for ch,suffix in zip(line,["₁₃","₂₃"]) if ch in "CERS"]
    if any(ch in "CER" for ch in line):
        has_zeros += ["mul_zero",("min_self" if is_lower else "max_self")]
    scaled = lean_list(f"({q},[{bracket(t)}])" for q,t in data)
    i,j = args(line).split()
    op = "min" if is_lower else "max"
    ae = lambda z: "sarea "+" ".join(f"(W {n})" for n in args(line+z).split())
    chord = " + ".join(f"{op} (3*{ae(z)}) (5*{ae(z)})" for z in "CER")
    y = f"11*{ae('S')}"
    target = f"{chord if is_lower else y} ≤ {y if is_lower else chord}"
    simp = ", ".join(dict.fromkeys(has_zeros+formulas))
    return (f"""def terms{idx} : SignedPoly := {scaled}

def clause{idx} : Clause := [(terms{idx}.index facts).getD []]

theorem clause{idx}_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause{idx}).Holds (areaVars W) := by
  apply signed_clause hs terms{idx} _ (by decide +kernel)
  have hb := (p.barycentric_line (W {i}) (W {j})).{1 if is_lower else 2}
  change {target} at hb
{chr(10).join(q.replace("    have hh","  have hh",1).replace(chr(10)+"      ",chr(10)+"    ") for q in props)}
  simp only [{simp}] at hb
  norm_num [terms{idx},SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]
""", f"clause{idx}_holds p hs")


def scalar(caps, node, known, extra_clause=None):
    proof = node["proof"]
    initial = dict(proof["initial"])
    updates = proof["updates"]
    needs_bary = any(proof["relations"][u["relation"]]["rel"][0] == "bary" for u in updates)
    fixed = []
    if needs_bary:
        data = [("CER","hi","341/1000",["side_outer"])] + [
            (t,"lo","93/1000",["cost",""]) for t in ("CES","CRS","ERS")]
        for word,side,value,w in data:
            ident = "fixed_"+word
            initial[ident] = dict(triangle=word,side=side,value=value,witness=w)
            fixed.append(ident)
    seed_defs,seed_proofs,prior = [],[],[]
    for ident, entry in initial.items():
        word,side,value,witness = [entry[k] for k in ("triangle","side","value","witness")]
        seed_defs.append(endpoint(word,side=="lo",value))
        seed_proofs.append(seed_proof(caps,word,side=="lo",value,witness,known))
        prior.append(ident)
    defs, bodies, rels, state, groups, segment = [],[],{},[],[],[]
    for u in updates:
        item = proof["relations"][u["relation"]]
        k = item["rel"][0]
        word,low,value = u["triangle"],u["side"] == "lo",u["value"]
        # The replay list keeps newest facts first. Older printed references remain explicit.
        ids = u["sources"] + (fixed if k == "bary" else [])
        refs = lean_list(str(len(prior)-1-prior.index(i)) for i in ids)
        if k == "bary":
            _,line,_,_,_ = item["witness"]
            assert word != "ZERO"
            rule = f".barycentric ⟨{bracket('ECR')}, {args('S')}, {tuple_indices(line)}, {flag(u['rule']=='bary_hi')}⟩"
        else:
            w = item["witness"]
            custom = k == "linear" and w[0] not in ("barycentric", "affine_quad")
            if w[0] == "barycentric" or custom:
                key = (u["relation"],True)
            else:
                _, side = eq_source(item,word,low,known)
                key = (u["relation"],side)
            if key not in rels:
                idx = len(rels)
                rels[key] = idx
                if w[0] == "barycentric":
                    block,evidence = bary_clause(idx,item,known)
                    defs.append(block)
                    bodies.append(evidence)
                elif custom:
                    block, evidence = extra_clause(idx, item)
                    defs.append(block)
                    bodies.append(evidence)
                else:
                    relation,sg = eq_source(item,word,low,known)
                    defs.append(f"""def rel{idx} : Relation := {relation}

def clause{idx} : Clause := [(rel{idx}.index facts {sg}).getD []]
""")
                    if k == "quad":
                        _,quad,pts = w
                        spec = relation.removeprefix("(.quad ").removesuffix(")")
                        bodies.append(f"quad_cost_clause p.domain hs {spec} (by decide +kernel)")
                    else:
                        bodies.append(f"equation_clause hs rel{idx} {sg} (by decide) (by decide +kernel)")
            rule = ".polynomial "+str(rels[key])
        out = endpoint(word,low,value)
        segment.append(f"⟨{rule},{refs},{out}⟩")
        state.append(out)
        prior.append(u["id"])
        if len(segment) == 12:
            groups.append((segment,state))
            segment,state = [],[]
    if segment:
        groups.append((segment,state))
    blocks = [f"""def seeds : List Endpoint :=
  [{packed(list(reversed(seed_defs)),3)}]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨{packed(list(reversed(seed_proofs)),1)}, List.forall_mem_nil _⟩
""", *defs, f"""def clauses : List Clause :=
  {lean_list(f'clause{i}' for i in range(len(bodies)))}
"""]
    if bodies:
        pvar = "p" if any(" p." in body or "_holds p " in body for body in bodies) else "_p"
        blocks.append(f"""theorem clauses_hold ({pvar} : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨{packed(bodies,1)}, List.forall_mem_nil _⟩
""")
    else:
        blocks.append(f"""theorem clauses_hold :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp [clauses]
""")
    old = "seeds"
    forwards = []
    for i,(segment,state) in enumerate(groups):
        pair = (f"areaSteps{i}",f"state{i}")
        blocks.append(f"""def {pair[0]} : List Step :=
  [{packed(segment,2)}]

def {pair[1]} : List Endpoint :=
  [{packed(list(reversed(state)),3)}] ++ {old}

theorem areaSteps{i}_checked : replay facts clauses {old} {pair[0]} = some {pair[1]} := by
  decide +kernel
""")
        p = "hseeds" if i == 0 else f"hb{i-1}"
        forwards.append(f"  have hb{i} := replay_sound hs hx hrel {p} areaSteps{i}_checked")
        old = pair[1]
    lo,hi = proof["end"]["lower"],proof["end"]["upper"]
    index = f"areaIndex {bracket(proof['end']['triangle'])}" if proof["end"]["triangle"] != "ZERO" else "0"
    lookup = {**initial,**{u["id"]:u for u in updates}}
    lval,hval = rational(lookup[lo]["value"]),rational(lookup[hi]["value"])
    final = len(groups)-1
    blocks.append(f"""theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold{' p hs' if bodies else ' (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X)'}
{chr(10).join(forwards)}
  exact false_of_endpoints (l := {len(prior)-1-prior.index(lo)}) (u := {len(prior)-1-prior.index(hi)})
    (index := {index}) (low := {lval}) (high := {hval}) hb{final}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
""")
    return "\n".join(blocks)


def assembly(nodes):
    leaves = [(k,n) for k,n in nodes.items() if n["kind"] != "split"]
    imports = ["import "+NAMESPACE+(".Rows." if n["kind"]=="geometry" else ".Areas.")+k.capitalize()
               for k,n in leaves]
    start = "module\n\npublic import "+NAMESPACE+".Setting\n"+"\n".join(imports)+f"""

/-! The full binary determinant tree of the two-upper side-pair proof. -/

@[expose] public section

noncomputable section
namespace {NAMESPACE}

open Cover SignTrace

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem Placement.excluded {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
    (p : Placement a h b c e f X) : False := by
"""

    def render(ident,indent,known,start_bullet=False):
        node = nodes[ident]
        mark = "· " if start_bullet else ""
        continuation_indent = indent+("  " if start_bullet else "")
        if node["kind"] != "split":
            facts = [f"Bracket.fact_intro {bracket(t)} {flag(sg>0)} h{known[t]}"
                     for t,sg in node["assign"].items()]
            v = continuation_indent
            return (f"{indent}{mark}apply {ident}.excluded p\n"
                    f"{v}simp only [AllHold,{ident}.assumptions,List.forall_mem_cons]\n"+
                    f"{v}exact ⟨"+(",\n"+v+"  ").join([*facts,"List.forall_mem_nil _"])+"⟩")
        t = node["triangle"]
        branches = dict(known,**{t:ident})
        return (f"{indent}{mark}rcases lt_or_gt_of_ne (p.area_ne {args(t)} (by decide) (by decide) (by decide))"
                f" with h{ident} | h{ident}\n"+
                render(ident+"m",continuation_indent,branches,True)+"\n"+
                render(ident+"p",continuation_indent,branches,True))

    return start+render("r","  ",{})+"\n"+finish()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--caps",action="store_true")
    parser.add_argument("--geometry",action="store_true")
    parser.add_argument("--scalar",action="store_true")
    parser.add_argument("--assembly",action="store_true")
    parser.add_argument("leaves",nargs="*")
    opts = parser.parse_args()
    data = packet()
    base = data["base"]
    caps = cap_data()
    if opts.assembly:
        write(OUTPUT/"Assembly.lean",assembly(data["nodes"]))
    if opts.caps:
        write(OUTPUT/"Caps.lean",cap_module(caps))
    if opts.geometry or opts.scalar or opts.leaves:
        (OUTPUT/"Rows").mkdir(exist_ok=True)
        leaves = opts.leaves or [k for k,n in data["nodes"].items() if n["kind"] != "split"]
        for name in leaves:
            node = data["nodes"][name]
            start = header(f"Orientation row `{name}` of the six-contact IIRR proof.",
                           [NAMESPACE+".Caps"])
            proof,known = geometry(caps,base,node)
            body = "\nnamespace "+name+"\n\n"+proof
            if node["kind"] == "geometry":
                body += "\n"+geometric_terminal(caps,node,known)
            body += f"\nend {name}\n"
            if opts.geometry or not opts.scalar:
                write(OUTPUT/"Rows"/(name.capitalize()+".lean"),start+body+finish())
            if opts.scalar and node["kind"] == "area":
                (OUTPUT/"Areas").mkdir(exist_ok=True)
                ar = header(f"Scalar-area row `{name}` of the six-contact IIRR proof.",
                    [NAMESPACE+".ScalarRelations",NAMESPACE+".Rows."+name.capitalize()])
                ar += """open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars Relation SignedPoly)
open ScalarTrace

"""
                ar += "\nnamespace "+name+"\n\n"+scalar(caps,node,known)+f"\nend {name}\n"
                write(OUTPUT/"Areas"/(name.capitalize()+".lean"),ar+finish())


if __name__ == "__main__":
    main()
