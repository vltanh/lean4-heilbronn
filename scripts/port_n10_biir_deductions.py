#!/usr/bin/env python3
"""Translate the signed area deductions preceding a BIIR scalar stage."""

import argparse

from port_n10_biir_signs import EDGES, HULL
from port_n10_biir_areas import SOURCE, DEST, NAMESPACE, LABELS, Tables, RegionGeometry
from port_n10_biir_areas import args, box_polynomial, flag, lean_bracket, rat, seed_proof


def fact(word, sign):
    return f"Bracket.fact {lean_bracket(word)} {flag(sign > 0)}"


def sign_test(before, word, sign):
    return (f"(Bracket.read_sound {before} (b := {lean_bracket(word)})"
            f" (sg := {flag(sign > 0)}) (by decide +kernel))")


def triangle_edges(triangle, point):
    return [a+b+point for a,b in zip(triangle, triangle[1:]+triangle[0])]


def determinant(word):
    return "sarea " + " ".join(f"(W {LABELS.index(label)})" for label in word)


def negative_side(triangle, point, word, outside, region="InTriangle"):
    sides = triangle_edges(triangle, point)
    match = next(edge for edge in sides if RegionGeometry.key(edge) == RegionGeometry.key(word))
    real_det = determinant(match)
    known = ["hp" if edge == match else sign_test("hs", edge, 1) for edge in sides]
    return f"""  have hOut : ¬ {region} (W {args(point)}) {' '.join(f'(W {args(c)})' for c in triangle)} :=
    {outside}
  have hne := S.domain.nonzero (a := {args(match[0])}) (b := {args(match[1])}) (c := {args(match[2])})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro {lean_bracket(match)} false
  change {real_det} < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨{', '.join(known)}⟩
"""


def capacity(triangle, occupants, point, word, value, witness, signs):
    orient = RegionGeometry.sign(signs, triangle)
    outer = triangle if orient > 0 else triangle[0]+triangle[2]+triangle[1]
    whole = " ".join(f"(W {args(c)})" for c in outer)

    def inside(p):
        return "⟨" + ", ".join(sign_test("hs", e, 1) for e in triangle_edges(outer, p)) + "⟩"

    given = [(p, inside(p)) for p in occupants]
    if len(given) < 3:
        given.append((point, "hi"))
    labels = ", ".join(args(p) for p, _ in given)
    proofs = ", ".join([*("Or.inl " + h for _,h in given), "List.forall_mem_nil _"])
    body = f"""by
      intro hi
      have hp : ∀ j ∈ ([{labels}] : List ℕ), InsideTriangle (W j) {whole} := by
        simp only [List.forall_mem_cons]
        exact ⟨{proofs}⟩
"""
    i,j,k = args(outer).split()
    if len(occupants) == 3:
        body += (f"      exact S.domain.no_four (a := {i}) (b := {j}) (c := {k}) (r := {args(point)})\n"
                 "        (by decide) (by simp) (by decide) (Or.inl hi) hp")
    else:
        seed = dict(triangle=triangle, side="hi", value=value, witness=witness)
        bound = seed_proof(seed, signs).replace("\n", "\n    ")
        body += f"""      have hc := S.domain.triangle_cost (a := {i}) (b := {j}) (c := {k})
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := {bound}
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index {lean_bracket(triangle)} {flag(orient > 0)} hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]"""
    return negative_side(outer, point, word, body)


def central_line(axis, point, vertex, sign):
    word = axis+vertex
    position = 'PQR'.index(point)
    orientation = sign if point==vertex else -sign
    expected = "0 < "+determinant(word) if sign>0 else determinant(word)+" < 0"
    container = "ABCH" if point=='P' else "HCEF"
    steps = [f"  apply Bracket.fact_intro {lean_bracket(word)} {flag(sign>0)}", f"  change {expected}"]
    if point!=vertex:
        steps.append("  by_contra! hn")
    i,j = args(axis).split()
    steps += [f"  have hh : ∀ k ∈ containerLabels {position}, 0 ≤ sgArea {flag(orientation>0)} (sarea (W {i}) (W {j}) (W k)) := by",
              "    intro k hk", "    simp [containerLabels] at hk", "    rcases hk with rfl | rfl | rfl | rfl"]
    for p in container:
        test = axis+p
        if p in axis:
            steps.append("    · simp [sgArea,sarea_self₁₃,sarea_self₂₃]")
        elif p==vertex and p!=point:
            steps.append("    · simpa [sgArea] using hn")
        else:
            steps.extend([f"    · have hp := {sign_test('hs',test,orientation)}",
                         "      simp only [OrientHolds,Bracket.eval,sgArea,ite_true,ite_false,Bool.false_eq_true] at hp ⊢",
                         "      linarith only [hp]"])
    steps.append(f"  have h := S.container_side {position} {i} {j} {flag(orientation>0)} (by decide) (by decide) (by decide) hh")
    if point==vertex:
        steps.append("  simpa [sgArea] using h")
    elif point in axis:
        steps.append("  norm_num [sgArea,sarea_self₁₃,sarea_self₂₃] at h")
    else:
        steps.append(f"  have hp := {sign_test('hs',axis+point,sign)}")
        steps.append("  norm_num [sgArea,OrientHolds,Bracket.eval] at hp h")
        steps.append("  linarith only [hp,h]")
    return '\n'.join(steps)+'\n'


def quad_cap_false(hull, occupants, value, witness, signs, conditional=None):
    from audit_c1_iirtt_lifted import SIX_AREAS, add, scale
    from port_n10_biir_coordinates import physical_poly

    if RegionGeometry.sign(signs,hull[:3])<0:
        hull = hull[::-1]
    a,b,c,d = hull
    slot = ' '.join(f'({name} := {i})' for name,i in zip('abcd',args(hull).split()))
    box = ""
    if witness[0]=='quad_box':
        def area(word):
            return scale(SIX_AREAS[RegionGeometry.key(word)],RegionGeometry.sign(signs,RegionGeometry.key(word)))
        polynomial = physical_poly(add(area(a+b+c),area(a+c+d)))
        box = f"""  let p : IntervalCertificate.Polynomial := {polynomial}
  have hu := IntervalCertificate.Polynomial.le_of_corners (p := p) (by decide +kernel)
    box.lower box.upper (physical a h b c e f X) {rat(value)} (fun i _ => hbox i) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,p] at hu"""
    elif witness[0] in ('biir_core_quad_cap','biir_abef'):
        side = {"ABEF":"1", "CFHS":"2.1", "EFHS":"2.2"}["".join(sorted(hull))]
        box = f"  have hu := (S.contact_quad_caps hbox).{side}\n  norm_num [Box.lower,Box.upper,box,max_def,pointAt,cloud,sarea] at hu"
    elif witness[0]=='container_quad' and set(hull)==set('CEFH'):
        box = "  have hu := S.central_quad_ceilings.1\n  norm_num [pointAt,cloud,sarea] at hu"
    else:
        raise ValueError(witness[0])
    proofs = []
    for p in occupants:
        proofs.append("⟨"+', '.join(sign_test('hs',v,1) for v in triangle_edges(hull,p))+"⟩")
    if conditional:
        occupants += conditional
        proofs.append('hi')
    ps = '['+', '.join(args(p) for p in occupants)+']'
    expr = f"""  have hc := OneCorner.Pentagon.quadConvex_sound hs {slot} (by decide +kernel)
  have hq := S.domain.quad_cost (ps := {ps}) (by decide) (by decide) (by decide) hc (by
    simp only [List.forall_mem_cons]
    exact ⟨{', '.join(proofs)},List.forall_mem_nil _⟩)
  norm_num [OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,Nine.QuadrilateralHull.quadArea,
    pointAt,cloud,sarea] at hq
{box}
  linarith only [hu,hq]"""
    return expr


def mesh_deduction(index, step):
    _,word,orientation = step
    a,b,c,y,z,x = word
    selected = (b,a,c,x,y,z) if orientation>0 else (c,a,b,z,y,x)
    p,q,r,u,v,w = selected
    vertices = ','.join(f'(W {args(t)})' for t in selected)
    ids = ','.join(map(str,(LABELS.index(t) for t in selected)))
    mesh = 'OneCorner.Pentagon.meshFacts ('+args(word).replace(' ',',')+') '+flag(orientation>0)

    def triangle(word,point):
        return '⟨'+', '.join(sign_test('hs',t,1) for t in triangle_edges(word,point))+'⟩'

    cases = [triangle(p+q+r,t) for t in (u,v,w)] + [triangle(q+r+v,u),triangle(p+q+v,w)]
    square = ' '.join(f'(S.domain.square_physical ⟨{args(t)},by decide⟩)' for t in (p,q,r))
    return f"""
def holds{index} : List SFact := {mesh} ++ holds{index-1}

theorem infer{index} (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds{index-1}) :
    AllHold (SFact.Holds W) ({mesh}) := by
  have hg := S.domain.selection [{ids}] (by decide) (by decide) (by decide)
  have he : OneCorner.Pentagon.atLabels W [{ids}] = ![{vertices}] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hg
  have hm := OneCorner.Pentagon.mesh_in_square {square}
    {chr(10).join('    '+p for p in cases).lstrip()} hg
  exact OneCorner.Pentagon.meshFacts_geometry W ({args(word).replace(' ',',')}) {flag(orientation>0)}
    {sign_test('hs',a+b+c,-orientation)} {'hm' if orientation>0 else '(Nine.CornerFamilies.meshLabelled_reverse hm)'}
"""


def deduction(index, step, edges, signs):
    tag, *w = step
    if tag in ("biir_core_place", "biir_joint_chords"):
        word, sign = w
        method = "region_deduction" if tag=="biir_core_place" else "joint_deduction"
        proof = f"""  exact S.{method} hc hs ({fact(word, sign)}) (by decide +kernel)
"""
    elif tag == "plu":
        determinant_order, word, sign = w
        plucker = "⟨" + args(determinant_order).replace(" ", ",") + "⟩"
        proof = f"""  exact Plucker.infer_sound hs (p := {plucker}) (by decide +kernel)
"""
    elif tag == "biir_core_arc_cap":
        triangle, edge, point, word, sign = w
        assert point == ("R" if edge == edges[0] else "Q")
        i, j, k = map(HULL.index, triangle)
        first = flag(edge == edges[0])
        outside = (f"S.farther_not_inside hc {first} (i := {i}) (j := {j}) (k := {k})"
                   " (by decide) (by decide) (by decide) (by decide) (by decide)\n"
                   "      (S.small_triangle_ceiling (by decide))")
        proof = negative_side(triangle, point, word, outside)
    elif tag == "extreme":
        triangle, point, word, sign = w
        if RegionGeometry.sign(signs, triangle) < 0:
            triangle = triangle[0]+triangle[2]+triangle[1]
        outside = (f"S.vertex_not_in_triangle {HULL.index(point)} {args(triangle)}"
                   " (by decide) (by decide) (by decide)")
        proof = negative_side(triangle, point, word, outside)
    elif tag == "capacity":
        triangle, occupants, point, word, sign, value, witness = w
        proof = capacity(triangle, occupants, point, word, value, witness, signs)
    elif tag == "central_line":
        container, axis, point, vertex, sign = w
        assert container == ('HABC' if point == 'P' else 'HCEF')
        word = axis+vertex
        proof = central_line(axis,point,vertex,sign)
    elif tag == "quad_capacity":
        hull, occupants, point, word, sign, value, witness = w
        body = quad_cap_false(hull,occupants,value,witness,signs,conditional=point)
        outside = "by\n      intro hi\n" + '\n'.join('    '+line for line in body.splitlines())
        proof = negative_side(hull,point,word,outside,"Nine.QuadrilateralHull.InQuad")
    elif tag == "box_sign":
        word, sign, value, _ = w
        polynomial = box_polynomial(word, -sign)
        proof = f"""  apply box_sign S hbox {lean_bracket(word)} {flag(sign > 0)} {polynomial} {rat(value)}
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring
"""
    else:
        raise ValueError(tag)
    names = {"biir_core_place":"S hc", "biir_joint_chords":"S hc", "plu":"", "biir_core_arc_cap":"S hc", "central_line":"S",
             "extreme":"S", "box_sign":"S hbox", "quad_capacity":"S hbox"}.get(tag)
    if tag == "capacity":
        names = "S hbox" if len(occupants) < 3 else "S"
    parameters = " ".join({
        "S":"(S : Setting a h b c e f X)",
        "hc":"(hc : Crosses V (X 1) (X 2) U V')",
        "hbox":"(hbox : box.Holds (physical a h b c e f X))",
    }[name] for name in names.split())
    return f"""
def holds{index} : List SFact := ({fact(word, sign)}) :: holds{index-1}

theorem infer{index} {parameters} (hs : AllHold (SFact.Holds W) holds{index-1}) :
    SFact.Holds W ({fact(word, sign)}) := by
{proof}""", names


def write_deductions(edge_name, node, number, table=None):
    edges = tuple(edge_name.split("_"))
    table = table or Tables(SOURCE / edge_name)
    stage = table.node(node)[0][number]
    blocks, chain = [], []
    tag = f"{node.capitalize()}Stage{number}"
    u, v = map(EDGES.index, edges)
    for i, row in enumerate(stage["steps"], start=1):
        if row[0] == 'mesh':
            blocks.append(mesh_deduction(i,row))
            chain.append(f"  have ht{i} := (infer{i} S ht{i-1}).append ht{i-1}")
            continue
        block, args_for_lemma = deduction(i, row, edges, stage["signs"])
        blocks.append(block)
        args_for_lemma = " ".join([args_for_lemma, f"ht{i-1}"]).strip()
        chain.append(f"  have ht{i} := add_fact (infer{i} {args_for_lemma}) ht{i-1}")
    branch_facts = ", ".join(fact(word, sign) for word, sign in stage["assign"].items())
    base = f"baseSigns ++ signs{''.join(edges)} ++ [{branch_facts}]"
    uses_box = any("hbox" in call.split() for call in chain)
    box_parameter = "(hbox : box.Holds (physical a h b c e f X)) " if uses_box else ""
    target = f"{NAMESPACE}.AreaTables.{edge_name.replace('_','')}.{tag}"
    kinds = {row[0] for row in stage['steps']}
    extra_import = ''.join(f"\npublic import {NAMESPACE}.{name}" for kind,name in
                           [("biir_joint_chords","JointRegions"),("central_line","ContainerLines")] if kind in kinds)
    if any("S.contact_caps" in proof or "S.contact_quad_caps" in proof for proof in blocks):
        extra_import += f"\npublic import {NAMESPACE}.ContactCeilings"
    if 'mesh' in kinds:
        extra_import += "\npublic import Heilbronn.Ten.OneCorner.Pentagon.MeshReplay"
    text = f"""module

public import {target}
public import {NAMESPACE}.RegionFacts
public import {NAMESPACE}.ArcCapacity
public import {NAMESPACE}.Extrema
public import {NAMESPACE}.InitialSigns{extra_import}

/-! The sign deductions for {edge_name}/{node}-{number} in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace {target}.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => ({u} : Fin 7)
local notation "V'" => ({v} : Fin 7)

def holds0 : List SFact := {base}

theorem add_fact {{P : ℕ → Point}} {{tb : List SFact}} {{fact : SFact}}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h

{''.join(blocks)}
theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    {box_parameter}(ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
{chr(10).join(chain)}
  have hall : facts.all (holds{len(chain)}.contains) = true := by decide +kernel
  intro f hf
  exact ht{len(chain)} f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end {target}.Signs
"""
    path = DEST / edge_name.replace("_", "") / tag / "Signs.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges")
    parser.add_argument("node")
    parser.add_argument("stage", type=int)
    ns = parser.parse_args()
    write_deductions(ns.edges, ns.node, ns.stage)
