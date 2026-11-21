module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Frame
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Placement

/-! Placements and displacement bounds for the CD/GH line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine

open SameUpperCap (capHull)
open EightBoundary (lineWord lineWord_true lineWord_false cap_contains_of_crossing_edges chord_change)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Cover SignTrace

local notation "s" => (93/1000 : ℝ)

structure Placement (h c d : ℝ) (G O P : Point) : Prop where
  O_inside : InQuad O (c,0) (1,d) G (0,h)
  P_inside : InQuad P (c,0) (1,d) G (0,h)
  cgO : 0 < sarea (c,0) G O
  cgP : sarea (c,0) G P < 0
  dhO : sarea (1,d) (0,h) O < 0
  dhP : 0 < sarea (1,d) (0,h) P
  xGap : 2*s ≤ P.1-O.1
  yGap : 2*s ≤ O.2-P.2

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint (TopThreeFive.coordinates a h b c d e f G O P))

theorem line_positive (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) {i : Fin 8}
    (hi : 3 ≤ i.val ∧ i.val ≤ 6) : 0 < sarea O P (V i) := by
  apply lineWord_true.mp
  rw [hw]
  exact (by decide : ∀ i : Fin 8, 3 ≤ i.val ∧ i.val ≤ 6 → arcWord 3 3 i = true) i hi

theorem line_negative (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) {i : Fin 8}
    (hi : i.val < 3 ∨ 6 < i.val) : sarea O P (V i) < 0 := by
  apply (lineWord_false (S.nonzero_line i)).mp
  rw [hw]
  exact (by decide : ∀ i : Fin 8, i.val < 3 ∨ 6 < i.val → arcWord 3 3 i = false) i hi

theorem convex_quad (S : Setting a h b c d e f G O P) : ConvexQuad (V 2) (V 3) (V 6) (V 7) := by
  refine ⟨S.hull_convex 2 3 6 (by decide) (by decide),S.hull_convex 3 6 7 (by decide) (by decide),?_,?_⟩
  · simpa only [sarea_cycle (V 2) (V 6) (V 7)] using S.hull_convex 2 6 7 (by decide) (by decide)
  · rw [sarea_cycle (V 3) (V 7) (V 2),sarea_cycle (V 2) (V 3) (V 7)]
    exact S.hull_convex 2 3 7 (by decide) (by decide)

theorem quad_area : 2*quadArea (V 2) (V 3) (V 6) (V 7) = G.2-(c-G.1)*(h-d) := by
  change 2*quadArea (c,0) (1,d) G (0,h) = _
  unfold quadArea sarea
  ring

theorem placement (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) : Placement h c d G O P := by
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  have pos (i : Fin 8) (hi : 3 ≤ i.val ∧ i.val ≤ 6) := line_positive hw hi
  have neg (i : Fin 8) (hi : i.val < 3 ∨ 6 < i.val) := line_negative S hw hi
  have rev_pos (i : Fin 8) (hi : i.val < 3 ∨ 6 < i.val) : 0 < sarea P O (V i) := by
    rw [sarea_swap₁₂ O P]
    exact neg_pos.mpr (neg i hi)
  have rev_neg (i : Fin 8) (hi : 3 ≤ i.val ∧ i.val ≤ 6) : sarea P O (V i) < 0 := by
    rw [sarea_swap₁₂ O P]
    exact neg_neg_of_pos (pos i hi)
  obtain ⟨hPm,hOm⟩ := cap_contains_of_crossing_edges (S := {V 2,V 3,V 6,V 7})
    (A := V 2) (B := V 3) (C := V 6) (D := V 7)
    (by simp) (by simp) (by simp) (by simp) (hP 2) (hO 6)
    (rev_pos 2 (by decide)) (rev_neg 3 (by decide)) (rev_neg 6 (by decide)) (rev_pos 7 (by decide))
  have hq := convex_quad S
  have ho := closed_quad_of_mem hq hOm
  have hp := closed_quad_of_mem hq hPm
  have nz {i j : Fin 8} (hij : i ≠ j) := TopThreeFive.point_edge_ne_zero S hij
  have lift {x : ℝ} (h : 0 ≤ x) (h' : x ≠ 0) : 0 < x := lt_of_le_of_ne h h'.symm
  have o : InQuad O (V 2) (V 3) (V 6) (V 7) :=
    ⟨lift ho.1 (nz (by decide : (2 : Fin 8) ≠ 3)).1,lift ho.2.1 (nz (by decide : (3 : Fin 8) ≠ 6)).1,
      lift ho.2.2.1 (nz (by decide : (6 : Fin 8) ≠ 7)).1,
      lift ho.2.2.2 (nz (by decide : (7 : Fin 8) ≠ 2)).1⟩
  have p : InQuad P (V 2) (V 3) (V 6) (V 7) :=
    ⟨lift hp.1 (nz (by decide : (2 : Fin 8) ≠ 3)).2,lift hp.2.1 (nz (by decide : (3 : Fin 8) ≠ 6)).2,
      lift hp.2.2.1 (nz (by decide : (6 : Fin 8) ≠ 7)).2,
      lift hp.2.2.2 (nz (by decide : (7 : Fin 8) ≠ 2)).2⟩
  have cg : sarea (V 2) (V 6) P < sarea (V 2) (V 6) O := by
    linarith only [chord_change (V 2) (V 6) O P,neg 2 (by decide),pos 6 (by decide)]
  have dh : sarea (V 3) (V 7) O < sarea (V 3) (V 7) P := by
    linarith only [chord_change (V 3) (V 7) O P,pos 3 (by decide),neg 7 (by decide)]
  obtain ⟨_,hCDH,hDGH,_,_,hCGH,hCDG,_⟩ := LongCaps.areas S
  have cap {i j k : Fin 8} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
      (harea : sarea (V i) (V j) (V k) < 69/100)
      (ho : InTriangle O (V i) (V j) (V k)) (hp : InTriangle P (V i) (V j) (V k)) : False :=
    TopThreeFive.not_two_in_triangle_of_area S hi hj hk harea ho hp
  have cgO : 0 < sarea (V 2) (V 6) O := by
    by_contra! h
    have ho' : 0 < sarea (V 6) (V 2) O := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (lt_of_le_of_ne h (nz (by decide : (2 : Fin 8) ≠ 6)).1)
    have hp' : 0 < sarea (V 6) (V 2) P := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (cg.trans_le h)
    exact cap (by decide) (by decide) (by decide) hCDG ⟨o.1,o.2.1,ho'⟩ ⟨p.1,p.2.1,hp'⟩
  have cgP : sarea (V 2) (V 6) P < 0 := by
    by_contra! h
    exact cap (by decide) (by decide) (by decide) hCGH
      ⟨h.trans_lt cg,o.2.2.1,o.2.2.2⟩ ⟨lift h (nz (by decide : (2 : Fin 8) ≠ 6)).2,p.2.2.1,p.2.2.2⟩
  have dhO : sarea (V 3) (V 7) O < 0 := by
    by_contra! h
    exact cap (by decide) (by decide) (by decide) hCDH
      ⟨o.1,lift h (nz (by decide : (3 : Fin 8) ≠ 7)).1,o.2.2.2⟩ ⟨p.1,h.trans_lt dh,p.2.2.2⟩
  have dhP : 0 < sarea (V 3) (V 7) P := by
    by_contra! h
    have ho' : 0 < sarea (V 7) (V 3) O := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (dh.trans_le h)
    have hp' : 0 < sarea (V 7) (V 3) P := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (lt_of_le_of_ne h (nz (by decide : (3 : Fin 8) ≠ 7)).2)
    exact cap (by decide) (by decide) (by decide) hDGH ⟨o.2.1,o.2.2.1,ho'⟩ ⟨p.2.1,p.2.2.1,hp'⟩
  have hCO : OrientHolds true (sarea (W 2) (W 6) (W 8)) := cgO
  have hCP : OrientHolds false (sarea (W 2) (W 6) (W 9)) := cgP
  have hDO : OrientHolds false (sarea (W 3) (W 7) (W 8)) := dhO
  have hDP : OrientHolds true (sarea (W 3) (W 7) (W 9)) := dhP
  have cO := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hCO
  have cP := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hCP
  have dO := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hDO
  have dP := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hDP
  change s ≤ sarea (c,0) G O at cO
  change s ≤ -sarea (c,0) G P at cP
  change s ≤ -sarea (1,d) (0,h) O at dO
  change s ≤ sarea (1,d) (0,h) P at dP
  let U := P.1-O.1
  let L := O.2-P.2
  have h₁ : 2*s ≤ G.2*U-(c-G.1)*L := by
    unfold U L sarea at *
    linarith only [cO,cP]
  have h₂ : 2*s ≤ L-(h-d)*U := by
    unfold U L sarea at *
    linarith only [dO,dP]
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hcg : 0 ≤ c-G.1 := sub_nonneg.mpr (hgf.le.trans S.anchors.1.2.2.2.2.2.2.2.2.2.2)
  have hhd : 0 ≤ h-d := sub_nonneg.mpr S.anchors.2.2
  have hW : 0 < G.2-(c-G.1)*(h-d) := by
    have hW := hq.quadArea_pos
    rw [← quad_area (a := a) (b := b) (e := e) (f := f)]
    positivity
  have hU : 0 < U := by
    have hprod := mul_le_mul_of_nonneg_left (show (h-d)*U ≤ L by linarith only [h₂]) hcg
    apply pos_of_mul_pos_left _ hW.le
    linarith only [hprod,h₁]
  have hY : 2*s ≤ L := by linarith only [h₂,mul_nonneg hhd hU.le]
  have hL : 0 ≤ L := (by norm_num : 0 ≤ 2*s).trans hY
  have hX : 2*s ≤ U := by
    linarith only [h₁,mul_nonneg hcg hL,mul_nonneg (sub_nonneg.mpr S.G_open.2.2.2.le) hU.le]
  exact ⟨o,p,cgO,cgP,dhO,dhP,hX,hY⟩

theorem positive_FA (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) : 0 < sarea (V 5) (V 0) P := by
  by_contra! hl
  have ho : sarea (V 5) (V 0) O ≤ 0 := by
    linarith only [hl,chord_change (V 5) (V 0) O P,line_positive hw (i := 5) (by decide),
      line_negative S hw (i := 0) (by decide)]
  have flip {T : Point} (hp : sarea (V 5) (V 0) T ≤ 0) : 0 ≤ sarea (V 0) (V 5) T := by
    rw [sarea_swap₁₂]
    exact neg_nonneg.mpr hp
  exact Metric.no_two_in_cap S 6
    (TopThreeFive.in_two_cap_of_chord S 6 (S.in_octagon 8 (by decide) S.O_in) (flip ho))
    (TopThreeFive.in_two_cap_of_chord S 6 (S.in_octagon 9 (by decide) S.P_in) (flip hl))

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine
