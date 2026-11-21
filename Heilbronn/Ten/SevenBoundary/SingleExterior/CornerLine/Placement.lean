module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Frame

/-! Common placements for the AB and EF line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open SameUpperCap (capHull)
open EightBoundary (lineWord lineWord_true lineWord_false cap_contains_of_crossing_edges chord_change)
open Nine.QuadrilateralHull (ConvexQuad InQuad)
open Cover

local notation "s" => (93/1000 : ℝ)

structure Placement (a h b e f : ℝ) (G O P : Point) : Prop where
  O_abe : InTriangle O (0,a) (b,0) (1,e)
  O_abf : InTriangle O (0,a) (b,0) (f,1)
  P_aef : InTriangle P (0,a) (1,e) (f,1)
  P_bef : InTriangle P (b,0) (1,e) (f,1)
  ae_gap : 2*s ≤ P.2-O.2-(e-a)*(P.1-O.1)
  bf_gap : 2*s ≤ P.1-O.1-(f-b)*(P.2-O.2)
  O_left : O.1 < P.1
  O_below : O.2 < P.2

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint (TopThreeFive.coordinates a h b c d e f G O P))

theorem line_positive (_S : Setting a h b c d e f G O P)
    (hh : ∀ i, lineWord V O P i = arcWord 5 3 i) {i : Fin 8}
    (hi : i = 0 ∨ 5 ≤ i.val) : 0 < sarea O P (V i) := by
  apply lineWord_true.mp
  rw [hh]
  exact (by decide : ∀ i : Fin 8, i = 0 ∨ 5 ≤ i.val → arcWord 5 3 i = true) i hi

theorem line_negative (S : Setting a h b c d e f G O P)
    (hh : ∀ i, lineWord V O P i = arcWord 5 3 i) {i : Fin 8}
    (hi : 1 ≤ i.val ∧ i.val ≤ 4) : sarea O P (V i) < 0 := by
  apply (lineWord_false (S.nonzero_line i)).mp
  rw [hh]
  exact (by decide : ∀ i : Fin 8, 1 ≤ i.val ∧ i.val ≤ 4 → arcWord 5 3 i = false) i hi

theorem placement (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i) : Placement a h b e f G O P := by
  have hq : ConvexQuad (V 0) (V 1) (V 4) (V 5) := by
    have hv := S.hull_convex
    refine ⟨hv 0 1 4 (by decide) (by decide),hv 1 4 5 (by decide) (by decide),?_,?_⟩
    · exact (sarea_cycle (V 0) (V 4) (V 5)).symm ▸ hv 0 4 5 (by decide) (by decide)
    · rw [sarea_cycle (V 1) (V 5) (V 0),sarea_cycle (V 0) (V 1) (V 5)]
      exact hv 0 1 5 (by decide) (by decide)
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  have pos (i : Fin 8) (hi : i=0 ∨ 5 ≤ i.val) := line_positive S hw hi
  have neg (i : Fin 8) (hi : 1 ≤ i.val ∧ i.val ≤ 4) := line_negative S hw hi
  obtain ⟨hOm,hPm⟩ := cap_contains_of_crossing_edges (S := {V 0,V 1,V 4,V 5})
    (A := V 0) (B := V 1) (C := V 4) (D := V 5)
    (by simp) (by simp) (by simp) (by simp) (hO 0) (hP 4)
    (pos 0 (by decide)) (neg 1 (by decide)) (neg 4 (by decide)) (pos 5 (by decide))
  have ho := closed_quad_of_mem hq hOm
  have hp := closed_quad_of_mem hq hPm
  have nz {i j : Fin 8} (hij : i ≠ j) := TopThreeFive.point_edge_ne_zero S hij
  have lift {x : ℝ} (h : 0 ≤ x) (h' : x ≠ 0) : 0 < x := lt_of_le_of_ne h h'.symm
  have o : InQuad O (V 0) (V 1) (V 4) (V 5) :=
    ⟨lift ho.1 (nz (by decide : (0 : Fin 8) ≠ 1)).1,lift ho.2.1 (nz (by decide : (1 : Fin 8) ≠ 4)).1,
      lift ho.2.2.1 (nz (by decide : (4 : Fin 8) ≠ 5)).1,
      lift ho.2.2.2 (nz (by decide : (5 : Fin 8) ≠ 0)).1⟩
  have p : InQuad P (V 0) (V 1) (V 4) (V 5) :=
    ⟨lift hp.1 (nz (by decide : (0 : Fin 8) ≠ 1)).2,lift hp.2.1 (nz (by decide : (1 : Fin 8) ≠ 4)).2,
      lift hp.2.2.1 (nz (by decide : (4 : Fin 8) ≠ 5)).2,
      lift hp.2.2.2 (nz (by decide : (5 : Fin 8) ≠ 0)).2⟩
  have ae : sarea (V 0) (V 4) O < sarea (V 0) (V 4) P := by
    linarith only [chord_change (V 0) (V 4) O P,pos 0 (by decide),neg 4 (by decide)]
  have bf : sarea (V 1) (V 5) P < sarea (V 1) (V 5) O := by
    linarith only [chord_change (V 1) (V 5) O P,pos 5 (by decide),neg 1 (by decide)]
  obtain ⟨hAEF,_,_,hABE,hBEF,_,_,hABF⟩ := LongCaps.areas S
  have cap {i j k : Fin 8} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
      (harea : sarea (V i) (V j) (V k) < 69/100)
      (ho : InTriangle O (V i) (V j) (V k)) (hp : InTriangle P (V i) (V j) (V k)) : False :=
    TopThreeFive.not_two_in_triangle_of_area S hi hj hk harea ho hp
  have aeO : sarea (V 0) (V 4) O < 0 := by
    by_contra! he
    exact cap (by decide) (by decide) (by decide) hAEF
      ⟨lift he (nz (by decide : (0 : Fin 8) ≠ 4)).1,o.2.2.1,o.2.2.2⟩
      ⟨he.trans_lt ae,p.2.2.1,p.2.2.2⟩
  have aeP : 0 < sarea (V 0) (V 4) P := by
    by_contra! he
    have ho' : 0 < sarea (V 4) (V 0) O := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (ae.trans_le he)
    have hp' : 0 < sarea (V 4) (V 0) P := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (lt_of_le_of_ne he (nz (by decide : (0 : Fin 8) ≠ 4)).2)
    exact cap (by decide) (by decide) (by decide) hABE ⟨o.1,o.2.1,ho'⟩ ⟨p.1,p.2.1,hp'⟩
  have bfO : 0 < sarea (V 1) (V 5) O := by
    by_contra! he
    have ho' : 0 < sarea (V 5) (V 1) O := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (lt_of_le_of_ne he (nz (by decide : (1 : Fin 8) ≠ 5)).1)
    have hp' : 0 < sarea (V 5) (V 1) P := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (bf.trans_le he)
    exact cap (by decide) (by decide) (by decide) hBEF ⟨o.2.1,o.2.2.1,ho'⟩ ⟨p.2.1,p.2.2.1,hp'⟩
  have bfP : sarea (V 1) (V 5) P < 0 := by
    by_contra! he
    exact cap (by decide) (by decide) (by decide) hABF
      ⟨o.1,he.trans_lt bf,o.2.2.2⟩ ⟨p.1,lift he (nz (by decide : (1 : Fin 8) ≠ 5)).2,p.2.2.2⟩
  have aop : OrientHolds true (sarea (W 0) (W 8) (W 9)) := by
    change 0 < sarea (V 0) O P
    rw [← sarea_cycle (V 0) O P]
    exact pos 0 (by decide)
  have bop : OrientHolds false (sarea (W 1) (W 8) (W 9)) := by
    change sarea (V 1) O P < 0
    rw [← sarea_cycle (V 1) O P]
    exact neg 1 (by decide)
  have eop : OrientHolds false (sarea (W 4) (W 8) (W 9)) := by
    change sarea (V 4) O P < 0
    rw [← sarea_cycle (V 4) O P]
    exact neg 4 (by decide)
  have fop : OrientHolds true (sarea (W 5) (W 8) (W 9)) := by
    change 0 < sarea (V 5) O P
    rw [← sarea_cycle (V 5) O P]
    exact pos 5 (by decide)
  have hA := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) aop
  have hB := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bop
  have hE := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eop
  have hF := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fop
  change s ≤ sarea (0,a) O P at hA
  change s ≤ -sarea (b,0) O P at hB
  change s ≤ -sarea (1,e) O P at hE
  change s ≤ sarea (f,1) O P at hF
  unfold sarea at hA hB hE hF
  let U := P.1-O.1
  let V₀ := P.2-O.2
  have h1 : 2*s ≤ V₀-(e-a)*U := by dsimp [U,V₀]; linarith only [hA,hE]
  have h2 : 2*s ≤ U-(f-b)*V₀ := by dsimp [U,V₀]; linarith only [hB,hF]
  obtain ⟨⟨ha,_,_,hb,_,hc,_,_,he,hbf,hfc⟩,hae,_⟩ := S.anchors
  have hfb : 0 ≤ f-b := sub_nonneg.mpr hbf
  have hea : 0 ≤ e-a := sub_nonneg.mpr hae
  have hp₀ : 0 < 1-(f-b)*(e-a) := by
    have ha₁ : e-a < 1 := by linarith only [he,ha]
    have hb₁ : f-b < 1 := by linarith only [hfc,hc,hb]
    have ho := mul_le_mul_of_nonneg_right hb₁.le hea
    linarith only [ho,ha₁]
  have hU : 0 < U := by
    have hprod := mul_le_mul_of_nonneg_left (show (e-a)*U ≤ V₀ by linarith only [h1]) hfb
    apply pos_of_mul_pos_left _ hp₀.le
    linarith only [hprod,h2]
  have hV : 0 < V₀ := by linarith only [h1,mul_nonneg hea hU.le]
  refine ⟨⟨o.1,o.2.1,?_⟩,⟨o.1,bfO,o.2.2.2⟩,⟨aeP,p.2.2.1,p.2.2.2⟩,
    ⟨p.2.1,p.2.2.1,?_⟩,h1,h2,sub_pos.mp hU,sub_pos.mp hV⟩
  · change 0 < sarea (V 4) (V 0) O
    rw [sarea_swap₁₂]
    exact neg_pos.mpr aeO
  · change 0 < sarea (V 5) (V 1) P
    rw [sarea_swap₁₂]
    exact neg_pos.mpr bfP

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
