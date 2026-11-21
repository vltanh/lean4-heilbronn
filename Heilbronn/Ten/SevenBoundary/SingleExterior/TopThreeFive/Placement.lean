module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Caps
public import Heilbronn.Ten.EightBoundary.LineChords

/-! Signs and strict placements common to all top three-vertex arc rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open SameUpperCap (capHull)
open EightBoundary (lineWord lineWord_true lineWord_false cap_contains_of_crossing_edges
  positive_of_hull outside_arc_nonneg chord_change)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "Q" => (sevenConfig a h b c d e f G O P)

structure Placement (a h b c d e f : ℝ) (G O P : Point) : Prop where
  o_ahf : InTriangle O (0,a) (f,1) (0,h)
  o_aeh : InTriangle O (0,a) (1,e) (0,h)
  p_aef : InTriangle P (0,a) (1,e) (f,1)
  P_right : O.1 < P.1
  dgo : 0 < sarea (1,d) G O
  chp : sarea (c,0) (0,h) P < 0
  agp : sarea (0,a) G P < 0
  bgp : sarea (b,0) G P < 0
  bhp : sarea (b,0) (0,h) P < 0
  arcO : ∀ i j : Fin 8, i < j → (j.val < 5 ∨ 5 ≤ i.val) →
    0 < sarea (capHull a h b c d e f G i) (capHull a h b c d e f G j) O
  arcP : ∀ i j : Fin 8, i < j → (j.val < 5 ∨ 5 ≤ i.val) →
    0 < sarea (capHull a h b c d e f G i) (capHull a h b c d e f G j) P

theorem point_edge_ne_zero (S : Setting a h b c d e f G O P) {i j : Fin 8} (hij : i ≠ j) :
    sarea (V i) (V j) O ≠ 0 ∧ sarea (V i) (V j) P ≠ 0 := by
  have distinct (k : Fin 8) : hullIndex k ≠ 8 ∧ hullIndex k ≠ 9 := by
    have hx := hullIndex_lt k
    constructor <;> intro he <;> rw [he] at hx <;> norm_num at hx
  rw [hullIndex_spec (O := O) (P := P),hullIndex_spec (O := O) (P := P)]
  have hm := Astar_pos.trans_le S.clearance
  exact ⟨sarea_ne_zero_of_min_pos hm _ _ 8 (hullIndex_injective.ne hij) (distinct j).1 (distinct i).1,
    sarea_ne_zero_of_min_pos hm _ _ 9 (hullIndex_injective.ne hij) (distinct j).2 (distinct i).2⟩

theorem placement (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 2 i) : Placement a h b c d e f G O P := by
  let T : Set Point := {V 7,V 0,V 4,V 5}
  have hV := S.hull_convex
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  have hn (i : Fin 8) (hi : i.val < 5) : sarea O P (V i) < 0 := by
    apply (lineWord_false (S.nonzero_line i)).1
    rw [hw]
    exact (by decide : ∀ i : Fin 8, i.val < 5 → arcWord 5 2 i = false) i hi
  have hp (i : Fin 8) (hi : 5 ≤ i.val) : 0 < sarea O P (V i) := by
    apply lineWord_true.1
    rw [hw]
    exact (by decide : ∀ i : Fin 8, 5 ≤ i.val → arcWord 5 2 i = true) i hi
  have nz {i j : Fin 8} (hij : i ≠ j) :=
    point_edge_ne_zero S hij
  obtain ⟨hOT,hPT⟩ := cap_contains_of_crossing_edges
    (S := T) (A := V 7) (B := V 0) (C := V 4) (D := V 5)
    (by simp [T]) (by simp [T]) (by simp [T]) (by simp [T]) (hO 7) (hP 4)
    (hp 7 (by decide)) (hn 0 (by decide)) (hn 4 (by decide)) (hp 5 (by decide))
  have arcSide {i j : Fin 8} (hij : i < j) (hArc : j.val < 5 ∨ 5 ≤ i.val) :
      ∀ Y ∈ T, 0 ≤ sarea (V i) (V j) Y := by
    intro Y hY
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl | rfl <;>
      apply outside_arc_nonneg hV hij <;>
      rcases hArc with hArc | hArc <;>
      simp only [Fin.le_def,Fin.lt_def] at * <;> omega
  have hAO (i j : Fin 8) (hij : i < j) (hArc : j.val < 5 ∨ 5 ≤ i.val) :=
    positive_of_hull hOT (arcSide hij hArc) (nz hij.ne).1
  have hAP (i j : Fin 8) (hij : i < j) (hArc : j.val < 5 ∨ 5 ≤ i.val) :=
    positive_of_hull hPT (arcSide hij hArc) (nz hij.ne).2
  have aeo := hAO 0 4 (by decide) (Or.inl (by decide))
  have aep := hAP 0 4 (by decide) (Or.inl (by decide))
  have fho := hAO 5 7 (by decide) (Or.inr (by decide))
  have change_lt {i j : Fin 8} (hi : i.val < 5) (hj : 5 ≤ j.val) :
      sarea (V i) (V j) P < sarea (V i) (V j) O := by
    linarith only [chord_change (V i) (V j) O P, hn i hi, hp j hj]
  have into_AEF {X : Point} (he : 0 < sarea (V 0) (V 4) X)
      (hf : 0 < sarea (V 4) (V 5) X) (hn : sarea (V 0) (V 5) X < 0) :
      InTriangle X (V 0) (V 4) (V 5) :=
    ⟨he,hf,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
  have afo : 0 < sarea (V 0) (V 5) O := by
    by_contra! he
    have hl := lt_of_le_of_ne he (nz (i := 0) (j := 5) (by decide)).1
    have hLP := (change_lt (i := 0) (j := 5) (by decide) (by decide)).trans hl
    exact not_two_in_triangle_of_area S (by decide) (by decide) (by decide)
      (aef_bef_area S).1 (into_AEF aeo (hO 4) hl) (into_AEF aep (hP 4) hLP)
  have afp : sarea (V 0) (V 5) P < 0 := by
    by_contra! he
    exact Metric.no_two_in_cap S 6 (in_two_cap_of_chord S 6 hO afo.le) (in_two_cap_of_chord S 6 hP he)
  have dgo : 0 < sarea (V 3) (V 6) O := by
    by_contra! he
    have hP' := ((change_lt (i := 3) (j := 6) (by decide) (by decide)).trans_le he).le
    have conv {T : Point} (h : sarea (V 3) (V 6) T ≤ 0) : 0 ≤ sarea (V 6) (V 3) T := by
      rw [sarea_swap₁₂]
      exact neg_nonneg.mpr h
    exact Metric.no_two_in_cap S 4 (in_two_cap_of_chord S 4 hO (conv he))
      (in_two_cap_of_chord S 4 hP (conv hP'))
  have chp : sarea (V 2) (V 7) P < 0 := by
    by_contra! he
    have hO' := he.trans ((change_lt (i := 2) (j := 7) (by decide) (by decide)).le)
    exact Metric.no_two_in_cap S 0 (in_two_cap_of_chord S 0 hO hO') (in_two_cap_of_chord S 0 hP he)
  have bgp : sarea (V 1) (V 6) P < 0 := by
    by_contra! he
    have hO' := he.trans ((change_lt (i := 1) (j := 6) (by decide) (by decide)).le)
    exact Metric.no_two_in_cap S 7 (in_two_cap_of_chord S 7 hO hO') (in_two_cap_of_chord S 7 hP he)
  have eho : 0 < sarea (V 4) (V 7) O := by
    by_contra! he
    have hP' := ((change_lt (i := 4) (j := 7) (by decide) (by decide)).trans_le he).le
    have conv {T : Point} (h : sarea (V 4) (V 7) T ≤ 0) : 0 ≤ sarea (V 7) (V 4) T := by
      rw [sarea_swap₁₂]
      exact neg_nonneg.mpr h
    exact Metric.no_two_in_cap S 5 (in_two_cap_of_chord S 5 hO (conv he))
      (in_two_cap_of_chord S 5 hP (conv hP'))
  obtain ⟨⟨ha,hah,hh,hb,_,_,_,_,_,hbf,_⟩,_,_⟩ := S.anchors
  have P_right : O.1 < P.1 := by
    have hu := hp 7 (by decide)
    have hl := hn 0 (by decide)
    simp [capHull,sarea] at hu hl
    have hv : 0 < (P.1-O.1)*(h-a) := by nlinarith only [hu,hl]
    exact sub_pos.mp (pos_of_mul_pos_left hv (sub_nonneg.mpr hah.le))
  have agp : sarea (0,a) G P < 0 := by
    have hAFG : 0 < sarea (0,a) (f,1) G := hV 0 5 6 (by decide) (by decide)
    have heq : f*sarea (0,a) G P = G.1*sarea (0,a) (f,1) P-P.1*sarea (0,a) (f,1) G := by
      unfold sarea
      ring
    have hneg : f*sarea (0,a) G P < 0 := by
      rw [heq]
      exact sub_neg.mpr ((mul_neg_of_pos_of_neg S.G_open.1 afp).trans
        (mul_pos S.P_open.1 hAFG))
    exact neg_of_mul_neg_right hneg (hb.le.trans hbf)
  have bhp : sarea (b,0) (0,h) P < 0 := by
    have hBGH : 0 < sarea (b,0) G (0,h) := hV 1 6 7 (by decide) (by decide)
    have heq : G.2*sarea (b,0) (0,h) P = h*sarea (b,0) G P-P.2*sarea (b,0) G (0,h) := by
      unfold sarea
      ring
    have hneg : G.2*sarea (b,0) (0,h) P < 0 := by
      rw [heq]
      exact sub_neg.mpr ((mul_neg_of_pos_of_neg (ha.trans hah) bgp).trans
        (mul_pos S.P_open.2.2.1 hBGH))
    exact neg_of_mul_neg_right hneg S.G_open.2.2.1.le
  exact ⟨⟨afo,fho,hO 7⟩,⟨aeo,eho,hO 7⟩,into_AEF aep (hP 4) afp,P_right,
    dgo,chp,agp,bgp,bhp,hAO,hAP⟩

set_option maxHeartbeats 1000000 in
theorem swap_interior (S : Setting a h b c d e f G O P) : Setting a h b c d e f G P O := by
  refine ⟨S.anchors,?_,S.G_open,S.P_open,S.O_open,S.exterior,S.P_in,S.O_in⟩
  exact min_sub S.clearance _ ![0,1,2,3,4,5,6,7,9,8] (by decide) (by decide)
    (fun i => by fin_cases i <;> simp [sevenConfig])

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
