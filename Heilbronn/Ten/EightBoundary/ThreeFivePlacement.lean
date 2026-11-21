module

public import Heilbronn.Ten.EightBoundary.LineChords
public import Heilbronn.Ten.EightBoundary.TriangleCaps

/-!
# Placement in the eight-contact 3/5 line case

For the positive arc `H,G,F` and negative arc `A,B,C,D,E`, the two
points lie on opposite sides of the chord `AF`. The actual triangle and
virtual corner capacities fix the point on each side. This proves the
sign and containment claims of `n10/hand/N8_TRIANGLE_CAPS.md`, §3, and
the two additional signs in `N8_THREE_FIVE.md`, §1.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue
open Heilbronn.Nine.QuadrilateralHull (InClosedQuad)

/-- All the unconditional signs and point placements in the representative with
`A,B,C,D,E` on the negative side of `OP` and `F,G,H` on its positive side. -/
structure ThreeFivePlacement (a b c d e f g h : ℝ) (O P : Point) : Prop where
  o_ahf : InTriangle O (0, a) (f, 1) (0, h)
  o_aeh : InTriangle O (0, a) (1, e) (0, h)
  p_aef : InTriangle P (0, a) (1, e) (f, 1)
  aeo : 0 < sarea (0, a) (1, e) O
  aep : 0 < sarea (0, a) (1, e) P
  fho : 0 < sarea (f, 1) (0, h) O
  fhp : 0 < sarea (f, 1) (0, h) P
  afo : 0 < sarea (0, a) (f, 1) O
  afp : sarea (0, a) (f, 1) P < 0
  agp : sarea (0, a) (g, 1) P < 0
  dgo : 0 < sarea (1, d) (g, 1) O
  chp : sarea (c, 0) (0, h) P < 0
  bgp : sarea (b, 0) (g, 1) P < 0
  eho : 0 < sarea (1, e) (0, h) O
  bfo : 0 < sarea (b, 0) (f, 1) O
  cfo : 0 < sarea (c, 0) (f, 1) O
  dfo : 0 < sarea (1, d) (f, 1) O
  ego : 0 < sarea (1, e) (g, 1) O
  bhp : sarea (b, 0) (0, h) P < 0
  arcO : ∀ i j : Fin 8, i < j → (j.val < 5 ∨ 5 ≤ i.val) →
    0 < sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) O
  arcP : ∀ i j : Fin 8, i < j → (j.val < 5 ∨ 5 ≤ i.val) →
    0 < sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) P

private theorem not_two_in_top_cap {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : InClosedQuad O (1, e) (f, 1) (g, 1) (0, h))
    (hP : InClosedQuad P (1, e) (f, 1) (g, 1) (0, h)) : False := by
  exact not_two_in_same_side_cap_rotated hA hmin 3
    ⟨hO.2.2.1, hO.2.2.2, hO.1, hO.2.1⟩ ⟨hP.2.2.1, hP.2.2.2, hP.1, hP.2.1⟩

private theorem not_two_in_AEF_local {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : InTriangle O (0, a) (1, e) (f, 1))
    (hP : InTriangle P (0, a) (1, e) (f, 1)) : False := by
  have hsub : 93 / 2000 ≤ minTriangleArea ![(0, a), (1, e), (f, 1), O, P] :=
    min_sub hmin _ ![0, 4, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hh := twoInteriorPointLemma _ _ _ _ _ (Or.inl hO) (Or.inl hP) _ (by norm_num) hsub
  have hupper := sarea_AEF_lt hA hmin
  rw [triangleArea_eq, abs_of_pos (inTri_pos hO)] at hh
  have hroot : (69 / 40 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [hh, hupper, hroot]

/-- Both interior points have the forced placements and signs of the entire 3/5 line class. -/
theorem threeFivePlacement {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hline : lineWord (octagon a b c d e f g h) O P = LineClass.threeFive.word) :
    ThreeFivePlacement a b c d e f g h O P := by
  let V := octagon a b c d e f g h
  let S : Set Point := {V 7, V 0, V 4, V 5}
  have hV := octagon_convex hA
  have hB := boundaryBounds_of_min hA hmin
  have hOi : InPolygon V O := eightConfig_first_inPolygon hA hO hmin
  have hPi : InPolygon V P := eightConfig_second_inPolygon hA hP hmin
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
  have hn (i : Fin 8) (hi : i.val < 5) : sarea O P (V i) < 0 := by
    apply (lineWord_false (nonzero_line_at_contacts hpos i)).1
    rw [hline]
    exact (by decide : ∀ i : Fin 8, i.val < 5 → LineClass.threeFive.word i = false) i hi
  have hp (i : Fin 8) (hi : 5 ≤ i.val) : 0 < sarea O P (V i) := by
    apply lineWord_true.1
    rw [hline]
    exact (by decide : ∀ i : Fin 8, 5 ≤ i.val → LineClass.threeFive.word i = true) i hi
  have nz {i j : Fin 8} (hij : i ≠ j) :
      sarea (V i) (V j) O ≠ 0 ∧ sarea (V i) (V j) P ≠ 0 := point_edge_ne_zero hmin hij
  obtain ⟨hOS, hPS⟩ := cap_contains_of_crossing_edges
    (S := S) (A := V 7) (B := V 0) (C := V 4) (D := V 5)
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S]) (hOi 7) (hPi 4)
    (hp 7 (by decide)) (hn 0 (by decide)) (hn 4 (by decide)) (hp 5 (by decide))
  have arcSide {i j : Fin 8} (hij : i < j) (hArc : j.val < 5 ∨ 5 ≤ i.val) :
      ∀ Y ∈ S, 0 ≤ sarea (V i) (V j) Y := by
    intro Y hY
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl | rfl <;>
      apply outside_arc_nonneg hV hij <;>
      rcases hArc with hArc | hArc <;>
      simp only [Fin.le_def, Fin.lt_def] at * <;> omega
  have aeo : 0 < sarea (V 0) (V 4) O :=
    positive_of_hull hOS (arcSide (by decide) (Or.inl (by decide))) (nz (by decide)).1
  have aep : 0 < sarea (V 0) (V 4) P :=
    positive_of_hull hPS (arcSide (by decide) (Or.inl (by decide))) (nz (by decide)).2
  have fho : 0 < sarea (V 5) (V 7) O :=
    positive_of_hull hOS (arcSide (by decide) (Or.inr (by decide))) (nz (by decide)).1
  have fhp : 0 < sarea (V 5) (V 7) P :=
    positive_of_hull hPS (arcSide (by decide) (Or.inr (by decide))) (nz (by decide)).2
  have change_lt {i j : Fin 8} (hi : i.val < 5) (hj : 5 ≤ j.val) :
      sarea (V i) (V j) P < sarea (V i) (V j) O := by
    have he := chord_change (V i) (V j) O P
    linarith only [he, hn i hi, hp j hj]
  have into_AEF {X : Point} (he : 0 < sarea (V 0) (V 4) X)
      (hf : 0 < sarea (V 4) (V 5) X) (hn : sarea (V 0) (V 5) X < 0) :
      InTriangle X (V 0) (V 4) (V 5) :=
    ⟨he, hf, by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
  have afo : 0 < sarea (V 0) (V 5) O := by
    by_contra! he
    have hneg := lt_of_le_of_ne he (nz (i := 0) (j := 5) (by decide)).1
    exact not_two_in_AEF_local hA hmin (into_AEF aeo (hOi 4) hneg)
      (into_AEF aep (hPi 4) ((change_lt (i := 0) (j := 5) (by decide) (by decide)).trans hneg))
  have afp : sarea (V 0) (V 5) P < 0 := by
    by_contra! he
    exact not_two_on_corner_side_AF hA hmin hO.mem hP.mem afo.le he
  have p_aef := into_AEF aep (hPi 4) afp
  have o_ahf : InTriangle O (V 0) (V 5) (V 7) := ⟨afo, fho, hOi 7⟩
  have dgo : 0 < sarea (V 3) (V 6) O := by
    by_contra! he
    have hP' := ((change_lt (i := 3) (j := 6) (by decide) (by decide)).trans_le he).le
    have hx := not_two_on_corner_side_rotated hA hmin hO.mem hP.mem 3
    change (0 ≤ sarea (V 6) (V 3) O → 0 ≤ sarea (V 6) (V 3) P → False) at hx
    rw [sarea_swap₁₂ (V 3) (V 6), sarea_swap₁₂ (V 3) (V 6)] at hx
    exact hx (neg_nonneg.mpr he) (neg_nonneg.mpr hP')
  have chp : sarea (V 2) (V 7) P < 0 := by
    by_contra! he
    have hO' := he.trans ((change_lt (i := 2) (j := 7) (by decide) (by decide)).le)
    have hx := not_two_on_corner_side_rotated hA hmin hO.mem hP.mem 1
    change (0 ≤ sarea (V 2) (V 7) O → 0 ≤ sarea (V 2) (V 7) P → False) at hx
    exact hx hO' he
  have bgp : sarea (V 1) (V 6) P < 0 := by
    by_contra! he
    have hO' := he.trans ((change_lt (i := 1) (j := 6) (by decide) (by decide)).le)
    exact not_two_in_same_side_cap hB hmin ⟨(hOi 0).le, hO', (hOi 6).le, (hOi 7).le⟩
      ⟨(hPi 0).le, he, (hPi 6).le, (hPi 7).le⟩
  have eho : 0 < sarea (V 4) (V 7) O := by
    by_contra! he
    have hP' := ((change_lt (i := 4) (j := 7) (by decide) (by decide)).trans_le he).le
    have hor {X : Point} (h : sarea (V 4) (V 7) X ≤ 0) : 0 ≤ sarea (V 7) (V 4) X := by
      rw [sarea_swap₁₂]; exact neg_nonneg.mpr h
    exact not_two_in_top_cap hA hmin ⟨(hOi 4).le, (hOi 5).le, (hOi 6).le, hor he⟩
      ⟨(hPi 4).le, (hPi 5).le, (hPi 6).le, hor hP'⟩
  have o_aeh : InTriangle O (V 0) (V 4) (V 7) := ⟨aeo, eho, hOi 7⟩
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := hA
  have hf' := hg.trans hgf
  have hh' := ha.trans hah
  have agp : sarea (V 0) (V 6) P < 0 := by
    have heq : f * sarea (V 0) (V 6) P =
        g * sarea (V 0) (V 5) P - (f - g) * (1 - a) * P.1 := by
      change f * sarea (0, a) (g, 1) P =
        g * sarea (0, a) (f, 1) P - (f - g) * (1 - a) * P.1
      unfold sarea
      ring
    have hneg : f * sarea (V 0) (V 6) P < 0 := by
      rw [heq]
      linarith only [mul_neg_of_pos_of_neg hg afp, mul_pos (mul_pos (sub_pos.mpr hgf)
        (sub_pos.mpr (hah.trans hh))) hP.1]
    exact neg_of_mul_neg_right hneg hf'.le
  have fo_of_ahf (i : Fin 8) (hi : i < 5) : 0 < sarea (V i) (V 5) O := by
    apply positive_of_hull (mem_convexHull_of_inTriangle o_ahf) ?_ (nz hi.ne).1
    intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · exact outside_arc_nonneg hV hi (Or.inl (Fin.zero_le _))
    · exact outside_arc_nonneg hV hi (Or.inr le_rfl)
    · exact outside_arc_nonneg hV hi (Or.inr (by decide))
  have ego : 0 < sarea (V 4) (V 6) O := by
    apply positive_of_hull (mem_convexHull_of_inTriangle o_aeh) ?_
      (nz (i := 4) (j := 6) (by decide)).1
    intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · exact outside_arc_nonneg hV (by decide) (Or.inl (by decide))
    · exact outside_arc_nonneg hV (by decide) (Or.inl le_rfl)
    · exact outside_arc_nonneg hV (by decide) (Or.inr (by decide))
  have bhp : sarea (V 1) (V 7) P < 0 := by
    have heq : sarea (V 1) (V 7) P =
        h * sarea (V 1) (V 6) P - P.2 * (h * g + b * (1 - h)) := by
      change sarea (b, 0) (0, h) P = h * sarea (b, 0) (g, 1) P - P.2 * (h * g + b * (1 - h))
      unfold sarea
      ring
    rw [heq]
    linarith only [mul_neg_of_pos_of_neg hh' bgp,
      mul_pos hP.2.2.1 (add_pos (mul_pos hh' hg) (mul_pos hb (sub_pos.mpr hh)))]
  exact ⟨o_ahf, o_aeh, p_aef, aeo, aep, fho, fhp, afo, afp, agp, dgo, chp, bgp, eho,
    fo_of_ahf 1 (by decide), fo_of_ahf 2 (by decide), fo_of_ahf 3 (by decide), ego, bhp,
    fun i j hij ha => positive_of_hull hOS (arcSide hij ha) (nz hij.ne).1,
    fun i j hij ha => positive_of_hull hPS (arcSide hij ha) (nz hij.ne).2⟩

end Heilbronn.Ten.EightBoundary
