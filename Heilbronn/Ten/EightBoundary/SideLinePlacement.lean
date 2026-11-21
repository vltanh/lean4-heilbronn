module

public import Heilbronn.Ten.EightBoundary.LineChords
public import Heilbronn.Ten.EightBoundary.TriangleCaps

/-!
# Common placements for the same-side 4/4 line class

The representative has negative vertices `A,B,C,D` and positive vertices
`E,F,G,H`. The crossing edges place the two points between `AD` and `EH`.
The virtual corner and same-side cap capacities then fix six further
signs. These are the shared premises of N8_SIDE_CONTAINED.md and
N8_SIDE_OUTSIDE.md.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue
open Heilbronn.Nine.QuadrilateralHull (InClosedQuad)

/-- The common forced signs in the representative same-side 4/4 class. -/
structure SideLinePlacement (a b c d e f g h : ℝ) (O P : Point) : Prop where
  arcO : ∀ i j : Fin 8, i < j → (j.val < 4 ∨ 4 ≤ i.val) →
    0 < sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) O
  arcP : ∀ i j : Fin 8, i < j → (j.val < 4 ∨ 4 ≤ i.val) →
    0 < sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) P
  chord_lt : ∀ i j : Fin 8, i.val < 4 → 4 ≤ j.val →
    sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) P <
      sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) O
  afp : sarea (0, a) (f, 1) P < 0
  chp : sarea (c, 0) (0, h) P < 0
  beo : 0 < sarea (b, 0) (1, e) O
  dgo : 0 < sarea (1, d) (g, 1) O
  bgp : sarea (b, 0) (g, 1) P < 0
  cfo : 0 < sarea (c, 0) (f, 1) O
  agp : sarea (0, a) (g, 1) P < 0
  ceo : 0 < sarea (c, 0) (1, e) O
  bhp : sarea (b, 0) (0, h) P < 0
  dfo : 0 < sarea (1, d) (f, 1) O

/-- The chord `AG` lies above any point on or beyond `AF` on its corner side. -/
theorem sarea_AG_neg_of_AF_nonpos {a f g : ℝ} {X : Point}
    (ha : a < 1) (hg : 0 < g) (hgf : g < f) (hX : InOpenSquare X)
    (hAF : sarea (0, a) (f, 1) X ≤ 0) : sarea (0, a) (g, 1) X < 0 := by
  have heq : f * sarea (0, a) (g, 1) X =
      g * sarea (0, a) (f, 1) X - (f - g) * (1 - a) * X.1 := by
    unfold sarea
    ring
  have ht : f * sarea (0, a) (g, 1) X < 0 := by
    rw [heq]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hg.le hAF,
      mul_pos (mul_pos (sub_pos.mpr hgf) (sub_pos.mpr ha)) hX.1]
  exact neg_of_mul_neg_right ht (hg.trans hgf).le

/-- The `CE` clearance follows from a point on the nonnegative side of `BE`. -/
theorem sarea_CE_pos_of_BE_nonneg {b c e : ℝ} {X : Point}
    (hbc : b < c) (hc : c < 1) (he : 0 < e) (hX : InOpenSquare X)
    (hBE : 0 ≤ sarea (b, 0) (1, e) X) : 0 < sarea (c, 0) (1, e) X := by
  have heq : (1 - b) * sarea (c, 0) (1, e) X =
      (1 - c) * sarea (b, 0) (1, e) X + (c - b) * e * (1 - X.1) := by
    unfold sarea
    ring
  have ht : 0 < (1 - b) * sarea (c, 0) (1, e) X := by
    rw [heq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hc.le) hBE)
      (mul_pos (mul_pos (sub_pos.mpr hbc) he) (sub_pos.mpr hX.2.1))
  exact pos_of_mul_pos_right ht (sub_nonneg.mpr (hbc.trans hc).le)

/-- The `BH` clearance follows from a point on the nonpositive side of `BG`. -/
theorem sarea_BH_neg_of_BG_nonpos {b g h : ℝ} {X : Point}
    (hb : 0 < b) (hg : 0 < g) (hh : 0 < h) (hh1 : h < 1) (hX : InOpenSquare X)
    (hBG : sarea (b, 0) (g, 1) X ≤ 0) : sarea (b, 0) (0, h) X < 0 := by
  have heq : sarea (b, 0) (0, h) X =
      h * sarea (b, 0) (g, 1) X - X.2 * (h * g + b * (1 - h)) := by
    unfold sarea
    ring
  rw [heq]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hh.le hBG,
    mul_pos hX.2.2.1 (add_pos (mul_pos hh hg) (mul_pos hb (sub_pos.mpr hh1)))]

/-- The `DF` clearance follows from a point on the nonnegative side of `CF`. -/
theorem sarea_DF_pos_of_CF_nonneg {c d f : ℝ} {X : Point}
    (hc : c < 1) (hd : 0 < d) (hd1 : d < 1) (hf : f < 1) (hX : InOpenSquare X)
    (hCF : 0 ≤ sarea (c, 0) (f, 1) X) : 0 < sarea (1, d) (f, 1) X := by
  have heq : sarea (1, d) (f, 1) X =
      (1 - d) * sarea (c, 0) (f, 1) X +
        (1 - X.2) * ((1 - d) * (1 - c) + (1 - f) * d) := by
    unfold sarea
    ring
  rw [heq]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hd1.le) hCF)
    (mul_pos (sub_pos.mpr hX.2.2.2) (add_pos
      (mul_pos (sub_pos.mpr hd1) (sub_pos.mpr hc)) (mul_pos (sub_pos.mpr hf) hd)))

theorem sideLinePlacement {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hline : lineWord (octagon a b c d e f g h) O P = LineClass.sideFour.word) :
    SideLinePlacement a b c d e f g h O P := by
  let V := octagon a b c d e f g h
  let S : Set Point := {V 7, V 0, V 3, V 4}
  have hV := octagon_convex hA
  have hB := boundaryBounds_of_min hA hmin
  have hOi : InPolygon V O := eightConfig_first_inPolygon hA hO hmin
  have hPi : InPolygon V P := eightConfig_second_inPolygon hA hP hmin
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
  have hn (i : Fin 8) (hi : i.val < 4) : sarea O P (V i) < 0 := by
    apply (lineWord_false (nonzero_line_at_contacts hpos i)).1
    rw [hline]
    exact (by decide : ∀ i : Fin 8, i.val < 4 → LineClass.sideFour.word i = false) i hi
  have hp (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea O P (V i) := by
    apply lineWord_true.1
    rw [hline]
    exact (by decide : ∀ i : Fin 8, 4 ≤ i.val → LineClass.sideFour.word i = true) i hi
  have nz {i j : Fin 8} (hij : i ≠ j) :
      sarea (V i) (V j) O ≠ 0 ∧ sarea (V i) (V j) P ≠ 0 := point_edge_ne_zero hmin hij
  obtain ⟨hOS, hPS⟩ := cap_contains_of_crossing_edges
    (S := S) (A := V 7) (B := V 0) (C := V 3) (D := V 4)
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S]) (hOi 7) (hPi 3)
    (hp 7 (by decide)) (hn 0 (by decide)) (hn 3 (by decide)) (hp 4 (by decide))
  have arcSide {i j : Fin 8} (hij : i < j) (hArc : j.val < 4 ∨ 4 ≤ i.val) :
      ∀ Y ∈ S, 0 ≤ sarea (V i) (V j) Y := by
    intro Y hY
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl | rfl <;>
      apply outside_arc_nonneg hV hij <;>
      rcases hArc with hArc | hArc <;>
      simp only [Fin.le_def, Fin.lt_def] at * <;> omega
  have change_lt (i j : Fin 8) (hi : i.val < 4) (hj : 4 ≤ j.val) :
      sarea (V i) (V j) P < sarea (V i) (V j) O := by
    have he := chord_change (V i) (V j) O P
    linarith only [he, hn i hi, hp j hj]
  have afp : sarea (V 0) (V 5) P < 0 := by
    by_contra! he
    exact not_two_on_corner_side_AF hA hmin hO.mem hP.mem
      (he.trans (change_lt 0 5 (by decide) (by decide)).le) he
  have chp : sarea (V 2) (V 7) P < 0 := by
    by_contra! he
    exact not_two_on_corner_side_rotated hA hmin hO.mem hP.mem 1
      (he.trans (change_lt 2 7 (by decide) (by decide)).le) he
  have beo : 0 < sarea (V 1) (V 4) O := by
    by_contra! he
    have hp' := ((change_lt 1 4 (by decide) (by decide)).trans_le he).le
    have hcap := not_two_on_corner_side_rotated hA hmin hO.mem hP.mem 2
    change (0 ≤ sarea (V 4) (V 1) O → 0 ≤ sarea (V 4) (V 1) P → False) at hcap
    rw [sarea_swap₁₂ (V 1) (V 4), sarea_swap₁₂ (V 1) (V 4)] at hcap
    exact hcap (neg_nonneg.mpr he) (neg_nonneg.mpr hp')
  have dgo : 0 < sarea (V 3) (V 6) O := by
    by_contra! he
    have hp' := ((change_lt 3 6 (by decide) (by decide)).trans_le he).le
    have hcap := not_two_on_corner_side_rotated hA hmin hO.mem hP.mem 3
    change (0 ≤ sarea (V 6) (V 3) O → 0 ≤ sarea (V 6) (V 3) P → False) at hcap
    rw [sarea_swap₁₂ (V 3) (V 6), sarea_swap₁₂ (V 3) (V 6)] at hcap
    exact hcap (neg_nonneg.mpr he) (neg_nonneg.mpr hp')
  have bgp : sarea (V 1) (V 6) P < 0 := by
    by_contra! he
    have hO' := he.trans (change_lt 1 6 (by decide) (by decide)).le
    exact not_two_in_same_side_cap hB hmin ⟨(hOi 0).le, hO', (hOi 6).le, (hOi 7).le⟩
      ⟨(hPi 0).le, he, (hPi 6).le, (hPi 7).le⟩
  have cfo : 0 < sarea (V 2) (V 5) O := by
    by_contra! he
    have hp' := ((change_lt 2 5 (by decide) (by decide)).trans_le he).le
    have hor {X : Point} (h : sarea (V 2) (V 5) X ≤ 0) : 0 ≤ sarea (V 5) (V 2) X := by
      rw [sarea_swap₁₂]; exact neg_nonneg.mpr h
    exact not_two_in_same_side_cap_rotated hA hmin 2
      ⟨(hOi 4).le, hor he, (hOi 2).le, (hOi 3).le⟩
      ⟨(hPi 4).le, hor hp', (hPi 2).le, (hPi 3).le⟩
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := hA
  exact ⟨fun i j hij h => positive_of_hull hOS (arcSide hij h) (nz hij.ne).1,
    fun i j hij h => positive_of_hull hPS (arcSide hij h) (nz hij.ne).2, change_lt,
    afp, chp, beo, dgo, bgp, cfo, sarea_AG_neg_of_AF_nonpos (hah.trans hh) hg hgf hP afp.le,
    sarea_CE_pos_of_BE_nonneg hbc hc (hd.trans hde) hO beo.le,
    sarea_BH_neg_of_BG_nonpos hb hg (ha.trans hah) hh hP bgp.le,
    sarea_DF_pos_of_CF_nonneg hc hd (hde.trans he) hf hO cfo.le⟩

end Heilbronn.Ten.EightBoundary
