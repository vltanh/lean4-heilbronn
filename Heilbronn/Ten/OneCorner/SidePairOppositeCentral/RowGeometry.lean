module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Box
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.UpperBounds
public import Heilbronn.Ten.Hulls.QuadrilateralSupport

/-! The actual area and occupancy inequalities used in the three printed rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Nine.OppositeCorners (abs_sarea_ge ge_of_abs_ge le_neg_of_abs_ge)
open Nine.QuadrilateralHull (ConvexQuad InQuad InClosedQuad quadArea)
open Cert Expr

local notation "s" => (93 / 1000 : ℝ)

theorem affine_nonnegative {x : ℕ → ℝ} {lowerPoint : Bool} (p : Placement lowerPoint x)
    (hx : Box lowerPoint x) (hQ : InnerAffine x) (i : ℕ) :
    0 ≤ (affineFactor lowerPoint i).eval (unitCoordinates lowerPoint x) := by
  unfold affineFactor
  by_cases hi : i < 28
  · simp only [hi, ite_true]
    split
    · simpa using sub_nonneg.mpr (hx (i / 2)).1
    · simpa using sub_nonneg.mpr (hx (i / 2)).2
  · simp only [hi, ite_false]
    have hD := p.anchors.2.1
    have hF := p.anchors.2.2.2.2.1
    obtain ⟨ha, hb, hc, hd⟩ := hQ
    have h2 : (2 : Expr).eval (unitCoordinates lowerPoint x) = 2 := by
      change ((2 : ℚ) : ℝ) = 2
      norm_num
    have h4 : (4 : Expr).eval (unitCoordinates lowerPoint x) = 4 := by
      change ((4 : ℚ) : ℝ) = 4
      norm_num
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rcases j with _ | _ | _ | _ | _ | _ | j
    · change 0 ≤ (coord lowerPoint 0 - coord lowerPoint 2).eval _
      simpa using sub_nonneg.mpr hD
    · change 0 ≤ (coord lowerPoint 1 - coord lowerPoint 3).eval _
      simpa using sub_nonneg.mpr hF
    · change 0 ≤ (4 * coord lowerPoint 10 - 2 * coord lowerPoint 1 - 1 - coord lowerPoint 8).eval _
      simp only [eval_minus, eval_times, eval_one, eval_coord, h2, h4]
      linarith only [ha]
    · change 0 ≤ (2 + coord lowerPoint 1 + coord lowerPoint 8 - 4 * coord lowerPoint 10).eval _
      simp only [eval_plus, eval_minus, eval_times, eval_coord, h2, h4]
      linarith only [hb]
    · change 0 ≤ (4 * coord lowerPoint 11 - coord lowerPoint 2 - coord lowerPoint 9).eval _
      simp only [eval_minus, eval_times, eval_coord, h4]
      linarith only [hc]
    · change 0 ≤ (2 * coord lowerPoint 2 + coord lowerPoint 9 - 4 * coord lowerPoint 11).eval _
      simp only [eval_plus, eval_minus, eval_times, eval_coord, h2, h4]
      linarith only [hd]
    · split
      all_goals first | omega | simp

theorem orientation_nonnegative {x : ℕ → ℝ} {lowerPoint : Bool} (p : Placement lowerPoint x)
    {a b c : Fin 10} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (positive : Bool)
    (h : if positive then 0 ≤ sarea (cloud x a) (cloud x b) (cloud x c)
      else sarea (cloud x a) (cloud x b) (cloud x c) ≤ 0) :
    0 ≤ (signedFactor lowerPoint positive a.val b.val c.val).eval (unitCoordinates lowerPoint x) := by
  have hAbs := abs_sarea_ge p.doubled a b c hab hbc hac
  cases positive
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hh := le_neg_of_abs_ge hAbs h
    simp [signedFactor, threshold]
    unfold cloud at hh
    linarith only [hh]
  · simp only [↓reduceIte] at h
    have hh := ge_of_abs_ge hAbs h
    simp [signedFactor, threshold]
    unfold cloud at hh
    linarith only [hh]

theorem occupied_triangle_cost {x : ℕ → ℝ} {lowerPoint : Bool} (p : Placement lowerPoint x)
    {a b c i : Fin 10} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hai : a ≠ i) (hbi : b ≠ i) (hci : c ≠ i)
    (hi : InTriangle (cloud x i) (cloud x a) (cloud x b) (cloud x c)) :
    3 * (93 / 1000) ≤ sarea (cloud x a) (cloud x b) (cloud x c) :=
  Nine.OppositeCorners.three_le_of_inTriangle hi
    (abs_sarea_ge p.doubled a b i hab hbi hai) (abs_sarea_ge p.doubled b c i hbc hci hbi)
    (abs_sarea_ge p.doubled c a i hac.symm hai hci)

theorem pair_triangle_cost {A B C X Y : Point}
    (hx : InTriangle X A B C) (hy : InTriangle Y A B C)
    (hm : 93 / 2000 ≤ minTriangleArea ![A, B, C, X, Y]) :
    347 / 500 < sarea A B C := by
  have hroot : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hcost := two_ccw (by norm_num : (0 : ℝ) < 93 / 2000) hx hy hm
  linarith only [hroot, hcost]

theorem one_quad_cost {A B C D X : Point} (hx : InQuad X A B C D)
    (hm : (93 / 1000 : ℝ) / 2 ≤ minTriangleArea ![A, B, C, D, X]) :
    449 / 1000 ≤ sarea A B C + sarea A C D := by
  have h := QuadrilateralOccupancy.oneInteriorPoint (by norm_num) hx hm
  have hsqrt : (707 / 500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold quadArea at h
  linarith only [h, hsqrt]

theorem two_quad_cost {A B C D X Y : Point} (hq : ConvexQuad A B C D)
    (hx : InQuad X A B C D) (hy : InQuad Y A B C D)
    (hm : (93 / 1000 : ℝ) / 2 ≤ minTriangleArea ![A, B, C, D, X, Y]) :
    8 * (93 / 1000) ≤ sarea A B C + sarea A C D := by
  have h := QuadrilateralOccupancy.twoInteriorPoints hq
    ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
    ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩ hm
  unfold quadArea at h
  linarith only [h]

theorem support_from_upperX {A B C D : Point} {cost upper : ℝ}
    (hy : 0 ≤ sarea A B D) (hx : sarea A B C ≤ upper)
    (hc : cost * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D) :
    0 ≤ upper * sarea A B D - cost * (sarea A B D - sarea A C D) :=
  sub_nonneg.mpr (hc.trans (mul_le_mul_of_nonneg_right hx hy))

theorem support_from_upperY {A B C D : Point} {cost upper : ℝ}
    (hx : 0 ≤ sarea A B C) (hy : sarea A B D ≤ upper)
    (hc : cost * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D) :
    0 ≤ upper * sarea A B C - cost * (sarea A B D - sarea A C D) := by
  simpa only [mul_comm upper] using sub_nonneg.mpr (hc.trans (mul_le_mul_of_nonneg_left hy hx))

theorem Placement.right_caps_factors {x : ℕ → ℝ} {lowerPoint : Bool} (p : Placement lowerPoint x)
    {i : Fin 10} (hi : 5 ≤ i.val)
    (hI : InCell (x 0) (x 1) (x 2) (x 3) (cloud x i) .right) :
    s ≤ (cloud x i).1 - x 1 ∧ s ≤ x 2 - (cloud x i).2 := by
  have n₂ : (2 : Fin 10) ≠ i := by rintro rfl; omega
  have n₃ : (3 : Fin 10) ≠ i := by rintro rfl; omega
  have ha := le_neg_of_abs_ge (abs_sarea_ge p.doubled 2 3 i (by decide) n₃ n₂) hI.le
  have hX := p.inSquare i
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := p.anchors
  let Q := cloud x i
  change sarea (x 1, 0) (1, x 2) Q ≤ -s at ha
  unfold sarea at ha
  have hx : 0 ≤ Q.1 - x 1 := by
    apply nonneg_of_mul_nonneg_right _ hd
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hc.le) hX.2.2.1]
  have hy : 0 ≤ x 2 - Q.2 := (right_point_coordinates p.anchors hX hI).1.le |> sub_nonneg.mpr
  refine ⟨?_, ?_⟩
  · nlinarith only [ha, mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) hx,
      mul_nonneg (sub_nonneg.mpr hc.le) hX.2.2.1]
  · nlinarith only [ha, mul_nonneg hd.le (sub_nonneg.mpr hX.2.1), mul_nonneg (hf.le.trans hfc) hy]

theorem Placement.left_cap_factors {x : ℕ → ℝ} {lowerPoint : Bool} (p : Placement lowerPoint x) :
    s ≤ x 3 - x 12 ∧ s ≤ x 13 - x 0 := by
  have ha := le_neg_of_abs_ge (abs_sarea_ge p.doubled 4 1 9) p.rCell.le
  have hX := p.inSquare 9
  have hr0 : 0 ≤ x 12 := hX.1
  have ht1 : x 13 ≤ 1 := hX.2.2.2
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := p.anchors
  change sarea (x 3, 1) (0, x 0) (x 12, x 13) ≤ -s at ha
  simp only [sarea] at ha
  have hx : 0 ≤ x 3 - x 12 := by
    have h := (right_point_coordinates (anchors_transpose p.anchors) (unitSquare_transpose hX)
      (inCell_transpose p.rCell)).1
    exact sub_nonneg.mpr h.le
  have hy : 0 ≤ x 13 - x 0 := by
    apply nonneg_of_mul_nonneg_right _ hf
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hh.le) hr0]
  refine ⟨?_, ?_⟩
  · nlinarith only [ha, mul_nonneg (hd.le.trans hdh) hx,
      mul_nonneg hf.le (sub_nonneg.mpr ht1)]
  · nlinarith only [ha, mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) hy,
      mul_nonneg (sub_nonneg.mpr hh.le) hr0]

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
