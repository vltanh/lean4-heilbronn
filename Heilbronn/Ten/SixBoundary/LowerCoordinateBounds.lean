module

public import Heilbronn.Ten.SixBoundary.SupportBounds
public import Heilbronn.Ten.SixBoundary.CoordinateBounds

/-!
# Coordinates in the lower support cells

The three signed clearances of a central point give its two strip
bounds. In cell I, the occupied lower ear gives the separate mixed
coordinate bounds.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

private theorem anchor_free_signed_ge
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (j k : Fin 10) (hjk : j ≠ k) (hj : j.val < 6) (hk : k.val < 6) (i : Fin 4)
    (hp : 0 < sarea (sixConfig a h b c e f X j) (sixConfig a h b c e f X k) (X i)) :
    93 / 1000 ≤ sarea (sixConfig a h b c e f X j) (sixConfig a h b c e f X k) (X i) := by
  have h := anchor_free_area_ge hmin j k hjk hj hk i
  rwa [abs_of_pos hp] at h

/-- The upper coordinate bounds and the two span inequalities for a central point. -/
theorem central_coordinate_constraints (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hi : InLowerSupportCell a h b c (X i) .II) :
    (X i).1 ≤ 1 - 2 * (93 / 1000) ∧ (X i).2 ≤ 1 - 2 * (93 / 1000) ∧
      (93 / 1000) * (c + b) ≤ h * (c - b) * (X i).1 ∧
      (93 / 1000) * (h + a) ≤ c * (h - a) * (X i).2 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  have hz₁ := anchor_free_signed_ge hmin 0 3 (by decide) (by decide) (by decide) i hi.2.2.1
  have hz₂ := anchor_free_signed_ge hmin 1 2 (by decide) (by decide) (by decide) i hi.1.1
  have hz₃ := anchor_free_signed_ge hmin 3 1 (by decide) (by decide) (by decide) i hi.1.2.2
  change 93 / 1000 ≤ sarea (0, a) (c, 0) (X i) at hz₁
  change 93 / 1000 ≤ sarea (0, h) (b, 0) (X i) at hz₂
  change 93 / 1000 ≤ sarea (c, 0) (0, h) (X i) at hz₃
  unfold sarea at hz₁ hz₂ hz₃
  have hx : 2 * (93 / 1000) ≤ (h - a) * (c - (X i).1) := by nlinarith only [hz₁, hz₃]
  have hy : 2 * (93 / 1000) ≤ (c - b) * (h - (X i).2) := by nlinarith only [hz₂, hz₃]
  have hx' : 0 ≤ c - (X i).1 :=
    (pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 2 * (93 / 1000)).trans_le hx)
      (sub_nonneg.mpr hah.le)).le
  have hy' : 0 ≤ h - (X i).2 :=
    (pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 2 * (93 / 1000)).trans_le hy)
      (sub_nonneg.mpr hbc.le)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hc, hx.trans
      (mul_le_mul_of_nonneg_right (show h - a ≤ 1 by linarith only [ha, hh]) hx')]
  · linarith only [hh, hy.trans
      (mul_le_mul_of_nonneg_right (show c - b ≤ 1 by linarith only [hb, hc]) hy')]
  · nlinarith only [mul_le_mul_of_nonneg_right hz₂ (hb.trans hbc).le,
      mul_le_mul_of_nonneg_right hz₃ hb.le]
  · nlinarith only [mul_le_mul_of_nonneg_right hz₁ (ha.trans hah).le,
      mul_le_mul_of_nonneg_right hz₃ ha.le]

private theorem central_lower_coordinate {u v w x z : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hvw : v < w) (hw : w ≤ 1) (hz : z ≤ 1)
    (hx : 0 ≤ x) (h : (93 / 1000) * (w + v) ≤ z * (w - v) * x) :
    (93 / 1000) * (1 + u) / (1 - u) ≤ x := by
  have hf : 0 < w - v := sub_pos.mpr hvw
  have hu1 : 0 < 1 - u := sub_pos.mpr (hv.trans_lt (hvw.trans_le hw))
  have hp : (93 / 1000) * (w + v) ≤ (w - v) * x := by
    have hs := mul_le_mul_of_nonneg_right hz (mul_nonneg hf.le hx)
    nlinarith only [h, hs]
  have hcomp : (1 + u) * (w - v) ≤ (1 - u) * (w + v) :=
    by nlinarith only [hv, mul_le_mul_of_nonneg_left hw hu]
  have hi : (w - v) * ((93 / 1000) * (1 + u)) ≤ (w - v) * ((1 - u) * x) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcomp (by norm_num : (0 : ℝ) ≤ 93 / 1000),
      mul_le_mul_of_nonneg_left hp hu1.le]
  apply (div_le_iff₀ hu1).mpr
  nlinarith only [le_of_mul_le_mul_left hi hf]

/-- Any lower floors on the anchor positions give corresponding strip floors
for a point in the middle support cell. -/
theorem central_coordinates_ge (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b)
    (i : Fin 4) (hX : InOpenSquare (X i)) (hi : InLowerSupportCell a h b c (X i) .II) :
    (93 / 1000) * (1 + b₀) / (1 - b₀) ≤ (X i).1 ∧
      (93 / 1000) * (1 + a₀) / (1 - a₀) ≤ (X i).2 := by
  obtain ⟨_, _, hx, hy⟩ := central_coordinate_constraints hA hmin i hi
  obtain ⟨_, hah, hh, _, hbc, hc, _, _, _, _⟩ := hA
  exact ⟨central_lower_coordinate hb₀ hb hbc hc.le hh.le hX.1.le hx,
    central_lower_coordinate ha₀ ha hah hh.le hc.le hX.2.2.1.le hy⟩

/-- The mixed lower ear supplies the horizontal gap and the two vertical
bounds for the point in cell I. -/
theorem mixed_coordinate_constraints (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hX : InOpenSquare (X i)) (hi : InLowerSupportCell a h b c (X i) .I) :
    (X i).1 ≤ b - 2 * (93 / 1000) ∧ 2 * (93 / 1000) ≤ (X i).2 ∧
      2 * (93 / 1000) ≤ b * (h - (X i).2) := by
  have hABC := (lower_ear_bounds hA hmin).1
  obtain ⟨ha, hah, hh, _, _, hc, _, _, _, _⟩ := hA
  have hAB := anchor_free_signed_ge hmin 0 2 (by decide) (by decide) (by decide) i hi.1.2.1
  have hBH := anchor_free_signed_ge hmin 2 1 (by decide) (by decide) (by decide) i hi.1.2.2
  have hHA := anchor_free_signed_ge hmin 1 0 (by decide) (by decide) (by decide) i hi.1.1
  have hAC := anchor_free_signed_ge hmin 0 3 (by decide) (by decide) (by decide) i hi.2.2.1
  change 93 / 1000 ≤ sarea (0, a) (b, 0) (X i) at hAB
  change 93 / 1000 ≤ sarea (b, 0) (0, h) (X i) at hBH
  change 93 / 1000 ≤ sarea (0, h) (0, a) (X i) at hHA
  change 93 / 1000 ≤ sarea (0, a) (c, 0) (X i) at hAC
  unfold sarea at hAB hBH hHA hAC
  have he : 2 * (93 / 1000) ≤ (h - a) * (b - (X i).1) := by nlinarith only [hAB, hBH]
  have hbx : 0 < b - (X i).1 :=
    pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 2 * (93 / 1000)).trans_le he)
      (sub_nonneg.mpr hah.le)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [he.trans (mul_le_mul_of_nonneg_right (show h - a ≤ 1 by linarith only [hh, ha])
      hbx.le)]
  · nlinarith only [hAC, hABC, mul_nonneg ha.le hbx.le,
      mul_le_mul_of_nonneg_right hc.le hX.2.2.1.le]
  · nlinarith only [hHA, hBH, mul_nonneg ha.le hX.1.le]

end

end Heilbronn.Ten.SixBoundary
