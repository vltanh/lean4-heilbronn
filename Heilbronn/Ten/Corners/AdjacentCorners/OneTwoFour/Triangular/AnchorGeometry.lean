module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.FanGeometry

/-!
# Anchor signs and bounds for the cut along EC
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame}

theorem b_cap (M : Mesh F) : F.b ≤ 3539 / 20000 := by
  linarith only [(coordinates M).w_bounds.1]

theorem l_cap (M : Mesh F) : F.l < 19 / 40 := by
  have a := mul_le_mul_of_nonneg_right (b_cap M) (sub_nonneg.mpr F.left_lt.le)
  linarith only [F.bq_floor, a]

theorem e_b_formula (F : Frame) (U : Point) : sarea F.E F.B U =
    F.l * (U.1 - F.b) + F.b * U.2 := by
  unfold Frame.E Frame.B ptE ptB sarea
  ring

theorem e_c_formula (F : Frame) (U : Point) : sarea F.E F.C U =
    U.2 - F.l - (1 - F.l) * U.1 := by
  unfold Frame.E Frame.C ptE ptC sarea
  ring

theorem e_b_right (F : Frame) (i : Fin 4) : 0 < sarea F.E F.B (F.right i) := by
  rw [e_b_formula]
  exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (F.right_x i)))
    (mul_nonneg F.bottom_pos.le (F.right_mem i).2.2.1)

theorem e_b_central {U : Point} (h : InTriangle U F.D F.B F.C) (hU : U ∈ unitSquare) :
    0 < sarea F.E F.B U := by
  have hDB := h.1
  rw [d_b_formula] at hDB
  rw [e_b_formula]
  have a := mul_pos F.left_pos hDB
  have b := mul_nonneg (mul_nonneg (sub_nonneg.mpr F.left_lt.le) F.bottom_pos.le) hU.2.2.1
  linarith only [a, b]

theorem right_below_e_c (F : Frame) (i : Fin 4) : sarea F.E F.C (F.right i) < 0 := by
  have a := F.right_ccw i
  rw [F.right_area] at a
  have b := mul_nonneg F.bottom_pos.le (sub_nonneg.mpr (F.right_mem i).2.1)
  have h : 0 < (1 - F.b) * ((F.right i).1 - (F.right i).2) := by linarith only [a, b]
  have c := pos_of_mul_pos_right h (sub_nonneg.mpr F.bottom_lt.le)
  have d := mul_nonneg F.left_pos.le (sub_nonneg.mpr (F.right_mem i).2.1)
  rw [e_c_formula]
  linarith only [c, d]

theorem b_c_e_pos (F : Frame) : 0 < sarea F.B F.C F.E := by
  rw [sarea_swap₁₂ F.C F.B, F.right_area]
  unfold Frame.E ptE
  have a := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) F.left_pos.le
  linarith only [F.bottom_pos, a]

theorem b_r_central {U : Point} (h : InTriangle U F.D F.B F.C) : 0 < sarea F.B (R F) U := by
  apply positive_at_interior h
  · rw [sarea_cycle F.D F.B (R F)]
    exact d_b_right F 0
  · rw [sarea_self₁₃]
  · exact (outer_pos F).le

theorem r_c_central {U : Point} (h : InTriangle U F.D F.B F.C) : 0 < sarea (R F) F.C U := by
  apply positive_at_interior h
  · rw [← sarea_cycle (R F) F.C F.D, top_formula]
    exact sub_pos.mpr (below_top F 6 (F.right_mem 0).2.2.2)
  · rw [sarea_cycle F.B (R F) F.C]
    exact (outer_pos F).le
  · rw [sarea_self₂₃]

theorem right_complement (M : Mesh F) :
    (157 / 20 : ℝ) * σ ≤ (1 - F.b) * (1 - (Y F).2) := by
  have A := area_bounds M
  have X := A.capY
  rw [outer_formula, bottom_weighted] at X
  have g := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ)
  have v : 0 ≤ (R F).2 := (F.right_mem 0).2.2.1
  have r : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  have u := mul_nonneg v (sub_nonneg.mpr (show (Y F).1 ≤ 1 from (F.right_mem 2).2.1))
  have p := mul_le_mul_of_nonneg_right (show (R F).1 - F.b ≤ 1 - F.b by linarith only [r])
    (sub_nonneg.mpr (show (Y F).2 ≤ 1 from (F.right_mem 2).2.2.2))
  linarith only [X, g, u, p]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
