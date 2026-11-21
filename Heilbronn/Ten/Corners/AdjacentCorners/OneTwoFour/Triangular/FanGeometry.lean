module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.Coordinates

/-!
# The three fans with vertex D
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame}

/-- A strictly interior point inherits a line sign from one positive and two nonnegative vertices. -/
theorem positive_at_interior {A B C U V W : Point} (h : InTriangle U A B C)
    (hA : 0 < sarea V W A) (hB : 0 ≤ sarea V W B) (hC : 0 ≤ sarea V W C) :
    0 < sarea V W U := by
  have e : sarea A B C * sarea V W U =
      sarea B C U * sarea V W A + sarea C A U * sarea V W B + sarea A B U * sarea V W C := by
    unfold sarea
    ring
  apply pos_of_mul_pos_right ?_ (inTri_pos h).le
  rw [e]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h.2.1 hA)
    (mul_nonneg h.2.2.le hB)) (mul_nonneg h.1.le hC)

theorem top_formula (F : Frame) (U : Point) : sarea F.C F.D U = 1 - U.2 := by
  unfold Frame.C Frame.D ptC ptD sarea
  ring

theorem below_top (F : Frame) (i : Fin 10) (h : (F.vertices i).2 ≤ 1)
    (hC : (1 : Fin 10) ≠ i := by decide) (hD : (0 : Fin 10) ≠ i := by decide) :
    (F.vertices i).2 < 1 := by
  have e := F.nonzero 1 0 i (by decide) hD hC
  change sarea F.C F.D (F.vertices i) ≠ 0 at e
  rw [top_formula] at e
  exact h.lt_of_ne (fun eq => e (sub_eq_zero.mpr eq.symm))

theorem d_b_formula (F : Frame) (U : Point) : sarea F.D F.B U = U.1 - F.b * (1 - U.2) := by
  unfold Frame.D Frame.B ptD ptB sarea
  ring

theorem d_b_right (F : Frame) (i : Fin 4) : 0 < sarea F.D F.B (F.right i) := by
  have h := F.right_ccw i
  rw [F.right_area] at h
  rw [d_b_formula]
  linarith only [h, (F.right_mem i).2.2.1]

theorem d_y_x_pos (M : Mesh F) : 0 < sarea F.D (Y F) (X F) := by
  have a := (x_separates M).1
  have g := coordinates M
  have y := height_floor F g.x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
  have e : sarea F.D (Y F) (X F) =
      ((X F).1 - (Y F).1) * (1 - (Y F).2) + (Y F).1 * ((X F).2 - (Y F).2) := by
    unfold Frame.D ptD sarea; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr a) (by linarith only [g.y_height]))
    (mul_nonneg (F.right_mem 2).1 (by linarith only [y, g.y_height]))

theorem d_x_c_pos (F : Frame) : 0 < sarea F.D (X F) F.C := by
  rw [sarea_cycle F.C F.D (X F), top_formula]
  exact sub_pos.mpr (below_top F 7 (F.right_mem 1).2.2.2)

theorem d_y_c_pos (F : Frame) : 0 < sarea F.D (Y F) F.C := by
  rw [sarea_cycle F.C F.D (Y F), top_formula]
  exact sub_pos.mpr (below_top F 8 (F.right_mem 2).2.2.2)

theorem d_b_c_pos (F : Frame) : 0 < sarea F.D F.B F.C := by
  rw [d_b_formula]
  unfold Frame.C ptC
  norm_num

/-- The fan labels from lower left to upper right. -/
def FanCases (F : Frame) (U : Point) : Prop :=
  InTriangle U F.D F.B (Y F) ∨ InTriangle U F.D (Y F) (X F) ∨ InTriangle U F.D (X F) F.C

theorem fan_cases_of_edges {U : Point} (hDB : 0 < sarea F.D F.B U) (hBY : 0 < sarea F.B (Y F) U)
    (hYX : 0 < sarea (Y F) (X F) U) (hXC : 0 < sarea (X F) F.C U)
    (hCD : 0 < sarea F.C F.D U) (hDY : sarea F.D (Y F) U ≠ 0) (hDX : sarea F.D (X F) U ≠ 0) :
    FanCases F U := by
  rcases hDY.lt_or_gt with hlo | hhi
  · left
    exact ⟨hDB, hBY, by rw [sarea_swap₁₂]; exact neg_pos.mpr hlo⟩
  · right
    rcases hDX.lt_or_gt with hlo' | hhi'
    · exact Or.inl ⟨hhi, hYX, by rw [sarea_swap₁₂]; exact neg_pos.mpr hlo'⟩
    · exact Or.inr ⟨hhi', hXC, hCD⟩

theorem central_fan_cases (M : Mesh F) {U : Point} (h : InTriangle U F.D F.B F.C)
    (hDY : sarea F.D (Y F) U ≠ 0) (hDX : sarea F.D (X F) U ≠ 0) : FanCases F U := by
  obtain ⟨-, -, -, -, -, -, -, byx, -, -, -, -, cyx⟩ := mesh_ccw (outer_pos F) M
  have byD : 0 < sarea F.B (Y F) F.D := by rw [sarea_cycle F.D F.B (Y F)]; exact d_b_right F 2
  have byC : 0 < sarea F.B (Y F) F.C := by rw [sarea_cycle F.C F.B (Y F)]; exact F.right_ccw 2
  have yxD : 0 < sarea (Y F) (X F) F.D := by rw [sarea_cycle F.D (Y F) (X F)]; exact d_y_x_pos M
  have yxB : 0 < sarea (Y F) (X F) F.B := by rwa [sarea_cycle F.B (Y F) (X F)]
  have yxC : 0 < sarea (Y F) (X F) F.C := by rwa [sarea_cycle F.C (Y F) (X F)]
  have xcD : 0 < sarea (X F) F.C F.D := by rw [sarea_cycle F.D (X F) F.C]; exact d_x_c_pos F
  have xcB : 0 < sarea (X F) F.C F.B := by rw [← sarea_cycle (X F) F.C F.B]; exact F.right_ccw 1
  apply fan_cases_of_edges h.1 _ _ _ h.2.2 hDY hDX
  · exact positive_at_interior h byD (by rw [sarea_self₁₃]) byC.le
  · exact positive_at_interior h yxD yxB.le yxC.le
  · exact positive_at_interior h xcD xcB.le (by rw [sarea_self₂₃])

theorem z_fan_cases (M : Mesh F) : FanCases F (Z F) := by
  obtain ⟨-, -, -, -, -, -, yxz, -, -, -, -, -, -⟩ := mesh_ccw (outer_pos F) M
  apply fan_cases_of_edges (d_b_right F 3) (occupancies M).z_cb_y.2.1 yxz
    (occupancies M).z_cb_x.2.2
  · rw [top_formula]
    exact sub_pos.mpr (below_top F 9 (F.right_mem 3).2.2.2)
  · exact F.nonzero 0 8 9 (by decide) (by decide) (by decide)
  · exact F.nonzero 0 7 9 (by decide) (by decide) (by decide)

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
