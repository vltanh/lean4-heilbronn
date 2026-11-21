module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Setup

/-!
# Left hull and common cuts in the adjacent-corner frame
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

variable (F : Frame)

theorem P_square : F.P ∈ unitSquare := F.square 4

theorem X_square : F.X ∈ unitSquare := F.square 5

theorem Y_square : F.Y ∈ unitSquare := F.square 6

theorem Z_square : F.Z ∈ unitSquare := F.square 7

theorem P_below_DB : F.P.1 < F.b * (1 - F.P.2) := by
  have e : sarea ptD F.B F.P = F.P.1 - F.b * (1 - F.P.2) := by unfold B ptD ptB sarea; ring
  have h := F.left
  change sarea ptD F.B F.P < 0 at h
  linarith only [e, h]

theorem P_height_lt : F.P.2 < 1 := by
  by_contra! h
  linarith only [F.P_below_DB, F.P_square.1,
    mul_nonpos_of_nonneg_of_nonpos F.bottom_pos.le (sub_nonpos.mpr h)]

theorem P_horizontal_lt : F.P.1 < F.b := by
  linarith only [F.P_below_DB, mul_nonneg F.bottom_pos.le F.P_square.2.2.1]

theorem dEP : 0 < sarea ptD F.E F.P := by
  have h := F.nonzero 0 2 4 (by decide) (by decide) (by decide)
  change sarea ptD F.E F.P ≠ 0 at h
  apply lt_of_le_of_ne _ h.symm
  rw [show sarea ptD F.E F.P = (1 - F.l) * F.P.1 by unfold ptD E ptE sarea; ring]
  exact mul_nonneg (sub_nonneg.mpr F.left_lt.le) F.P_square.1

theorem dPC : 0 < sarea ptD F.P ptC := by
  rw [show sarea ptD F.P ptC = 1 - F.P.2 by unfold ptD ptC sarea; ring]
  exact sub_pos.mpr F.P_height_lt

theorem bCP : 0 < sarea F.B ptC F.P := by
  rw [show sarea F.B ptC F.P = F.b - F.P.1 + (1 - F.b) * F.P.2 by unfold B ptB ptC sarea; ring]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr F.P_horizontal_lt)
    (mul_nonneg (by linarith only [F.bottom_half]) F.P_square.2.2.1)

theorem left_shape : InTriangle F.P ptD F.E F.B ∨ Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B := by
  have n := F.nonzero 2 3 4 (by decide) (by decide) (by decide)
  change sarea F.E F.B F.P ≠ 0 at n
  have db : 0 < sarea ptD F.P F.B := by rw [sarea_swap₂₃]; exact neg_pos.mpr F.left
  rcases n.lt_or_gt with h | h
  · right
    refine ⟨F.dEP, ?_, ?_, ?_⟩
    · rw [sarea_swap₂₃]; exact neg_pos.mpr h
    · rw [sarea_cycle ptD F.P F.B]; exact db
    · rw [sarea_cycle F.E F.B ptD, sarea_cycle ptD F.E F.B]
      rw [show sarea ptD F.E F.B = F.b * (1 - F.l) by unfold ptD E B ptE ptB sarea; ring]
      exact mul_pos F.bottom_pos (sub_pos.mpr F.left_lt)
  · exact Or.inl ⟨F.dEP, h, by rw [sarea_cycle F.P F.B ptD, sarea_cycle ptD F.P F.B]; exact db⟩

theorem central_cut {X : Point} (h : IsCentral F.b X) :
    (0 < sarea F.E ptC X → InTriangle X ptD F.E ptC) ∧
      (sarea F.E ptC X < 0 → InTriangle X F.E F.B ptC) := by
  apply central_cut_gen F.bottom_pos (sub_pos.mpr F.left_lt) _ h
  exact add_pos_of_pos_of_nonneg F.bottom_pos (mul_nonneg F.left_pos.le (by linarith only [F.bottom_half]))

theorem dP_central {X : Point} (h : IsCentral F.b X) : 0 < sarea ptD F.P X := by
  have e₁ : sarea ptD F.B X = X.1 - F.b * (1 - X.2) := by unfold ptD B ptB sarea; ring
  have e₂ : sarea ptC ptD X = 1 - X.2 := by unfold ptD ptC sarea; ring
  have e₃ : sarea ptD F.P X = (1 - F.P.2) * X.1 - F.P.1 * (1 - X.2) := by unfold ptD sarea; ring
  have hx := h.1
  have hy := h.2.2
  change 0 < sarea ptD F.B X at hx
  rw [e₁] at hx
  rw [e₂] at hy
  have lhs := mul_pos (sub_pos.mpr F.P_height_lt) hx
  have rhs := mul_pos hy (sub_pos.mpr F.P_below_DB)
  linarith only [e₃, lhs, rhs]

theorem central_positive_EC_from_ray {T U : Point} (ht : T ∈ unitSquare) (hu : U ∈ unitSquare)
    (hr : 0 < sarea ptC T U) (he : 0 < sarea F.E ptC U) : 0 < sarea F.E ptC T := by
  have e : (1 - U.1) * sarea F.E ptC T - (1 - T.1) * sarea F.E ptC U = sarea ptC T U := by
    unfold E ptC ptE sarea
    ring
  by_contra! hn
  linarith only [e, hr, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2.1) hn,
    mul_nonneg (sub_nonneg.mpr ht.2.1) he.le]

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame
