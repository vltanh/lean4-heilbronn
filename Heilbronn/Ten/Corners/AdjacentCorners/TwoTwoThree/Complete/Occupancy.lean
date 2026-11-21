module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Witness

/-!
# Conditional occupied areas in the central-point argument
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete.Witness

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

variable {Q : Fin 10 → Point} (W : Witness Q)

theorem E_C_P : 0 < sarea W.E ptC W.P :=
  lt_of_lt_of_le (by norm_num) (left_above_CE W.config W.support)

theorem E_C_X : sarea W.E ptC W.X < 0 :=
  right_below_CE W.config W.x

theorem P_in_DEC : InTriangle W.P ptD W.E ptC := by
  refine ⟨(left_is_triangle W.config).1, W.E_C_P, ?_⟩
  rw [show sarea ptC ptD W.P = 1 - W.P.2 by unfold ptC ptD sarea; ring]
  linarith only [W.box.p_y.2]

theorem E_P_Y_positive_to_E_C_Y (h : 0 < sarea W.E W.P W.Y) : 0 < sarea W.E ptC W.Y :=
  central_above_EC_of_EP W.config W.support h

theorem E_C_Y_positive_to_E_X_Y (h : 0 < sarea W.E ptC W.Y) : 0 < sarea W.E W.X W.Y :=
  central_above_EX_of_EC W.config h

theorem floor_DEC (h : 0 < sarea W.E ptC W.Y) :
    (149 / 20 : ℝ) * σ ≤ sarea ptD W.E ptC := by
  have h₁ : InTriangle W.P (W.vertex 0) (W.vertex 1) (W.vertex 5) := by
    rw [W.v0, W.v1, W.v5]
    exact W.P_in_DEC
  have h₂ : InTriangle W.Y (W.vertex 0) (W.vertex 1) (W.vertex 5) := by
    rw [W.v0, W.v1, W.v5]
    exact ⟨W.signs.de, h, W.signs.inside.2.2⟩
  have hs := W.floor_two 0 1 5 6 h₁ h₂ (central_ne W.config W.central).2.2.2.2.1
  rwa [W.v0, W.v1, W.v5] at hs

theorem floor_DFC (h : 0 < sarea ptD W.F W.Y) :
    (149 / 20 : ℝ) * σ ≤ sarea ptD W.F ptC := by
  have h₁ : InTriangle W.X (W.vertex 0) (W.vertex 4) (W.vertex 5) := by
    rw [W.v0, W.v5]; exact W.placement.x_in_DFC
  have h₂ : InTriangle W.Y (W.vertex 0) (W.vertex 4) (W.vertex 5) := by
    rw [W.v0, W.v5]; exact ⟨h, W.signs.fc, W.signs.inside.2.2⟩
  have hs := W.floor_two 0 4 5 7 h₁ h₂ ((central_ne W.config W.central).2.2.2.2.2 W.x)
  rwa [W.v0, W.v5] at hs

theorem floor_DEX (hD : sarea ptD W.X W.Y < 0) (hE : 0 < sarea W.E W.X W.Y) :
    (149 / 20 : ℝ) * σ ≤ sarea ptD W.E W.X := by
  have h₁ : InTriangle W.P (W.vertex 0) (W.vertex 1) (W.vertex 7) := by
    rw [W.v0, W.v1]; exact left_inside_DEX W.config W.support
  have h₂ : InTriangle W.Y (W.vertex 0) (W.vertex 1) (W.vertex 7) := by
    rw [W.v0, W.v1]
    exact ⟨W.signs.de, hE, by rw [sarea_swap₁₂]; exact neg_pos.mpr hD⟩
  have hs := W.floor_two 0 1 7 6 h₁ h₂ ((central_ne W.config W.central).2.2.2.2.1)
  rwa [W.v0, W.v1] at hs

theorem floor_EFC (h : sarea W.E ptC W.Y < 0) :
    (149 / 20 : ℝ) * σ ≤ sarea W.E W.F ptC := by
  have h₁ : InTriangle W.X (W.vertex 1) (W.vertex 4) (W.vertex 5) := by
    rw [W.v1, W.v5]
    exact ⟨lt_of_lt_of_le (by norm_num) W.placement.efx, W.placement.x_in_DFC.2.1,
      by rw [sarea_swap₁₂]; exact neg_pos.mpr W.E_C_X⟩
  have h₂ : InTriangle W.Y (W.vertex 1) (W.vertex 4) (W.vertex 5) := by
    rw [W.v1, W.v5]
    exact ⟨W.signs.ef, W.signs.fc, by rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩
  have hs := W.floor_two 1 4 5 7 h₁ h₂ ((central_ne W.config W.central).2.2.2.2.2 W.x)
  rwa [W.v1, W.v5] at hs

theorem floor_DEY (h : sarea W.E W.P W.Y < 0) :
    3 * σ ≤ sarea ptD W.E W.Y := by
  have hi : InTriangle W.P (W.vertex 0) (W.vertex 1) (W.vertex 8) := by
    rw [W.v0, W.v1, W.v8]
    refine ⟨(left_is_triangle W.config).1, ?_, ?_⟩
    · rw [sarea_swap₂₃]; exact neg_pos.mpr h
    · rw [sarea_cycle W.P W.Y ptD, sarea_cycle ptD W.P W.Y]; exact W.signs.dp
  have h₁ := W.floor_three 0 1 8 6 hi
  rwa [W.v0, W.v1] at h₁

theorem floor_CFY (h : 0 < sarea W.F W.X W.Y) :
    3 * σ ≤ -sarea ptC W.F W.Y := by
  have hi : InTriangle W.X (W.vertex 5) (W.vertex 8) (W.vertex 4) := by
    rw [W.v5, W.v8, W.v4]
    refine ⟨?_, ?_, W.placement.x_in_DFC.2.1⟩
    · rw [sarea_swap₂₃]; exact neg_pos.mpr W.signs.cx
    · rw [sarea_cycle W.X W.Y W.F, sarea_cycle W.F W.X W.Y]; exact h
  have hs := W.floor_three 5 8 4 7 hi
  rwa [W.v5, sarea_swap₂₃] at hs

theorem floor_CHY (h : 0 < sarea W.H W.X W.Y) :
    3 * σ ≤ -sarea ptC W.H W.Y := by
  have hi : InTriangle W.X (W.vertex 5) (W.vertex 8) (W.vertex 3) := by
    rw [W.v5, W.v8, W.v3]
    refine ⟨?_, ?_, W.placement.x_in_DHC.2.1⟩
    · rw [sarea_swap₂₃]; exact neg_pos.mpr W.signs.cx
    · rw [sarea_cycle W.X W.Y W.H, sarea_cycle W.H W.X W.Y]; exact h
  have hs := W.floor_three 5 8 3 7 hi
  rwa [W.v5, sarea_swap₂₃] at hs

theorem floor_FPX (hg : InRegion W.B W.P W.X W.Y .bottom)
    (h : 0 < sarea W.F W.X W.Y) : 3 * σ ≤ -sarea W.F W.P W.X := by
  have hi : InTriangle W.Y (W.vertex 4) (W.vertex 7) (W.vertex 6) := by
    refine ⟨h, hg.2.1, ?_⟩
    rw [sarea_swap₁₂]
    exact neg_pos.mpr W.signs.fp
  have hs := W.floor_three 4 7 6 8 hi
  rwa [sarea_swap₂₃] at hs

theorem C_P_Y_in_bottom (hg : InRegion W.B W.P W.X W.Y .bottom) : 0 < sarea ptC W.P W.Y := by
  have cp := (fixed_line_signs W.config W.support).2.1
  have e : sarea ptC W.P W.B = W.b - W.P.1 + (1 - W.b) * W.P.2 := by
    unfold B ptB ptC sarea
    ring
  have hb : 0 ≤ sarea ptC W.P W.B := by
    rw [e]
    have l := left_coordinates W.config
    have y := (W.config.square W.p).2.2.1
    change W.P.1 < W.b * (1 - W.P.2) at l
    change 0 ≤ W.P.2 at y
    linarith only [l, y]
  exact line_positive (inTri_rot (inTri_rot hg)) (sarea_self₂₃ _ _).ge hb cp

theorem P_X_Y_in_top (hg : InRegion W.B W.P W.X W.Y .top) : 0 < sarea W.P W.X W.Y := by
  have h := fixed_line_signs W.config W.support
  refine line_positive hg ?_ (sarea_self₂₃ _ _).ge ?_
  · rw [sarea_cycle ptD W.P W.X]; exact h.1.le
  · rw [sarea_cycle ptC W.P W.X]; exact h.2.1

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete.Witness
