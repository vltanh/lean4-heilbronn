module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Occupancy

/-!
# Rational bounds for the nine central-point boxes
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete.Witness

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

variable {Q : Fin 10 → Point} (W : Witness Q)

theorem central_box :
    (3 / 25 : ℝ) ≤ W.Y.1 ∧ W.Y.1 ≤ 857 / 1000 ∧
      (93 / 500 : ℝ) ≤ W.Y.2 ∧ W.Y.2 ≤ 907 / 1000 := by
  have hDB := W.triangle_floor 0 2 8 (by rw [W.v0, W.v2]; exact W.signs.inside.1)
  have hBC := W.triangle_floor 2 5 8 (by rw [W.v2, W.v5]; exact W.signs.inside.2.1)
  rw [W.v0, W.v2, W.v8, show sarea ptD W.B W.Y = W.Y.1 - W.b * (1 - W.Y.2) by
    unfold B ptB ptD sarea; ring] at hDB
  rw [W.v2, W.v5, W.v8, show sarea W.B ptC W.Y = (1 - W.b) * W.Y.2 - W.Y.1 + W.b by
    unfold B ptB ptC sarea; ring] at hBC
  have hY := W.top_clearance
  have ht : (93 / 1000 : ℝ) ≤ 1 - W.Y.2 := hY
  have a := mul_le_mul W.box.bottom.1 ht (by norm_num) W.config.bottom_pos.le
  have b := mul_le_mul_of_nonneg_left (show W.Y.2 ≤ (907 / 1000 : ℝ) by linarith only [hY])
    (show 0 ≤ 1 - W.b by linarith only [W.box.bottom.2])
  exact ⟨by linarith only [a, hDB], by linarith only [b, hBC, W.box.bottom.2],
    by linarith only [hDB, hBC], by linarith only [hY]⟩

theorem central_x_lower (h : sarea W.E W.P W.Y < 0) : (297 / 1000 : ℝ) ≤ W.Y.1 := by
  have hf := W.floor_DEY h
  rw [show sarea ptD W.E W.Y = (1 - W.l) * W.Y.1 by unfold E ptE ptD sarea; ring] at hf
  have hY : W.Y ∈ unitSquare := W.config.square W.y
  have hq := mul_le_mul_of_nonneg_right (show 1 - W.l ≤ (938 / 1000 : ℝ) by linarith only [W.box.left.1])
    hY.1
  linarith only [hf, hq]

theorem central_x_upper (h : 0 < sarea W.F W.X W.Y) : W.Y.1 ≤ 667 / 1000 := by
  have hf := W.floor_CFY h
  rw [show -sarea ptC W.F W.Y = (1 - W.F.2) * (1 - W.Y.1) - (1 - W.F.1) * (1 - W.Y.2) by
    unfold ptC sarea; ring] at hf
  have hY : W.Y ∈ unitSquare := W.config.square W.y
  have h₁ := mul_nonneg (sub_nonneg.mpr W.box.f_x.2) (sub_nonneg.mpr hY.2.2.2)
  have h₂ := mul_le_mul_of_nonneg_right (show 1 - W.F.2 ≤ (836 / 1000 : ℝ) by linarith only [W.box.f_y.1])
    (sub_nonneg.mpr hY.2.1)
  linarith only [hf, h₁, h₂]

private theorem lower_left_coord {A B C Z : Point} {q : ℝ} (hi : InTriangle Z A B C)
    (ha : q ≤ A.1) (hb : q ≤ B.1) (hc : q < C.1) : q < Z.1 := by
  let U : Point := (q, 1)
  let V : Point := (q, 0)
  have e (T : Point) : sarea U V T = T.1 - q := by unfold U V sarea; ring
  have h := line_positive (U := U) (V := V) hi
    (by rw [e]; exact sub_nonneg.mpr ha) (by rw [e]; exact sub_nonneg.mpr hb)
    (by rw [e]; exact sub_pos.mpr hc)
  rwa [e, sub_pos] at h

private theorem upper_left_coord {A B C Z : Point} {q : ℝ} (hi : InTriangle Z A B C)
    (ha : A.1 ≤ q) (hb : B.1 ≤ q) (hc : C.1 < q) : Z.1 < q := by
  let U : Point := (q, 0)
  let V : Point := (q, 1)
  have e (T : Point) : sarea U V T = q - T.1 := by unfold U V sarea; ring
  have h := line_positive (U := U) (V := V) hi
    (by rw [e]; exact sub_nonneg.mpr ha) (by rw [e]; exact sub_nonneg.mpr hb)
    (by rw [e]; exact sub_pos.mpr hc)
  rwa [e, sub_pos] at h

theorem bottom_height_upper (hg : InRegion W.B W.P W.X W.Y .bottom) : W.Y.2 ≤ 593 / 1000 := by
  have hxy := W.triangle_floor 7 6 8 hg.2.1
  change σ ≤ sarea W.X W.P W.Y at hxy
  have h₁ : W.P.1 < W.B.1 := by
    change W.P.1 < W.b
    linarith only [W.box.p_x.2, W.box.bottom.1]
  have h₂ : W.B.1 < W.X.1 := right_horizontal W.config W.x
  have hleft := lower_left_coord (inTri_rot hg) (h₁.trans h₂).le le_rfl h₁
  have hright := upper_left_coord hg h₂.le le_rfl (h₁.trans h₂)
  have e : sarea W.X W.P W.Y = (W.X.1 - W.P.1) * ((71 / 100 : ℝ) - W.Y.2) -
      (W.X.1 - W.Y.1) * ((71 / 100 : ℝ) - W.P.2) -
      (W.Y.1 - W.P.1) * ((71 / 100 : ℝ) - W.X.2) := by unfold sarea; ring
  rw [e] at hxy
  have a := mul_nonneg (sub_nonneg.mpr hright.le) (show 0 ≤ (71 / 100 : ℝ) - W.P.2 by linarith only [W.box.p_y.2])
  have b := mul_nonneg (sub_nonneg.mpr hleft.le) (sub_nonneg.mpr W.box.x_y.2)
  have ht : 0 ≤ (71 / 100 : ℝ) - W.Y.2 := by
    by_contra! hn
    linarith only [hxy, a, b, mul_neg_of_pos_of_neg (sub_pos.mpr (h₁.trans h₂)) hn]
  have c := mul_le_mul_of_nonneg_right (show W.X.1 - W.P.1 ≤ (79 / 100 : ℝ) by
    linarith only [W.box.x_x.2, W.box.p_x.1]) ht
  linarith only [hxy, a, b, c]

theorem left_height_lower (hg : InRegion W.B W.P W.X W.Y .left)
    (h : sarea W.E W.P W.Y < 0) : (91 / 250 : ℝ) ≤ W.Y.2 := by
  have hxy := W.triangle_floor 6 7 8 hg.2.1
  change σ ≤ sarea W.P W.X W.Y at hxy
  have hPX : W.P.1 < W.X.1 := by linarith only [W.box.p_x.2, W.box.x_x.1]
  have hleft : W.P.1 ≤ W.Y.1 := by linarith only [W.box.p_x.2, W.central_x_lower h]
  have hright : W.Y.1 < W.X.1 :=
    upper_left_coord (inTri_rot hg) hPX.le le_rfl (by
      change 0 < W.X.1
      linarith only [W.box.x_x.1])
  have e : sarea W.P W.X W.Y = (W.X.1 - W.P.1) * (W.Y.2 - (247 / 1000 : ℝ)) -
      (W.X.1 - W.Y.1) * (W.P.2 - (247 / 1000 : ℝ)) -
      (W.Y.1 - W.P.1) * (W.X.2 - (247 / 1000 : ℝ)) := by unfold sarea; ring
  rw [e] at hxy
  have a := mul_nonneg (sub_nonneg.mpr hright.le) (sub_nonneg.mpr W.box.p_y.1)
  have b := mul_nonneg (sub_nonneg.mpr hleft) (show 0 ≤ W.X.2 - (247 / 1000 : ℝ) by linarith only [W.placement.height])
  have ht : 0 ≤ W.Y.2 - (247 / 1000 : ℝ) := by
    by_contra! hn
    linarith only [hxy, a, b, mul_neg_of_pos_of_neg (sub_pos.mpr hPX) hn]
  have c := mul_le_mul_of_nonneg_right (show W.X.1 - W.P.1 ≤ (79 / 100 : ℝ) by
    linarith only [W.box.x_x.2, W.box.p_x.1]) ht
  linarith only [hxy, a, b, c]

theorem top_region_gap (hg : InRegion W.B W.P W.X W.Y .top) : 2 * σ ≤ W.Y.2 - W.X.2 := by
  have hDX := W.triangle_floor 0 7 8 (by rw [W.v0]; exact hg.1)
  have hXC := W.triangle_floor 7 5 8 (by rw [W.v5]; exact hg.2.1)
  rw [W.v0, W.v7, W.v8] at hDX
  rw [W.v5, W.v7, W.v8] at hXC
  have e : sarea ptD W.X W.Y + sarea W.X ptC W.Y = W.Y.2 - W.X.2 := by unfold ptD ptC sarea; ring
  linarith only [hDX, hXC, e]

theorem top_height_lower (hg : InRegion W.B W.P W.X W.Y .top) : (67 / 125 : ℝ) ≤ W.Y.2 := by
  linarith only [W.top_region_gap hg, W.placement.height]

theorem EC_height_lower (h : 0 < sarea W.E ptC W.Y) (hp : sarea W.E W.P W.Y < 0) :
    (433 / 1000 : ℝ) ≤ W.Y.2 := by
  have hf := W.triangle_floor 1 5 8 (by rw [W.v1, W.v5]; exact h)
  rw [W.v1, W.v5, W.v8, show sarea W.E ptC W.Y = W.Y.2 - W.Y.1 - W.l * (1 - W.Y.1) by
    unfold E ptE ptC sarea; ring] at hf
  have hY : W.Y ∈ unitSquare := W.config.square W.y
  have ht := mul_le_mul_of_nonneg_right W.box.left.1 (sub_nonneg.mpr hY.2.1)
  linarith only [hf, ht, W.central_x_lower hp]

theorem EC_height_upper {c : ℝ} (h : sarea W.E ptC W.Y < 0) (hc : W.Y.1 ≤ c) :
    W.Y.2 ≤ c + (315 / 1000 : ℝ) * (1 - c) - σ := by
  have hf := W.triangle_floor 5 1 8 (by rw [W.v1, W.v5, sarea_swap₁₂]; exact neg_pos.mpr h)
  rw [W.v1, W.v5, W.v8, sarea_swap₁₂, show sarea W.E ptC W.Y = W.Y.2 - W.Y.1 - W.l * (1 - W.Y.1) by
    unfold E ptE ptC sarea; ring] at hf
  have ht := mul_le_mul_of_nonneg_right W.box.left.2 (sub_nonneg.mpr (show W.Y.1 ≤ 1 from (W.config.square W.y).2.1))
  linarith only [hf, ht, hc]

theorem DF_height_upper (h : sarea ptD W.F W.Y < 0) (hp : sarea W.E W.P W.Y < 0) :
    W.Y.2 ≤ 79 / 100 := by
  have hf := W.triangle_floor 4 0 8 (by rw [W.v0, sarea_swap₁₂]; exact neg_pos.mpr h)
  rw [W.v0, W.v4, W.v8, sarea_swap₁₂, show sarea ptD W.F W.Y = W.F.1 * (W.Y.2 - 1) + (1 - W.F.2) * W.Y.1 by
    unfold ptD sarea; ring] at hf
  have ht := mul_le_mul (show (396 / 1000 : ℝ) ≤ 1 - W.F.2 by linarith only [W.box.f_y.2])
    (W.central_x_lower hp) (by norm_num) (by linarith only [W.box.f_y.2])
  have hy := mul_le_mul_of_nonneg_right W.box.f_x.2 (sub_nonneg.mpr (show W.Y.2 ≤ 1 from (W.config.square W.y).2.2.2))
  linarith only [hf, ht, hy]

theorem F_height_upper_of_EC (h : sarea W.E ptC W.Y < 0) :
    W.F.2 ≤ 6143 / 20000 := by
  have hf := W.floor_EFC h
  have e : sarea W.E W.F ptC = 1 - W.F.2 - (1 - W.F.1) * (1 - W.l) := by
    unfold E ptE ptC sarea; ring
  linarith only [hf, e, mul_nonneg (sub_nonneg.mpr W.box.f_x.2) (sub_nonneg.mpr W.config.left_lt.le)]

theorem F_height_upper_of_DF (h : 0 < sarea ptD W.F W.Y) :
    W.F.2 ≤ 6143 / 20000 := by
  have hf := W.floor_DFC h
  have e : sarea ptD W.F ptC = 1 - W.F.2 := by unfold ptD ptC sarea; ring
  linarith only [hf, e]

theorem EX_box (hD : sarea ptD W.X W.Y < 0) (hE : 0 < sarea W.E W.X W.Y) :
    W.l ≤ 221 / 1000 ∧ (369 / 500 : ℝ) ≤ W.X.1 := by
  have hf := W.floor_DEX hD hE
  rw [show sarea ptD W.E W.X = (1 - W.l) * W.X.1 by unfold E ptE ptD sarea; ring] at hf
  have hl := mul_le_mul_of_nonneg_left W.box.x_x.2 (sub_nonneg.mpr W.config.left_lt.le)
  have hu := mul_le_mul_of_nonneg_right (show 1 - W.l ≤ (938 / 1000 : ℝ) by linarith only [W.box.left.1])
    (show 0 ≤ W.X.1 from (W.config.square (W.r W.x)).1)
  exact ⟨by linarith only [hf, hl], by linarith only [hf, hu]⟩

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete.Witness
