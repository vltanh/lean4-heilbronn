module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.FanGeometry

/-!
# Each fan has room for at most one further actual point
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))

variable {F : Frame}

theorem k_lower : (149 / 20 : ℝ) < K := by
  have h : (69 / 40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith only [h]

theorem fan_upper_cap (M : Mesh F) : sarea F.D (X F) F.C ≤ 628 / 907 := by
  have e := top_formula F (X F)
  rw [sarea_cycle F.C F.D (X F), e]
  have h := height_floor F (coordinates M).x_y_floor (show 0 ≤ (X F).2 from (F.right_mem 1).2.2.1)
  linarith only [h]

theorem fan_lower_cap (M : Mesh F) : sarea F.D F.B (Y F) ≤ 602053 / 907000 := by
  have data := coordinates M
  have h : 6 * σ ≤ (1 - F.b) * (1 - (Y F).2) := by linarith only [data.y_bound, data.y_x_cap]
  have a := mul_le_mul_of_nonneg_right data.w_bounds.2 (sub_nonneg.mpr (show (Y F).2 ≤ 1 from
    (F.right_mem 2).2.2.2))
  have c : (6 * σ) / (1 - σ) ≤ 1 - (Y F).2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - σ)]
    linarith only [h, a]
  have b := mul_le_mul F.bottom_floor c (by norm_num : 0 ≤ (6 * σ) / (1 - σ)) F.bottom_pos.le
  rw [d_b_formula]
  linarith only [data.y_x_cap, b]

theorem fan_middle_cap (M : Mesh F) : sarea F.D (Y F) (X F) ≤ 282659 / 453500 := by
  let w := 1 - F.b
  let x := (X F).1
  let z := (X F).2
  let y := (Y F).1
  let t := (Y F).2
  have data := coordinates M
  have t1 : t ≤ 1 := (F.right_mem 2).2.2.2
  have w0 : 0 < w := sub_pos.mpr F.bottom_lt
  have e : sarea F.D (Y F) (X F) = x * (1 - t) - y * (1 - z) := by
    unfold Frame.D ptD sarea x z y t
    ring
  have hx : x ≤ 1 - σ := data.x_cap
  have hy : F.b + w * t + 3 * σ ≤ y := data.y_bound
  have hb : 4 * σ ≤ w * (1 - z) := by
    have h : F.b + w * z + 3 * σ ≤ x := data.x_bound
    unfold w at *
    linarith only [h, hx]
  have xx := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr t1)
  have xx' := mul_le_mul_of_nonneg_right xx w0.le
  have yy := mul_le_mul hy hb (by norm_num : 0 ≤ 4 * σ) (show 0 ≤ y from (F.right_mem 2).1)
  have hb' : σ ≤ w * t := data.y_y_floor
  have a := mul_le_mul_of_nonneg_left hb' (by norm_num : 0 ≤ 1 + 3 * σ)
  have h : sarea F.D (Y F) (X F) * w ≤ (1 + 3 * σ) * (w - 5 * σ) := by
    unfold w at *
    rw [e]
    linarith only [xx', yy, a]
  have wb : w ≤ 1 - σ := data.w_bounds.2
  have z' := mul_le_mul_of_nonneg_left wb (by norm_num : (0 : ℝ) ≤ 1 + 3 * σ - 282659 / 453500)
  exact le_of_mul_le_mul_right (by linarith only [h, z']) w0

theorem two_in_fan_impossible (F : Frame) (i j k p q : Fin 10)
    (cap : sarea (F.vertices i) (F.vertices j) (F.vertices k) < K * σ)
    (hi : Function.Injective (![i, j, k, p, q] : Fin 5 → Fin 10))
    (hp : InTriangle (F.vertices p) (F.vertices i) (F.vertices j) (F.vertices k))
    (hq : InTriangle (F.vertices q) (F.vertices i) (F.vertices j) (F.vertices k)) : False := by
  have h := min_sub F.ordinary_floor
    ![F.vertices i, F.vertices j, F.vertices k, F.vertices p, F.vertices q] ![i, j, k, p, q]
    (by decide) hi (fun i => by fin_cases i <;> rfl)
  have a := two_ccw (by norm_num : (0 : ℝ) < 93 / 2000) hp hq h
  linarith only [cap, a]

theorem fan_caps (M : Mesh F) :
    sarea F.D F.B (Y F) < K * σ ∧ sarea F.D (Y F) (X F) < K * σ ∧ sarea F.D (X F) F.C < K * σ := by
  have h := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
  exact ⟨by linarith only [h, fan_lower_cap M], by linarith only [h, fan_middle_cap M],
    by linarith only [h, fan_upper_cap M]⟩

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
