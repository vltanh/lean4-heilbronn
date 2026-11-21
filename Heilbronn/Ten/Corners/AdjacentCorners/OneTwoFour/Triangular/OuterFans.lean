module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.Coordinates

/-!
# The base point Z cannot occupy either outer fan
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.TypeII (ptC ptD)

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame}

theorem z_not_upper (M : Mesh F) (h : InTriangle (Z F) F.D (X F) F.C) : False := by
  have data := coordinates M
  let z := (Z F).1
  let a := (Z F).2
  let x := (X F).1
  let y := (X F).2
  let r := (R F).1
  let v := (R F).2
  let w := 1 - F.b
  let dx := x - z
  let dy := a - y
  have dx0 : 0 < dx := sub_pos.mpr (x_separates M).2
  have z0 : (0 : ℝ) ≤ z := (F.right_mem 3).1
  have v0 : (0 : ℝ) ≤ v := (F.right_mem 0).2.2.1
  have w0 : (0 : ℝ) < w := sub_pos.mpr F.bottom_lt
  have rz : z < r := by unfold z r; linarith only [data.z_x_cap, data.r_floor, F.bottom_floor]
  have floorD := F.signed 0 7 9 h.1
  change σ ≤ sarea F.D (X F) (Z F) at floorD
  have floorR := F.signed 6 7 9 (by
    change 0 < sarea (R F) (X F) (Z F)
    rw [sarea_cycle (Z F) (R F) (X F)]
    exact (occupancies M).x_rc_z.2.2)
  change σ ≤ sarea (R F) (X F) (Z F) at floorR
  have eD : sarea F.D (X F) (Z F) = z * dy - dx * (1 - a) := by
    unfold Frame.D ptD sarea dx dy z a x y
    ring
  have eR : sarea (R F) (X F) (Z F) = dx * (a - v) - (r - z) * dy := by
    unfold sarea dx dy z a x y r v
    ring
  rw [eD] at floorD
  rw [eR] at floorR
  have hD := mul_le_mul_of_nonneg_right floorD (sub_nonneg.mpr rz.le)
  have hR := mul_le_mul_of_nonneg_right floorR z0
  have base : σ * r ≤ dx * (z + r * (a - 1)) := by
    linarith only [hD, hR, mul_nonneg (mul_nonneg z0 dx0.le) v0]
  have bw : w * a ≤ z - F.b - σ := by exact (by
    change (1 - F.b) * (Z F).2 ≤ (Z F).1 - F.b - σ
    linarith only [data.z_bound])
  have u := mul_le_mul_of_nonneg_right bw (show 0 ≤ r * dx from
    mul_nonneg (le_trans z0 rz.le) dx0.le)
  have zr := mul_le_mul_of_nonneg_right (show w ≤ r from data.r_large.le)
    (mul_nonneg z0 dx0.le)
  have q := mul_le_mul_of_nonneg_right base w0.le
  have v' : σ * w * r ≤ dx * (2 * z - (1 + σ)) * r := by
    unfold w at *
    linarith only [u, zr, q]
  have hh := le_of_mul_le_mul_right v' (lt_of_le_of_lt z0 rz)
  have b : 0 ≤ 2 * z - (1 + σ) := by
    by_contra! e
    linarith only [hh, mul_neg_of_pos_of_neg dx0 e, mul_pos (by norm_num : 0 < σ) w0]
  have ca := mul_le_mul_of_nonneg_right (show dx ≤ 1 - σ - z by
    unfold dx x; linarith only [data.x_cap]) b
  have zz : z ≤ 1 - 3 * σ := data.z_x_cap
  have v₁ := mul_nonneg (sub_nonneg.mpr zz) (show 0 ≤ 3 - σ - 2 * ((1 - 3 * σ) + z) by
    linarith only [zz])
  have upper : σ * w ≤ (2 * σ) * (1 - 7 * σ) := by linarith only [hh, ca, v₁]
  have dw : (177 / 20 : ℝ) * σ ≤ w := data.w_bounds.1
  linarith only [upper, dw]

theorem z_not_lower (M : Mesh F) (h : InTriangle (Z F) F.D F.B (Y F)) : False := by
  have data := coordinates M
  let z := (Z F).1
  let a := (Z F).2
  let y := (Y F).1
  let t := (Y F).2
  let r := (R F).1
  let v := (R F).2
  have a3 : (3 / 10 : ℝ) < a := by
    have h := height_floor F data.z_y_floor (show 0 ≤ (Z F).2 from (F.right_mem 3).2.2.1)
    change 3 * σ / (1 - σ) ≤ a at h
    linarith only [h]
  have t1 : (1 / 10 : ℝ) < t := by
    have h := height_floor F data.y_y_floor (show 0 ≤ (Y F).2 from (F.right_mem 2).2.2.1)
    change σ / (1 - σ) ≤ t at h
    linarith only [h]
  have t2 : t < 1 / 5 := data.y_height
  have a1 : a ≤ 1 := (F.right_mem 3).2.2.2
  have z45 : (9 / 20 : ℝ) < z := data.z_large
  have r1 : r ≤ 1 := (F.right_mem 0).2.1
  have v1 : v < 1 / 10 := data.r_height
  let U := y * (1 - a) - z * (1 - t)
  let V := z * (t - 1 / 10) - y * (a - 1 / 10) + (a - t)
  have eU : U = sarea F.D (Z F) (Y F) := by
    unfold U Frame.D ptD sarea z a y t
    ring
  have eV : sarea (R F) (Z F) (Y F) = z * t - a * y + r * (a - t) + v * (y - z) := by
    unfold sarea r v z a y t
    ring
  have u : σ ≤ U := by
    rw [eU]
    exact F.signed 0 9 8 (by
      change 0 < sarea F.D (Z F) (Y F)
      rw [sarea_cycle (Y F) F.D (Z F)]
      exact h.2.2)
  have tz : 0 < a - t := by linarith only [a3, t2]
  have yz : 0 ≤ y - z := by
    by_contra! hy
    have h := mul_le_mul_of_nonneg_right (show y ≤ z by linarith only [hy]) (sub_nonneg.mpr a1)
    have k := mul_nonneg (show 0 ≤ z from (F.right_mem 3).1) tz.le
    unfold U at u
    linarith only [h, k, u]
  have e := F.signed 6 9 8 (occupancies M).y_br_z.2.1
  change σ ≤ sarea (R F) (Z F) (Y F) at e
  rw [eV] at e
  have vv : σ ≤ V := by
    have h₁ := mul_le_mul_of_nonneg_right r1 tz.le
    have h₂ := mul_le_mul_of_nonneg_right v1.le yz
    unfold V
    linarith only [h₁, h₂, e]
  have h1 := mul_le_mul_of_nonneg_left u (show 0 ≤ a - 1 / 10 by linarith only [a3])
  have h2 := mul_le_mul_of_nonneg_left vv (sub_nonneg.mpr a1)
  have hfin : (9 / 10 : ℝ) * σ ≤ (a - t) * (1 - a - (9 / 10) * z) := by
    unfold U V at *
    linarith only [h1, h2]
  have hf : 0 < (a - t) * (1 - a - (9 / 10) * z) :=
    (by norm_num : 0 < (9 / 10 : ℝ) * σ).trans_le hfin
  have b : 0 < 1 - a - (9 / 10) * z := pos_of_mul_pos_right hf tz.le
  have tcap := mul_le_mul (show a - t ≤ a - 1 / 10 by linarith only [t1])
    (show 1 - a - (9 / 10) * z ≤ 119 / 200 - a by linarith only [z45])
    b.le (by linarith only [a3])
  linarith only [hfin, tcap, sq_nonneg (a - 139 / 400)]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
