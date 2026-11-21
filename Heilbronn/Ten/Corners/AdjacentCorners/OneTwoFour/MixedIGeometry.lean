module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.PhysicalGeometry

/-!
# Geometry of the I+II pair in the physical square
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI

open Nine.TypeII (hsA hsE hsH hsF ptB ptC ptD ptE)
open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : Support F} {N : Normal S} (M : PhysicalPair N false)

theorem p_map : S.map M.P = M.model.P := M.p_eq.symm
theorem q_map : S.map M.Q = M.model.Q := M.q_eq.symm
theorem h_eq : M.model.h = N.h := M.h_eq
theorem f_eq : M.model.f = N.f := M.f_eq

theorem p_bhg : InTriangle M.P F.B S.H S.G := by
  apply S.unmap_triangle
  rw [S.map_B, N.Gmap, N.Hmap, p_map M, ← h_eq M, ← f_eq M]
  exact inTri_AFH M.model.h0 M.model.h1 M.model.f0 M.model.f1 M.model.t_pos
    M.model.p_mem M.model.p_floor M.model.p_cell.1 M.model.p_cell.2.2

theorem p_cbh : InTriangle M.P F.C F.B S.H := by
  have c : 0 < sarea F.C F.B M.P := F.right_ccw M.p
  have b := (p_bhg M).1
  have h : 0 < sarea S.H F.C M.P := by
    apply S.unmap_pos
    rw [S.map_C, N.Hmap, p_map M, ← h_eq M]
    exact M.model.p_cell.2.1
  exact ⟨c, b, h⟩

theorem q_bpc : InTriangle M.Q F.B M.P F.C := by
  apply S.unmap_triangle
  rw [S.map_B, S.map_C, p_map M, q_map M]
  exact M.model.placement.q_inside

theorem c_b_h_eq (M : PhysicalPair N false) : sarea F.C F.B S.H = M.model.h * S.area := by
  have h := S.map_area F.B F.C S.H
  rw [S.map_B, S.map_C, N.Hmap, ← h_eq M, sarea_swap₁₂ F.C F.B] at h
  have e : sarea hsA hsE (hsH M.model.h) = M.model.h := by unfold hsA hsE hsH sarea; ring
  rw [e] at h
  field_simp [S.area_pos.ne'] at h
  linarith only [h]

theorem weighted : sarea F.C F.B S.H * σ ≤
    sarea F.C M.P S.H * (sarea F.C F.B M.P - σ) := by
  have d := S.map_area F.B F.C M.P
  rw [S.map_B, S.map_C, p_map M, sarea_swap₁₂ F.C F.B] at d
  have de : sarea hsA hsE M.model.P = M.model.P.2 - M.model.P.1 := by unfold hsA hsE sarea; ring
  rw [de] at d
  have k := S.map_area F.C S.H M.P
  rw [S.map_C, N.Hmap, ← h_eq M, p_map M, sarea_swap₂₃ F.C M.P] at k
  change lineK M.model.h M.model.P = -(1 / S.area) * -sarea F.C M.P S.H at k
  have d' : (M.model.P.2 - M.model.P.1) * S.area = sarea F.C F.B M.P := by
    field_simp [S.area_pos.ne'] at d
    linarith only [d]
  have k' : lineK M.model.h M.model.P * S.area = sarea F.C M.P S.H := by
    field_simp [S.area_pos.ne'] at k
    linarith only [k]
  have e := mul_le_mul_of_nonneg_right M.model.placement.weighted (sq_nonneg S.area)
  calc
    sarea F.C F.B S.H * σ = (M.model.h * S.normalized_threshold) * S.area ^ 2 := by
      rw [c_b_h_eq M, ← M.threshold_area]
      ring
    _ ≤ _ := e
    _ = sarea F.C M.P S.H * (sarea F.C F.B M.P - σ) := by
      rw [← d', ← k', ← M.threshold_area]
      ring

theorem contact_height (M : PhysicalPair N false) : S.H.2 < 46 / 1000 := by
  have h := M.model.h_small
  rw [h_eq M] at h
  rw [N.lower_coords.2]
  exact lt_of_le_of_lt (mul_le_mul h.le (M.apex_height_small).le S.apex_square.2.2.1 (by norm_num))
    (by norm_num)

theorem contact_x_upper (M : PhysicalPair N false) : S.H.1 < 861 / 1000 := by
  have h := M.model.h_small
  rw [h_eq M] at h
  rw [N.lower_coords.1]
  have j := mul_le_mul_of_nonneg_left (show S.apex.1 - F.b ≤ 1 - F.b by
    linarith only [S.apex_square.2.1]) N.h0.le
  have k := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr F.bottom_lt.le)
  linarith only [j, k, M.bottom_small]

theorem contact_depth (M : PhysicalPair N false) : (149 / 20 : ℝ) * σ ≤ S.H.1 - F.b := by
  have h := mul_le_mul_of_nonneg_right M.model.h_floor S.area_pos.le
  rw [mul_assoc, M.threshold_area, ← c_b_h_eq M, F.right_area] at h
  have w := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (F.right_mem (S.r 0)).2.2.1
  change 0 ≤ (1 - F.b) * S.H.2 at w
  linarith only [h, w]

theorem contact_x_lower (M : PhysicalPair N false) : (795 / 1000 : ℝ) < S.H.1 := by
  linarith only [contact_depth M, N.bottom_large]

theorem p_y_upper : M.P.2 < 226 / 1000 := by
  have v := (S.map_physical M.P).2
  rw [p_map M] at v
  have k := mul_le_mul_of_nonneg_right M.model.depth_lt_h.le S.apex_square.2.2.1
  rw [h_eq M, ← N.lower_coords.2] at k
  linarith only [v, k, M.model.x_small M.model.placement, contact_height M]

private def delta (b : ℝ) : ℝ := 1 - σ * (1 - b) / b - (848 / 1000) * b / (1 - b)

private theorem delta_le {b : ℝ} (hb : 0 < b) (hb' : b ≤ 152 / 1000) :
    delta b ≤ delta (152 / 1000) := by
  let a : ℝ := 152 / 1000
  have a0 : 0 < a := by norm_num [a]
  have aw : 0 < 1 - a := by norm_num [a]
  have bw : 0 < 1 - b := by linarith only [hb']
  have hprod : (848 / 1000 : ℝ) * (a * b) ≤ σ * ((1 - a) * (1 - b)) := by
    unfold a
    linarith only [hb']
  have h : 0 ≤ σ / (a * b) - (848 / 1000) / ((1 - a) * (1 - b)) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos aw bw) (mul_pos a0 hb)]
    exact hprod
  have e : delta a - delta b =
      (a - b) * (σ / (a * b) - (848 / 1000) / ((1 - a) * (1 - b))) := by
    unfold delta
    field_simp [hb.ne', a0.ne', aw.ne', bw.ne']
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr hb') h)

theorem e_b_h_small (M : PhysicalPair N false) : sarea F.E F.B S.H < 3 * σ := by
  let d := F.l * (S.apex.1 - F.b) + F.b * S.apex.2
  have he : sarea F.E F.B S.H = N.h * d := by
    have e : sarea F.E F.B S.H = F.l * (S.H.1 - F.b) + F.b * S.H.2 := by
      unfold Frame.E Frame.B ptE ptB sarea
      ring
    rw [e, N.lower_coords.1, N.lower_coords.2]
    unfold d
    ring
  have H := Normal.E_B_H_floor (S := S)
  rw [he] at H
  have hd0 : 0 ≤ d := by
    by_contra! h
    linarith only [H, mul_neg_of_pos_of_neg N.h0 h]
  have y : S.apex.2 ≤ 1 - (848 / 1000) / (1 - F.b) := by
    rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr F.bottom_lt)]
    have h := M.min_area
    change (848 / 1000 : ℝ) < sarea F.C F.B S.apex at h
    rw [F.right_area] at h
    linarith only [h, S.apex_square.2.1]
  have l : F.l ≤ 1 - σ / F.b := by
    rw [le_sub_comm, div_le_iff₀ F.bottom_pos]
    simpa only [mul_comm] using F.bq_floor
  have hd : d ≤ delta F.b := by
    have a := mul_le_mul_of_nonneg_left (show S.apex.1 - F.b ≤ 1 - F.b by
      linarith only [S.apex_square.2.1]) F.left_pos.le
    have b := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr F.bottom_lt.le)
    have c := mul_le_mul_of_nonneg_left y F.bottom_pos.le
    unfold d delta
    have e : (1 - σ / F.b) * (1 - F.b) + F.b * (1 - (848 / 1000) / (1 - F.b)) =
        1 - σ * (1 - F.b) / F.b - (848 / 1000) * F.b / (1 - F.b) := by ring
    linarith only [a, b, c, e]
  have h := M.model.h_small
  rw [h_eq M] at h
  have u := mul_le_mul h.le (hd.trans (delta_le F.bottom_pos M.bottom_small.le)) hd0 (by norm_num)
  rw [he]
  exact u.trans_lt (by norm_num [delta])

theorem e_h_p : 0 < sarea F.E S.H M.P := by
  have nz := M.nonzero 2 4 6
  change sarea F.E S.H M.P ≠ 0 at nz
  by_contra! h
  have hp : InTriangle M.P F.E F.B S.H := by
    refine ⟨?_, (p_bhg M).1, ?_⟩
    · have x := F.right_x M.p
      have y := (F.right_mem M.p).2.2.1
      have e : sarea F.E F.B M.P = F.l * (M.P.1 - F.b) + F.b * M.P.2 := by
        unfold Frame.E Frame.B ptE ptB sarea
        ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr x))
        (mul_nonneg F.bottom_pos.le y)
    · rw [sarea_swap₁₂]
      exact neg_pos.mpr (lt_of_le_of_ne h nz)
  have hf := M.fan_floor 2 3 4 6 hp
  exact (e_b_h_small M).not_ge hf

theorem d_h_p : sarea F.D S.H M.P < 0 := by
  let d := 1 + S.apex.2 / S.area
  let k := (1 - S.apex.2) / S.area - 1
  have d1 : 1 ≤ d := by unfold d; linarith only [div_nonneg S.apex_square.2.2.1 S.area_pos.le]
  have c : 1 + k ≤ 6 / 5 := by
    unfold k
    have h : (1 - S.apex.2) / S.area ≤ 6 / 5 := by
      rw [div_le_iff₀ S.area_pos]
      linarith only [M.min_area, S.apex_square.2.2.1]
    linarith only [h]
  have n : 0 < sarea (S.map F.D) (S.map S.H) (S.map M.P) := by
    rw [S.map_D, N.Hmap, ← h_eq M, p_map M]
    change 0 < sarea (d, -k) (0, M.model.h) M.model.P
    have e : sarea (d, -k) (0, M.model.h) M.model.P =
        d * (M.model.h - M.model.P.2) - (M.model.h + k) * M.model.P.1 := by unfold sarea; ring
    have u := mul_le_mul_of_nonneg_right d1 (sub_nonneg.mpr (M.model.y_small M.model.placement).le)
    rw [e]
    linarith only [u, M.model.side_strict M.model.placement c]
  have h := S.unmap_pos n
  rwa [sarea_swap₁₂, neg_pos] at h

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI
