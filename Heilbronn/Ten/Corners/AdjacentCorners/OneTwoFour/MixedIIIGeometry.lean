module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.PhysicalGeometry

/-!
# Geometry of the II+III pair in the physical square
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII

open Nine.TypeII (hsA hsE hsH hsF ptB ptC ptD ptE)
open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : Support F} {N : Normal S} (M : PhysicalPair N true)

theorem p_map : rho (S.map M.P) = M.model.P := M.p_eq.symm
theorem q_map : rho (S.map M.Q) = M.model.Q := M.q_eq.symm
theorem h_eq : M.model.h = 1 - N.f := M.h_eq
theorem f_eq : M.model.f = 1 - N.h := M.f_eq

theorem map_C (S : Support F) : rho (S.map F.C) = hsA := by rw [S.map_C]; norm_num [rho, hsE, hsA]
theorem map_B (S : Support F) : rho (S.map F.B) = hsE := by rw [S.map_B]; norm_num [rho, hsE, hsA]
theorem map_G (M : PhysicalPair N true) : rho (S.map S.G) = hsH M.model.h := by
  rw [N.Gmap, h_eq M]; simp [rho, hsF, hsH]
theorem map_H (M : PhysicalPair N true) : rho (S.map S.H) = hsF M.model.f := by
  rw [N.Hmap, f_eq M]; simp [rho, hsF, hsH]

theorem p_chg : InTriangle M.P F.C S.H S.G := by
  apply S.reflection_triangle
  rw [map_C S, map_H M, map_G M, p_map M]
  exact inTri_AFH M.model.h0 M.model.h1 M.model.f0 M.model.f1 M.model.t_pos
    M.model.p_mem M.model.p_floor M.model.p_cell.1 M.model.p_cell.2.2

theorem p_cqg : InTriangle M.P F.C M.Q S.G := by
  apply S.reflection_triangle
  rw [map_C S, map_G M, p_map M, q_map M]
  exact M.model.placement.p_inside

theorem q_cbp : InTriangle M.Q F.C F.B M.P := by
  apply S.reflection_triangle
  rw [map_C S, map_B S, p_map M, q_map M]
  exact M.model.placement.q_inside

theorem q_b_g : 0 < sarea F.B S.G M.Q := by
  apply S.reflection_pos
  rw [map_B S, map_G M, q_map M]
  exact M.model.q_cell.2.1

theorem pq_g : 0 < sarea M.P M.Q S.G := by
  apply S.reflection_pos
  rw [p_map M, q_map M, map_G M]
  exact M.model.placement.atH

theorem pq_b : 0 < sarea M.P M.Q F.B := by
  apply S.reflection_pos
  rw [p_map M, q_map M, map_B S]
  exact M.model.placement.atC

theorem map_D (S : Support F) :
    rho (S.map F.D) = ((1 - S.apex.2) / S.area, -(S.apex.2 / S.area)) := by
  rw [S.map_D]
  ext <;> unfold rho <;> simp

theorem d_g_p : 0 < sarea F.D S.G M.P := by
  apply S.reflection_pos
  rw [map_D S, map_G M, p_map M]
  let d := (1 - S.apex.2) / S.area
  let k := S.apex.2 / S.area
  have d1 : 1 ≤ d := by
    unfold d
    rw [le_div_iff₀ S.area_pos]
    rw [one_mul]
    change sarea F.C F.B S.apex ≤ _
    rw [F.right_area]
    have h := mul_nonneg F.bottom_pos.le (sub_nonneg.mpr S.apex_square.2.2.2)
    linarith only [h, S.apex_square.2.1]
  have c : 1 + k ≤ 6 / 5 := by
    unfold k
    have h : S.apex.2 / S.area ≤ 1 / 5 := by
      rw [div_le_iff₀ S.area_pos]
      linarith only [M.min_area, M.apex_height_small]
    linarith only [h]
  change 0 < sarea (d, -k) (0, M.model.h) M.model.P
  have e : sarea (d, -k) (0, M.model.h) M.model.P =
      d * (M.model.h - M.model.P.2) - (M.model.h + k) * M.model.P.1 := by unfold sarea; ring
  have u := mul_le_mul_of_nonneg_right d1 (sub_nonneg.mpr (M.model.y_small M.model.placement).le)
  rw [e]
  linarith only [u, M.model.side_strict M.model.placement c]

theorem d_g_q : sarea F.D S.G M.Q < 0 := by
  have nz := M.nonzero 0 5 7
  change sarea F.D S.G M.Q ≠ 0 at nz
  by_contra! hh
  have q := M.signed 0 5 7 (lt_of_le_of_ne hh (Ne.symm nz))
  change σ ≤ sarea F.D S.G M.Q at q
  have t := M.threshold_area
  let T := S.normalized_threshold
  let η := M.model.h
  let d := (1 - S.apex.2) / S.area
  let k := S.apex.2 / S.area
  have e := S.map_area F.D S.G M.Q
  have e' : sarea (rho (S.map F.D)) (rho (S.map S.G)) (rho (S.map M.Q)) =
      (1 / S.area) * sarea F.D S.G M.Q := by rw [sarea_rho, e, neg_mul, neg_neg]
  rw [map_D S, map_G M, q_map M] at e'
  change sarea (d, -k) (0, η) M.model.Q = (1 / S.area) * sarea F.D S.G M.Q at e'
  have determinant :
      sarea (d, -k) (0, η) M.model.Q = d * (η - M.model.Q.2) - (η + k) * M.model.Q.1 := by
    unfold sarea
    ring
  have s : T ≤ d * (η - M.model.Q.2) - (η + k) * M.model.Q.1 := by
    rw [determinant] at e'
    unfold T Support.normalized_threshold
    rw [div_le_iff₀ S.area_pos]
    field_simp [S.area_pos.ne'] at e'
    linarith only [e', q]
  have ηlo : (3 / 4 : ℝ) < η := M.model.require_large_h
  have ηhi : η < 167 / 200 := M.model.h_small
  have tlo : 0 < T := M.model.t_pos
  have thi : T ≤ 1780 / 16241 := M.model.t_upper
  have d0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr S.apex_square.2.2.2) S.area_pos.le
  have k0 : 0 ≤ k := div_nonneg S.apex_square.2.2.1 S.area_pos.le
  have sum : d + k = 1 / S.area := by unfold d k; ring
  have dcap : d ≤ 1 / S.area := by linarith only [sum, k0]
  obtain ⟨q_base, -, -, -, -, -, -, -⟩ := anchor_area_bounds M.model.h M.model.f T M.model.h0
    M.model.h1 M.model.f0 M.model.f1 tlo M.model.Q M.model.q_mem M.model.q_floor
  have pre := mul_le_mul_of_nonneg_left q_base d0
  have positive : 0 ≤ d + (η + k) := by linarith only [d0, k0, ηlo]
  have weights := mul_le_mul_of_nonneg_left M.model.placement.q_horizontal positive
  change (d + (η + k)) * (3 * T) ≤ (d + (η + k)) * (η * M.model.Q.1) at weights
  have ss := mul_le_mul_of_nonneg_right s (show 0 ≤ η by linarith only [ηlo])
  have pre' := mul_le_mul_of_nonneg_right pre (show 0 ≤ η by linarith only [ηlo])
  have upper : T * (d * η + 4 * η + 3 * (1 / S.area)) ≤ d * η ^ 2 := by
    have sum' : T * (d + k) = T * (1 / S.area) := congrArg (T * ·) sum
    linarith only [ss, pre', weights, sum']
  have replace_d := mul_le_mul_of_nonneg_right dcap (show 0 ≤ η * (η - T) by
    exact mul_nonneg (by linarith only [ηlo]) (by linarith only [ηlo, thi]))
  have z : 0 ≤ (1 / S.area) * (η * (η - T)) - 4 * T * η - 3 * T * (1 / S.area) := by
    linarith only [upper, replace_d]
  have z' := mul_nonneg z S.area_pos.le
  field_simp [S.area_pos.ne'] at z'
  change T * S.area = σ at t
  have z₀ : 0 ≤ η * (η - T) - 4 * σ * η - 3 * T := by
    have e₂ : 4 * η * (T * S.area) = 4 * η * σ := congrArg (4 * η * ·) t
    linarith only [z', e₂]
  have z₁ := mul_nonneg z₀ S.area_pos.le
  have h : 0 ≤ S.area * η * (η - 4 * σ) - σ * (η + 3) := by
    have e₂ : (η + 3) * (T * S.area) = (η + 3) * σ := congrArg ((η + 3) * ·) t
    linarith only [z₁, e₂]
  let cap : ℝ := 167 / 200
  have c : 0 ≤ S.area * (cap + η - 4 * σ) - σ := by
    have a := mul_le_mul (show (848 / 1000 : ℝ) ≤ S.area from M.min_area.le)
      (show (1 : ℝ) ≤ cap + η - 4 * σ by unfold cap; linarith only [ηlo])
      (by norm_num) S.area_pos.le
    linarith only [a]
  have s₁ := mul_nonneg (sub_nonneg.mpr ηhi.le) c
  change 0 ≤ (cap - η) * _ at s₁
  have w : 0 ≤ S.area * cap * (cap - 4 * σ) - σ * (cap + 3) := by linarith only [h, s₁]
  have sc : S.area ≤ 1 - F.b := S.cap
  have a : S.area ≤ 897 / 1000 := by linarith only [sc, N.bottom_large]
  have s₂ := mul_le_mul_of_nonneg_right a (show 0 ≤ cap * (cap - 4 * σ) by norm_num [cap])
  norm_num [cap] at w s₂
  linarith only [w, s₂]

theorem d_p_q : sarea F.D M.P M.Q < 0 := by
  have py : 0 < 1 - M.P.2 := by
    have h := (F.right_mem M.p).2.2.2
    have nz := M.nonzero 0 1 6
    change sarea F.D F.C M.P ≠ 0 at nz
    have e : sarea F.D F.C M.P = M.P.2 - 1 := by unfold Frame.D Frame.C ptD ptC sarea; ring
    rw [e] at nz
    change M.P.2 ≤ 1 at h
    by_contra! g
    exact nz (by linarith only [g, h])
  have qy : 0 < 1 - M.Q.2 := by
    have h := (F.right_mem M.q).2.2.2
    have nz := M.nonzero 0 1 7
    change sarea F.D F.C M.Q ≠ 0 at nz
    have e : sarea F.D F.C M.Q = M.Q.2 - 1 := by unfold Frame.D Frame.C ptD ptC sarea; ring
    rw [e] at nz
    change M.Q.2 ≤ 1 at h
    by_contra! g
    exact nz (by linarith only [g, h])
  have e : (1 - S.G.2) * sarea F.D M.P M.Q =
      (1 - M.P.2) * sarea F.D S.G M.Q - (1 - M.Q.2) * sarea F.D S.G M.P := by
    unfold Frame.D ptD sarea
    ring
  have v : 0 ≤ 1 - S.G.2 := sub_nonneg.mpr (F.right_mem (S.r 1)).2.2.2
  have x := mul_neg_of_pos_of_neg py (d_g_q M)
  have q := mul_pos qy (d_g_p M)
  have h : (1 - S.G.2) * sarea F.D M.P M.Q < 0 := by linarith only [x, q, e]
  exact neg_of_mul_neg_right h v

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII
