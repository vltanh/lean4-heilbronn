module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.Placement

/-!
# The signs of D and B at the central-pair line
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "K" => (4 + 2 * Real.sqrt (3 : ℝ))

variable {F : Frame}

theorem central_at_D (M : Placement F) : 0 < sarea F.P F.Q F.D := by
  have bx : 0 < sarea (X F) F.D F.B := by rw [← sarea_cycle (X F) F.D F.B]; exact d_b_right F 1
  have yx : 0 < sarea (X F) F.D (Y F) := by rw [← sarea_cycle (X F) F.D (Y F)]; exact d_y_x_pos M.mesh
  have px := positive_at_interior (inTri_rot M.lower) bx yx.le
    (by rw [sarea_self₂₃] : 0 ≤ sarea (X F) F.D F.D)
  have bc : 0 < sarea F.C F.D F.B := by rw [← sarea_cycle F.C F.D F.B]; exact d_b_c_pos F
  have yc : 0 < sarea F.C F.D (Y F) := by rw [← sarea_cycle F.C F.D (Y F)]; exact d_y_c_pos F
  have pc := positive_at_interior (inTri_rot M.lower) bc yc.le
    (by rw [sarea_self₂₃] : 0 ≤ sarea F.C F.D F.D)
  have h := positive_at_interior (V := F.D) (W := F.P) (inTri_rot M.upper) (by rwa [sarea_cycle (X F) F.D F.P])
    (by rw [sarea_cycle F.C F.D F.P]; exact pc.le)
    (by rw [sarea_self₁₃] : 0 ≤ sarea F.D F.P F.D)
  rwa [sarea_cycle F.D F.P F.Q]

theorem z_qbx (M : Placement F) : InTriangle (Z F) F.Q F.B (X F) := by
  obtain ⟨-, -, -, -, -, czx, -, -, -, -, -, -, -⟩ := mesh_ccw (outer_pos F) M.mesh
  refine ⟨?_, (occupancies M.mesh).z_cb_x.2.1, ?_⟩
  · rw [← sarea_cycle F.Q F.B (Z F)]
    exact positive_at_interior (show InTriangle F.Q F.D F.B F.C from F.q_central)
      (by rw [sarea_cycle F.D F.B (Z F)]; exact d_b_right F 3)
      (by rw [sarea_self₁₃])
      (by rw [sarea_cycle F.C F.B (Z F)]; exact (F.right_ccw 3).le)
  · rw [sarea_cycle (Z F) (X F) F.Q]
    apply positive_at_interior M.upper
    · rw [← sarea_cycle (Z F) (X F) F.D]
      exact M.middle.2.2
    · rw [sarea_self₂₃]
    · rw [sarea_cycle F.C (Z F) (X F)]
      exact czx.le

theorem p_qbx (M : Placement F) (positive : 0 < sarea F.P F.Q F.B) :
    InTriangle F.P F.Q F.B (X F) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, cyx⟩ := mesh_ccw (outer_pos F) M.mesh
  have bxd : 0 < sarea F.B (X F) F.D := by rw [sarea_cycle F.D F.B (X F)]; exact d_b_right F 1
  have bxc : 0 < sarea F.B (X F) F.C := by rw [sarea_cycle F.C F.B (X F)]; exact F.right_ccw 1
  refine ⟨by rwa [sarea_cycle F.P F.Q F.B],
    positive_at_interior (show InTriangle F.P F.D F.B F.C from F.p_central) bxd (by rw [sarea_self₁₃]) bxc.le, ?_⟩
  apply positive_at_interior M.lower
  · rw [sarea_cycle F.D (X F) F.Q]
    exact M.upper.1
  · rw [sarea_cycle F.B (X F) F.Q]
    exact (positive_at_interior M.upper bxd (by rw [sarea_self₂₃]) bxc.le).le
  · rw [sarea_cycle (Y F) (X F) F.Q]
    have yxd : 0 < sarea (Y F) (X F) F.D := by rw [sarea_cycle F.D (Y F) (X F)]; exact d_y_x_pos M.mesh
    have yxc : 0 < sarea (Y F) (X F) F.C := by rwa [sarea_cycle F.C (Y F) (X F)]
    exact (positive_at_interior M.upper yxd (by rw [sarea_self₂₃]) yxc.le).le

theorem q_b_x_cap (M : Placement F) :
    sarea F.Q F.B (X F) ≤ 78389420201 / 113919200000 := by
  let T := sarea F.D (X F) F.C
  let L := sarea F.D F.B (X F)
  let x := (X F).1
  let y := (X F).2
  let tmax : ℝ := 628 / 907
  let cap : ℝ := 78389420201 / 113919200000
  have t_eq : T = 1 - y := by
    unfold T y
    rw [sarea_cycle F.C F.D (X F), top_formula]
  have l_eq : L = x - F.b * T := by
    have h := d_b_formula F (X F)
    change L = x - F.b * (1 - y) at h
    rwa [← t_eq] at h
  have lc : sarea F.C F.B (X F) = L - y := by
    rw [l_eq, F.right_area, t_eq]
    unfold x y
    ring
  have a := F.signed 7 1 5 M.upper.2.1
  have b := F.signed 1 0 5 M.upper.2.2
  have c := F.signed 0 7 5 M.upper.1
  change σ ≤ sarea (X F) F.C F.Q at a
  change σ ≤ sarea F.C F.D F.Q at b
  change σ ≤ sarea F.D (X F) F.Q at c
  have z0 : 0 ≤ y := (F.right_mem 1).2.2.1
  have l0 : 0 ≤ L := (d_b_right F 1).le
  have ar : T * sarea F.Q F.B (X F) =
      sarea (X F) F.C F.Q * L + sarea F.D (X F) F.Q * sarea F.C F.B (X F) := by
    unfold T L sarea
    ring
  rw [lc] at ar
  have total : sarea F.D (X F) F.Q + sarea (X F) F.C F.Q + sarea F.C F.D F.Q = T :=
    sarea_add_sarea_add_sarea _ _ _ _
  have sum : T * L = (sarea F.D (X F) F.Q + sarea (X F) F.C F.Q + sarea F.C F.D F.Q) * L := by
    rw [total]
  have h := mul_le_mul_of_nonneg_right b l0
  have h' := mul_le_mul_of_nonneg_right c z0
  have pre : T * sarea F.Q F.B (X F) ≤ T * L - σ * (L + y) := by linarith only [ar, sum, h, h']
  have tlo : 3 * σ ≤ T := fan_floor F 0 7 1 5 M.upper
  have tup : T ≤ tmax := fan_upper_cap M.mesh
  have bpos := mul_nonneg (sub_nonneg.mpr F.bottom_floor)
    (mul_nonneg (show 0 ≤ T by linarith only [tlo]) (show 0 ≤ T - σ by linarith only [tlo]))
  have xcap := mul_nonneg (sub_nonneg.mpr (show x ≤ 1 - σ from (coordinates M.mesh).x_cap))
    (show 0 ≤ T - σ by linarith only [tlo])
  rw [l_eq] at pre
  have hT : T * sarea F.Q F.B (X F) ≤
      -σ * T ^ 2 + (1 - σ + σ * (1 + σ)) * T - σ * (2 - σ) := by
    have ye : y = 1 - T := by linarith only [t_eq]
    rw [ye] at pre
    linarith only [pre, bpos, xcap]
  have mon := mul_nonneg (sub_nonneg.mpr tup)
    (show 0 ≤ 1 - σ + σ * (1 + σ) - cap - σ * (tmax + T) by
      unfold cap tmax at *
      linarith only [tup])
  have e := show -σ * tmax ^ 2 + (1 - σ + σ * (1 + σ) - cap) * tmax - σ * (2 - σ) = 0 by
    norm_num [tmax, cap]
  exact le_of_mul_le_mul_left (by linarith only [hT, mon, e]) (by linarith only [tlo] : 0 < T)

theorem central_at_B (M : Placement F) : sarea F.P F.Q F.B < 0 := by
  have nz := F.nonzero 4 5 3 (by decide) (by decide) (by decide)
  change sarea F.P F.Q F.B ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · exact h
  have k := mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)
  have cap : sarea F.Q F.B (X F) < K * σ := by linarith only [k, q_b_x_cap M]
  exact (two_in_fan_impossible F 5 3 7 4 9 cap (by decide) (p_qbx M h) (z_qbx M)).elim

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
