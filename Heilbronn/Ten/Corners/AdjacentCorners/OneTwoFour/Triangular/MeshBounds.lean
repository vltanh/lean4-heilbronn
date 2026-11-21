module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.Mesh

/-!
# Area budgets and coordinate bounds from the right mesh
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "Γ" => ((11 + 3 * Real.sqrt 5) / 2)

variable {F : Frame}

theorem gamma_lower : (177 / 20 : ℝ) < Γ := by
  have p := Real.sqrt_nonneg (5 : ℝ)
  by_contra! h
  have c : Real.sqrt 5 ≤ 67 / 30 := by linarith only [h]
  have b := pow_le_pow_left₀ p c 2
  norm_num at b

structure AreaBounds (F : Frame) : Prop where
  outer : Γ * σ ≤ sarea F.B (R F) F.C
  capX : (Γ - 1) * σ ≤ sarea F.B (R F) F.C - sarea (R F) F.C (X F)
  capY : (Γ - 1) * σ ≤ sarea F.B (R F) F.C - sarea F.B (R F) (Y F)
  br_z : 3 * σ ≤ sarea F.B (R F) (Z F)
  br_x : 3 * σ ≤ sarea F.B (R F) (X F)
  rc_z : 3 * σ ≤ sarea (R F) F.C (Z F)
  rc_y : 3 * σ ≤ sarea (R F) F.C (Y F)
  cb_x : 3 * σ ≤ sarea F.C F.B (X F)
  cb_y : 3 * σ ≤ sarea F.C F.B (Y F)
  br_y : σ ≤ sarea F.B (R F) (Y F)
  rc_x : σ ≤ sarea (R F) F.C (X F)
  cb_z : σ ≤ sarea F.C F.B (Z F)
  capZ : (Γ - 1) * σ ≤ sarea F.B (R F) F.C - sarea F.C F.B (Z F)

theorem fan_floor (F : Frame) (i j k u : Fin 10)
    (h : InTriangle (F.vertices u) (F.vertices i) (F.vertices j) (F.vertices k)) :
    3 * σ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  linarith only [F.signed i j u h.1, F.signed j k u h.2.1, F.signed k i u h.2.2,
    sarea_add_sarea_add_sarea (F.vertices i) (F.vertices j) (F.vertices k) (F.vertices u)]

/-- The six occupied triangles at the outer edges of the distributed mesh. -/
structure Occupancies (F : Frame) : Prop where
  y_br_z : InTriangle (Y F) F.B (R F) (Z F)
  y_br_x : InTriangle (Y F) F.B (R F) (X F)
  x_rc_z : InTriangle (X F) (R F) F.C (Z F)
  x_rc_y : InTriangle (X F) (R F) F.C (Y F)
  z_cb_x : InTriangle (Z F) F.C F.B (X F)
  z_cb_y : InTriangle (Z F) F.C F.B (Y F)

theorem occupancies (M : Mesh F) : Occupancies F := by
  have z := inside_ccw M.1 (outer_pos F)
  have y := inside_ccw M.2.1 z.1
  have x := inside_ccw M.2.2.1 z.2.1
  have y' := inTri_trans y z
  have x' := inTri_rot (inTri_rot (inTri_trans x (inTri_rot z)))
  exact ⟨y, inside_ccw M.2.2.2.2.2.2 x'.1, x, inside_ccw M.2.2.2.2.1 y'.2.1,
    inside_ccw M.2.2.2.2.2.1 x'.2.2, inside_ccw M.2.2.2.1 y'.2.2⟩

theorem area_bounds (M : Mesh F) : AreaBounds F := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := mesh_ccw (outer_pos F) M
  have h1 := F.signed 3 6 8 s1
  have h2 := F.signed 6 1 7 s2
  have h3 := F.signed 1 3 9 s3
  have h4 := F.signed 3 8 9 s4
  have h5 := F.signed 6 7 8 s5
  have h6 := F.signed 1 9 7 s6
  have h7 := F.signed 8 7 9 s7
  have h8 := F.signed 3 8 7 s8
  have h9 := F.signed 6 7 9 s9
  have h10 := F.signed 1 9 8 s10
  have h11 := F.signed 3 7 9 s11
  have h12 := F.signed 6 9 8 s12
  have h13 := F.signed 1 8 7 s13
  change σ ≤ sarea F.B (R F) (Y F) at h1
  change σ ≤ sarea (R F) F.C (X F) at h2
  change σ ≤ sarea F.C F.B (Z F) at h3
  change σ ≤ sarea F.B (Y F) (Z F) at h4
  change σ ≤ sarea (R F) (X F) (Y F) at h5
  change σ ≤ sarea F.C (Z F) (X F) at h6
  change σ ≤ sarea (Y F) (X F) (Z F) at h7
  change σ ≤ sarea F.B (Y F) (X F) at h8
  change σ ≤ sarea (R F) (X F) (Z F) at h9
  change σ ≤ sarea F.C (Z F) (Y F) at h10
  change σ ≤ sarea F.B (X F) (Z F) at h11
  change σ ≤ sarea (R F) (Z F) (Y F) at h12
  change σ ≤ sarea F.C (Y F) (X F) at h13
  obtain ⟨a, b, c⟩ := mesh_connector_identities F.B (R F) F.C (X F) (Z F) (Y F)
  obtain ⟨d, e, g⟩ := mesh_plucker_identities F.B (R F) F.C (X F) (Z F) (Y F)
  have h := mesh_ineq (by norm_num : 0 < σ) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 a b c d e g
  have sum : sarea F.B (R F) F.C = sarea F.B (R F) (Y F) + sarea (R F) F.C (X F) +
      sarea F.C F.B (Z F) + sarea F.B (Y F) (Z F) + sarea (R F) (X F) (Y F) +
      sarea F.C (Z F) (X F) + sarea (Y F) (X F) (Z F) := by unfold sarea; ring
  refine ⟨by linarith only [h, sum, h1, h2, h3, h7], by linarith only [h, sum, h1, h3, h7],
    by linarith only [h, sum, h2, h3, h7], ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3,
    by linarith only [h, sum, h1, h2, h7]⟩
  · exact fan_floor F 3 6 9 8 (occupancies M).y_br_z
  · exact fan_floor F 3 6 7 8 (occupancies M).y_br_x
  · exact fan_floor F 6 1 9 7 (occupancies M).x_rc_z
  · exact fan_floor F 6 1 8 7 (occupancies M).x_rc_y
  · exact fan_floor F 1 3 7 9 (occupancies M).z_cb_x
  · exact fan_floor F 1 3 8 9 (occupancies M).z_cb_y

theorem outer_formula (F : Frame) : sarea F.B (R F) F.C =
    (R F).1 - F.b - (1 - F.b) * (R F).2 := by
  rw [sarea_cycle F.C F.B (R F), F.right_area]

theorem bottom_weighted (F : Frame) (U : Point) : sarea F.B (R F) U =
    ((R F).1 - F.b) * U.2 - (R F).2 * (U.1 - F.b) := by
  unfold Frame.B ptB sarea
  ring

theorem top_weighted (F : Frame) (U : Point) : sarea (R F) F.C U =
    (1 - (R F).2) * (1 - U.1) - (1 - (R F).1) * (1 - U.2) := by
  unfold Frame.C ptC sarea
  ring

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
