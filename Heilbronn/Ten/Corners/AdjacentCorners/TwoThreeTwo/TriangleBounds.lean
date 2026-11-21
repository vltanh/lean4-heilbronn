module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.SecondMesh

/-!
# The eight rational intervals of the triangular-left certificate
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

structure TriangleBox (F : Frame) : Prop where
  bottom : (279 / 1000 : ℝ) ≤ F.b ∧ F.b ≤ 1 / 2
  left : 0 ≤ F.l ∧ F.l ≤ 442 / 1000
  p_horizontal : (93 / 1000 : ℝ) ≤ F.P.1 ∧ F.P.1 ≤ 314 / 1000
  p_vertical : (186 / 1000 : ℝ) ≤ F.P.2 ∧ F.P.2 ≤ 628 / 1000
  x_horizontal : (356 / 1000 : ℝ) ≤ F.X.1 ∧ F.X.1 ≤ 768 / 1000
  x_vertical : (372 / 1000 : ℝ) ≤ F.X.2 ∧ F.X.2 ≤ 721 / 1000
  z_horizontal : (170 / 1000 : ℝ) ≤ F.Z.1 ∧ F.Z.1 ≤ 582 / 1000
  z_vertical : (372 / 1000 : ℝ) ≤ F.Z.2 ∧ F.Z.2 ≤ 721 / 1000

namespace Frame

variable (F : Frame)

theorem mesh_x_near_B : InTriangle F.X F.B ptC F.Z :=
  inside_ccw F.mesh.2.2.2.2.1 F.centralZ.2.1

theorem mesh_z_near_B : InTriangle F.Z ptD F.B F.X :=
  inside_ccw F.mesh.2.2.2.2.2.2 F.centralX.1

/-- The same mesh areas give coordinate bounds in both left-hull branches. -/
theorem mesh_coordinate_bounds :
    (3 * σ + F.b * (3 * σ) ≤ F.X.1 ∧ F.X.1 ≤ 1 - 4 * σ + F.b * (3 * σ)) ∧
    (σ + F.b * (3 * σ) ≤ F.Z.1 ∧ F.Z.1 ≤ 1 - 6 * σ + F.b * (3 * σ)) ∧
    (4 * σ ≤ F.X.2 ∧ F.X.2 ≤ 1 - 3 * σ) ∧ (4 * σ ≤ F.Z.2 ∧ F.Z.2 ≤ 1 - 3 * σ) := by
  have DBX := F.one_inside 0 3 5 7 F.mesh_z_near_B
  have BCZ := F.one_inside 3 1 7 5 F.mesh_x_near_B
  have CDX := F.one_inside 1 0 5 6 F.mesh_y_near_DX
  have CDZ := F.one_inside 1 0 7 6 F.mesh_y_near_DZ
  have DBZ := F.signed 0 3 7 F.centralZ.1
  have BCX := F.signed 3 1 5 F.centralX.2.1
  change 3 * σ ≤ sarea ptD F.B F.X at DBX
  change 3 * σ ≤ sarea F.B ptC F.Z at BCZ
  change 3 * σ ≤ sarea ptC ptD F.X at CDX
  change 3 * σ ≤ sarea ptC ptD F.Z at CDZ
  change σ ≤ sarea ptD F.B F.Z at DBZ
  change σ ≤ sarea F.B ptC F.X at BCX
  have d (T : Point) : sarea ptD F.B T = T.1 - F.b * (1 - T.2) := by unfold ptD B ptB sarea; ring
  have c (T : Point) : sarea F.B ptC T = 1 - T.1 - (1 - F.b) * (1 - T.2) := by unfold B ptB ptC sarea; ring
  have h (T : Point) : sarea ptC ptD T = 1 - T.2 := by unfold ptC ptD sarea; ring
  rw [d] at DBX DBZ
  rw [c] at BCZ BCX
  rw [h] at CDX CDZ
  have x₁ := mul_le_mul_of_nonneg_left CDX F.bottom_pos.le
  have z₁ := mul_le_mul_of_nonneg_left CDZ F.bottom_pos.le
  have x₂ := mul_le_mul_of_nonneg_left CDX (show 0 ≤ 1 - F.b by linarith only [F.bottom_half])
  have z₂ := mul_le_mul_of_nonneg_left CDZ (show 0 ≤ 1 - F.b by linarith only [F.bottom_half])
  refine ⟨⟨by linarith only [DBX, x₁], by linarith only [BCX, x₂]⟩,
    ⟨by linarith only [DBZ, z₁], by linarith only [BCZ, z₂]⟩,
    ⟨by linarith only [DBX, BCX], by linarith only [CDX]⟩,
    ⟨by linarith only [DBZ, BCZ], by linarith only [CDZ]⟩⟩

theorem triangle_box (h : InTriangle F.P ptD F.E F.B) : TriangleBox F := by
  have bq := F.left_triangle_cost h
  have b0 : (279 / 1000 : ℝ) ≤ F.b :=
    by linarith only [bq, mul_nonneg F.bottom_pos.le F.left_pos.le]
  have q := mul_le_mul_of_nonneg_right F.bottom_half (sub_nonneg.mpr F.left_lt.le)
  have yp := F.left_y_floor h
  have y₂ := mul_le_mul_of_nonneg_right F.bottom_half F.P_square.2.2.1
  have y₃ := mul_le_mul_of_nonneg_right F.bottom_half (sub_nonneg.mpr F.P_square.2.2.2)
  have mesh := F.mesh_coordinate_bounds
  refine ⟨⟨b0, F.bottom_half⟩, ⟨F.left_pos.le, by linarith only [bq, q]⟩,
    ⟨F.p_horizontal_floor, by linarith only [yp, F.dbp_floor, F.bottom_half]⟩,
    ⟨by linarith only [yp, y₂], by linarith only [F.p_horizontal_floor, F.dbp_floor, y₃]⟩,
    ⟨by linarith only [mesh.1.1, b0], by linarith only [mesh.1.2, F.bottom_half]⟩,
    ⟨by linarith only [mesh.2.2.1.1], by linarith only [mesh.2.2.1.2]⟩,
    ⟨by linarith only [mesh.2.1.1, b0], by linarith only [mesh.2.1.2, F.bottom_half]⟩,
    ⟨by linarith only [mesh.2.2.2.1], by linarith only [mesh.2.2.2.2]⟩⟩

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
