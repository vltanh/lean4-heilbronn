module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.MeshBudget

/-!
# The central distributed triple and its coordinate bounds
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII
open Nine.CornerFamilies (MeshLabelled inside_ccw inTri_rot inTri_trans mesh_ccw)
open Cover SignTrace

local notation "σ" => ((93 : ℝ) / 1000)

namespace Frame

variable (F : Frame)

theorem central_mesh :
    MeshLabelled F.D F.B F.C F.X F.Y F.Z := F.mesh

theorem central_facts :
    AllHold (SFact.Holds F.cloud) (meshFacts 0 2 5 6 7 8) :=
  meshFacts_sound F.d_b_c_pos F.central_mesh

theorem central_budget : MeshBudget F.D F.B F.C F.X F.Y F.Z := mesh_budget F 0 2 5 6 7 8 F.central_facts

theorem fan_cost (i j k m : Fin 10)
    (h : InTriangle (F.vertices m) (F.vertices i) (F.vertices j) (F.vertices k)) :
    3 * σ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  linarith only [F.signed i j m h.1, F.signed j k m h.2.1, F.signed k i m h.2.2,
    sarea_add_sarea_add_sarea (F.vertices i) (F.vertices j) (F.vertices k) (F.vertices m)]

theorem top_area (U : Point) : sarea F.C F.D U = 1 - U.2 := by
  unfold C D ptC ptD sarea
  ring

theorem db_area (U : Point) : sarea F.D F.B U = U.1 - F.b * (1 - U.2) := by
  unfold D B ptD ptB sarea
  ring

theorem bc_area (U : Point) : sarea F.B F.C U = F.b + (1 - F.b) * U.2 - U.1 := by
  rw [sarea_swap₁₂ F.C F.B, F.right_area]
  ring

theorem ec_area (U : Point) : sarea F.E F.C U = (1 - F.l) * (1 - U.1) - (1 - U.2) := by
  unfold E C ptE ptC sarea
  ring

theorem dc_actual (i : Fin 10) (hn : i ≠ 0 := by decide) (hm : i ≠ 3 := by decide) :
    (F.vertices i).2 < 1 := by
  have nz := F.nonzero 3 0 i (by decide) hn.symm hm.symm
  change sarea F.C F.D (F.vertices i) ≠ 0 at nz
  rw [F.top_area] at nz
  exact (F.square i).2.2.2.lt_of_ne (fun e => nz (sub_eq_zero.mpr e.symm))

theorem center_x_lt (i : Fin 3) : (F.center i).1 < 1 := by
  have h : 0 < sarea F.B F.C (F.center i) := (F.center_sign i).2.1
  rw [F.bc_area] at h
  have p := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (sub_nonneg.mpr (F.center_mem i).2.2.2)
  linarith only [h, p]

end Frame

structure MeshOccupancies (F : Frame) : Prop where
  z_d_b_y : InTriangle F.Z F.D F.B F.Y
  x_b_c_y : InTriangle F.X F.B F.C F.Y
  y_c_d_z : InTriangle F.Y F.C F.D F.Z
  x_b_c_z : InTriangle F.X F.B F.C F.Z
  y_c_d_x : InTriangle F.Y F.C F.D F.X
  z_d_b_x : InTriangle F.Z F.D F.B F.X

theorem central_occupancies (F : Frame) : MeshOccupancies F := by
  have m := F.central_mesh
  have y := inside_ccw m.1 F.d_b_c_pos
  have z := inside_ccw m.2.1 y.1
  have x := inside_ccw m.2.2.1 y.2.1
  have z' := inTri_trans z y
  have x' := inTri_rot (inTri_rot (inTri_trans x (inTri_rot y)))
  exact ⟨z, x, inside_ccw m.2.2.2.1 z'.2.2, inside_ccw m.2.2.2.2.1 z'.2.1,
    inside_ccw m.2.2.2.2.2.1 x'.2.2, inside_ccw m.2.2.2.2.2.2 x'.1⟩

structure CentralBounds (F : Frame) : Prop where
  y_minus_x : 2 * σ ≤ F.Y.2 - F.X.2
  y_minus_z : 2 * σ ≤ F.Y.2 - F.Z.2
  x_y : 4 * σ ≤ F.X.2 ∧ F.X.2 ≤ 1 - 3 * σ
  y_y : (730 / 1000 : ℝ) < F.Y.2 ∧ F.Y.2 ≤ 1 - σ
  z_y : 4 * σ ≤ F.Z.2 ∧ F.Z.2 ≤ 1 - 3 * σ
  x_x : 3 * σ + 3 * F.b * σ ≤ F.X.1 ∧ F.X.1 ≤ 1 - 4 * σ + 3 * F.b * σ
  y_x : 3 * σ + F.b * σ ≤ F.Y.1 ∧ F.Y.1 ≤ 1 - 4 * σ + F.b * σ
  z_x : σ + 3 * F.b * σ ≤ F.Z.1 ∧ F.Z.1 ≤ 1 - 6 * σ + 3 * F.b * σ

theorem central_bounds (F : Frame) : CentralBounds F := by
  obtain ⟨dbz, bcx, cdy, dzy, -, cyx, -, -, -, cyz, dxy, -, -⟩ := mesh_ccw F.d_b_c_pos F.central_mesh
  let o := central_occupancies F
  have bx := F.fan_cost 0 2 4 6 o.z_d_b_x
  have byy := F.fan_cost 0 2 5 6 o.z_d_b_y
  have bz := F.signed 0 2 6 dbz
  have cx := F.signed 2 3 4 bcx
  have cy := F.fan_cost 2 3 5 4 o.x_b_c_y
  have cz := F.fan_cost 2 3 6 4 o.x_b_c_z
  have tx := F.fan_cost 3 0 4 5 o.y_c_d_x
  have ty := F.signed 3 0 5 cdy
  have tz := F.fan_cost 3 0 6 5 o.y_c_d_z
  change 3 * σ ≤ sarea F.D F.B F.X at bx
  change 3 * σ ≤ sarea F.D F.B F.Y at byy
  change σ ≤ sarea F.D F.B F.Z at bz
  change σ ≤ sarea F.B F.C F.X at cx
  change 3 * σ ≤ sarea F.B F.C F.Y at cy
  change 3 * σ ≤ sarea F.B F.C F.Z at cz
  change 3 * σ ≤ sarea F.C F.D F.X at tx
  change σ ≤ sarea F.C F.D F.Y at ty
  change 3 * σ ≤ sarea F.C F.D F.Z at tz
  rw [F.db_area] at bx byy bz
  rw [F.bc_area] at cx cy cz
  rw [F.top_area] at tx ty tz
  have ear := F.central_budget.earCA
  rw [F.d_b_c, F.top_area] at ear
  have fx := F.signed 3 5 4 cyx
  have gx := F.signed 0 4 5 dxy
  have fz := F.signed 0 6 5 dzy
  have gz := F.signed 3 5 6 cyz
  change σ ≤ sarea F.C F.Y F.X at fx
  change σ ≤ sarea F.D F.X F.Y at gx
  change σ ≤ sarea F.D F.Z F.Y at fz
  change σ ≤ sarea F.C F.Y F.Z at gz
  have eqx : sarea F.C F.Y F.X + sarea F.D F.X F.Y = F.Y.2 - F.X.2 := by
    unfold Frame.C Frame.D ptC ptD sarea
    ring
  have eqz : sarea F.D F.Z F.Y + sarea F.C F.Y F.Z = F.Y.2 - F.Z.2 := by
    unfold Frame.C Frame.D ptC ptD sarea
    ring
  have v₁ := mul_le_mul_of_nonneg_left tx F.bottom_pos.le
  have v₂ := mul_le_mul_of_nonneg_left ty F.bottom_pos.le
  have v₃ := mul_le_mul_of_nonneg_left tz F.bottom_pos.le
  have w₁ := mul_le_mul_of_nonneg_left (show F.X.2 ≤ 1 - 3 * σ by linarith only [tx])
    (sub_nonneg.mpr F.bottom_lt.le)
  have w₂ := mul_le_mul_of_nonneg_left (show F.Y.2 ≤ 1 - σ by linarith only [ty])
    (sub_nonneg.mpr F.bottom_lt.le)
  have w₃ := mul_le_mul_of_nonneg_left (show F.Z.2 ≤ 1 - 3 * σ by linarith only [tz])
    (sub_nonneg.mpr F.bottom_lt.le)
  exact ⟨by linarith only [eqx, fx, gx], by linarith only [eqz, fz, gz],
    ⟨by linarith only [bx, cx], by linarith only [tx]⟩, ⟨by linarith only [ear], by linarith only [ty]⟩,
    ⟨by linarith only [bz, cz], by linarith only [tz]⟩,
    ⟨by linarith only [bx, v₁], by linarith only [cx, w₁]⟩,
    ⟨by linarith only [byy, v₂], by linarith only [cy, w₂]⟩,
    ⟨by linarith only [bz, v₃], by linarith only [cz, w₃]⟩⟩

/-- The three C-rays admit precisely a positive prefix of the order Y, Z, X. -/
theorem ce_prefix (F : Frame) :
    (sarea F.E F.C F.Y < 0 ∧ sarea F.E F.C F.Z < 0 ∧ sarea F.E F.C F.X < 0) ∨
    (0 < sarea F.E F.C F.Y ∧ sarea F.E F.C F.Z < 0 ∧ sarea F.E F.C F.X < 0) ∨
    (0 < sarea F.E F.C F.Y ∧ 0 < sarea F.E F.C F.Z ∧ sarea F.E F.C F.X < 0) ∨
    (0 < sarea F.E F.C F.Y ∧ 0 < sarea F.E F.C F.Z ∧ 0 < sarea F.E F.C F.X) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, cyz, -, -, czx⟩ := mesh_ccw F.d_b_c_pos F.central_mesh
  have mono {U V : Point} (h : 0 < sarea F.C U V) (hU : U.1 < 1) (hV : V.1 < 1)
      (v : 0 < sarea F.E F.C V) : 0 < sarea F.E F.C U := by
    by_contra! u
    have e : (1 - U.1) * sarea F.E F.C V - (1 - V.1) * sarea F.E F.C U = -sarea F.C U V := by
      rw [F.ec_area, F.ec_area]
      unfold Frame.C ptC sarea
      ring
    linarith only [e, h, mul_pos (sub_pos.mpr hU) v, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hV).le u]
  have zy := mono cyz (F.center_x_lt 1) (F.center_x_lt 2)
  have xz := mono czx (F.center_x_lt 2) (F.center_x_lt 0)
  have nzX : sarea F.E F.C F.X ≠ 0 := F.nonzero 1 3 4
  have nzY : sarea F.E F.C F.Y ≠ 0 := F.nonzero 1 3 5
  have nzZ : sarea F.E F.C F.Z ≠ 0 := F.nonzero 1 3 6
  rcases nzX.lt_or_gt with hx | hx
  · rcases nzZ.lt_or_gt with hz | hz
    · rcases nzY.lt_or_gt with hy | hy
      · exact Or.inl ⟨hy,hz,hx⟩
      · exact Or.inr (Or.inl ⟨hy,hz,hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨zy hz,hz,hx⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨zy (xz hx),xz hx,hx⟩))

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
