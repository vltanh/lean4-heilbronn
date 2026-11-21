module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.ChamberScalar
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.LeftHull

/-!
# The forbidden chamber of the triangular-left branch
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

variable (F : Frame)

theorem mesh_y_near_DX : InTriangle F.Y ptC ptD F.X := by
  have h := mesh_ccw F.dbc_pos F.mesh
  exact ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    by rw [sarea_cycle F.Y F.X ptC, sarea_cycle ptC F.Y F.X]; exact h.2.2.2.2.2.1⟩

theorem mesh_y_near_DZ : InTriangle F.Y ptC ptD F.Z := by
  have h := mesh_ccw F.dbc_pos F.mesh
  exact ⟨h.2.2.1, h.2.2.2.1,
    by rw [sarea_cycle F.Y F.Z ptC, sarea_cycle ptC F.Y F.Z]; exact h.2.2.2.2.2.2.2.2.2.1⟩

/-- The three simultaneous determinant signs are impossible at the floor. -/
theorem forbidden_chamber (hEC : 0 < sarea F.E ptC F.Z)
    (hEP : sarea F.E F.P F.Z < 0) (hPX : sarea F.P F.X F.Z < 0) : False := by
  obtain ⟨dbz, bcx, -, -, bxz, -, -, dzx, -, -, -, -, czx⟩ :=
    mesh_ccw F.dbc_pos F.mesh
  have hX : InTriangle F.X F.B ptC F.Z := ⟨bcx, czx, by
    rw [sarea_cycle F.X F.Z F.B, sarea_cycle F.B F.X F.Z]; exact bxz⟩
  have aZ := F.one_inside 1 0 7 6 F.mesh_y_near_DZ
  have aX := F.one_inside 1 0 5 6 F.mesh_y_near_DX
  have aB := F.one_inside 3 1 7 5 hX
  have kDB := F.signed 0 3 7 dbz
  have kDZ := F.signed 0 7 5 dzx
  have kBX := F.signed 3 5 7 bxz
  have kBC := F.signed 3 1 5 bcx
  have kCZ := F.signed 1 7 5 czx
  have hDP := F.dP_central F.centralZ
  have kD := F.signed 0 4 7 hDP
  have kE := F.signed 2 1 7 hEC
  have kP := F.signed 0 2 4 F.dEP
  have kX := F.signed 5 4 7 (by
    change 0 < sarea F.X F.P F.Z
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hPX)
  change 3 * σ ≤ sarea ptC ptD F.Z at aZ
  change 3 * σ ≤ sarea ptC ptD F.X at aX
  change 3 * σ ≤ sarea F.B ptC F.Z at aB
  change σ ≤ sarea ptD F.B F.Z at kDB
  change σ ≤ sarea ptD F.Z F.X at kDZ
  change σ ≤ sarea F.B F.X F.Z at kBX
  change σ ≤ sarea F.B ptC F.X at kBC
  change σ ≤ sarea ptC F.Z F.X at kCZ
  change σ ≤ sarea ptD F.P F.Z at kD
  change σ ≤ sarea F.E ptC F.Z at kE
  change σ ≤ sarea ptD F.E F.P at kP
  change σ ≤ sarea F.X F.P F.Z at kX
  let p := F.P.1
  let z := F.Z.1
  let x := F.X.1
  let j := 1 - F.P.2
  let d := 1 - F.Z.2
  let h := 1 - F.X.2
  have dEq : sarea ptC ptD F.Z = d := by unfold d ptC ptD sarea; ring
  have hEq : sarea ptC ptD F.X = h := by unfold h ptC ptD sarea; ring
  rw [dEq] at aZ
  rw [hEq] at aX
  have ds := sarea_add_sarea_add_sarea ptD F.B ptC F.Z
  rw [F.dbc, dEq] at ds
  have dh : d ≤ 1 - 4 * σ := by linarith only [ds, aB, kDB]
  have hgap : 2 * σ ≤ sarea ptD F.B F.X - sarea ptD F.B F.Z := by
    have e : sarea ptD F.B F.X - sarea ptD F.B F.Z = sarea ptD F.Z F.X + sarea F.B F.X F.Z := by
      unfold sarea; ring
    linarith only [e, kDZ, kBX]
  have hz : z < x := by
    have e : x - z = sarea ptD F.B F.X - sarea ptD F.B F.Z + F.b * (h - d) := by
      unfold x z h d ptD B ptB sarea; ring
    have hG := mul_le_mul_of_nonneg_left (show 7 * σ - 1 ≤ h - d by linarith only [aX, dh]) F.bottom_pos.le
    have hF := mul_le_mul_of_nonpos_right F.bottom_half (show 7 * σ - 1 ≤ 0 by norm_num)
    linarith only [e, hgap, hG, hF]
  have hs : (1 - F.l) * (z - p) =
      sarea F.E F.Z F.P + sarea F.Z ptD F.P := by unfold E ptE ptD p z sarea; ring
  have hp : p < z := by
    have a : 0 < sarea F.E F.Z F.P := by rw [sarea_swap₂₃]; exact neg_pos.mpr hEP
    have b : 0 < sarea F.Z ptD F.P := by rw [sarea_cycle F.P F.Z ptD, sarea_cycle ptD F.P F.Z]; exact hDP
    by_contra! hno
    linarith only [hs, a, b, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr F.left_lt.le) (sub_nonpos.mpr hno)]
  rw [show sarea F.B ptC F.X = (1 - x) - (1 - F.b) * h by unfold B ptB ptC x h sarea; ring] at kBC
  rw [show sarea ptC F.Z F.X = (1 - z) * h - (1 - x) * d by unfold ptC z x h d sarea; ring] at kCZ
  rw [show sarea ptD F.P F.Z = z * j - p * d by unfold ptD z j p d sarea; ring] at kD
  rw [show sarea ptD F.B F.Z = z - F.b * d by unfold ptD B ptB z d sarea; ring] at kDB
  rw [show sarea F.X F.P F.Z = d * (x - p) + j * (z - x) + h * (p - z) by unfold d x p j z h sarea; ring] at kX
  rw [show sarea F.E ptC F.Z = (1 - F.l) * (1 - z) - d by unfold E ptE ptC z d sarea; ring] at kE
  rw [show sarea ptD F.E F.P = (1 - F.l) * p by unfold ptD E ptE p sarea; ring] at kP
  have hx : x < 1 := by
    linarith only [kBC, mul_nonneg (show 0 ≤ 1 - F.b by linarith only [F.bottom_half]) (show 0 ≤ h by linarith only [aX])]
  have z1 : z < 1 := hz.trans hx
  have hp' : σ ≤ p := by
    linarith only [kP, mul_nonneg F.left_pos.le F.P_square.1]
  have he' : d ≤ 1 - z - σ := by linarith only [kE, mul_nonneg F.left_pos.le (sub_nonneg.mpr z1.le)]
  exact Chamber.clearances_contradict F.bottom_half hp' hp hz hx aZ dh kD kCZ kBC kDB he' kX

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame
