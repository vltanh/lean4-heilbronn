module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.TriangleBounds
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy

/-!
# Containments for the PXZ-positive branch
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "Kσ" => ((933 / 125 : ℝ) * σ)

structure TrianglePlacement (F : Frame) : Prop where
  cpz : 0 < sarea ptC F.P F.Z
  dex : Kσ ≤ sarea ptD F.E F.X
  dpx : 3 * σ ≤ sarea ptD F.P F.X
  bcp : Kσ ≤ sarea F.B ptC F.P
  cpx : 3 * σ ≤ sarea ptC F.P F.X
  quad : 8 * σ ≤ sarea ptD F.P F.X + sarea ptD F.X ptC

namespace Frame

variable (F : Frame)

theorem triangle_placement (hP : InTriangle F.P ptD F.E F.B) (hPXZ : 0 < sarea F.P F.X F.Z) :
    TrianglePlacement F := by
  obtain ⟨ecp, ecx, ecy, ecz⟩ := F.triangle_cut hP
  obtain ⟨-, bcx, cdy, -, -, cyx, -, dzx, bxy, _, dxy, -, czx⟩ := mesh_ccw F.dbc_pos F.mesh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, cpz⟩ := mesh_ccw F.dEC_pos (F.second_mesh hP)
  have dpx := F.dP_central F.centralX
  have dpz := F.dP_central F.centralZ
  have bx := F.triangle_box hP
  have cpx : 0 < sarea ptC F.P F.X := by
    have e : sarea ptC F.P F.X = (1 - F.X.1) * sarea F.E ptC F.P - (1 - F.P.1) * sarea F.E ptC F.X := by
      unfold E ptC ptE sarea; ring
    rw [e]
    have hp := mul_pos (show 0 < 1 - F.X.1 by linarith only [bx.x_horizontal.2]) ecp
    have hx := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr F.P_square.2.1) ecx.le
    linarith only [hp, hx]
  have EP (T : Point) (hs : T ∈ unitSquare) (h : 0 < sarea F.E ptC T) : 0 < sarea F.E F.X T := by
    have e : sarea F.E F.X T = F.X.1 * sarea F.E ptC T - T.1 * sarea F.E ptC F.X := by
      unfold E ptC ptE sarea; ring
    rw [e]
    have x := mul_pos (show 0 < F.X.1 by linarith only [bx.x_horizontal.1]) h
    have t := mul_nonpos_of_nonneg_of_nonpos hs.1 ecx.le
    linarith only [x, t]
  have dEZ := ((F.central_cut F.centralZ).1 ecz).1
  have xdp : 0 < sarea F.X ptD F.P := by rw [sarea_cycle F.P F.X ptD, sarea_cycle ptD F.P F.X]; exact dpx
  have xdz : 0 < sarea F.X ptD F.Z := by rw [sarea_cycle F.Z F.X ptD, sarea_cycle ptD F.Z F.X]; exact dzx
  have xcz : 0 < sarea F.X ptC F.Z := by rw [sarea_cycle F.Z F.X ptC, sarea_cycle ptC F.Z F.X]; exact czx
  have xcy : 0 < sarea F.X ptC F.Y := by rw [sarea_cycle F.Y F.X ptC, sarea_cycle ptC F.Y F.X]; exact cyx
  have inP : InTriangle F.P ptD F.E F.X := ⟨F.dEP, EP _ F.P_square ecp, xdp⟩
  have inZ : InTriangle F.Z ptD F.E F.X := ⟨dEZ, EP _ F.Z_square ecz, xdz⟩
  have inD : InTriangle F.Z ptD F.P F.X := ⟨dpz, hPXZ, xdz⟩
  have inC : InTriangle F.Z ptC F.P F.X := ⟨cpz, hPXZ, xcz⟩
  have inBX : InTriangle F.X F.B ptC F.P := ⟨bcx, cpx, F.pB_central F.centralX⟩
  have inBZ : InTriangle F.Z F.B ptC F.P := ⟨F.centralZ.2.1, cpz, F.pB_central F.centralZ⟩
  have pxy : 0 < sarea F.P F.X F.Y := by
    rw [← sarea_cycle F.P F.X F.Y]
    have d : 0 ≤ sarea F.X F.Y ptD := by rw [sarea_cycle ptD F.X F.Y]; exact dxy.le
    have e : 0 ≤ sarea F.X F.Y F.E := by rw [sarea_cycle F.E F.X F.Y]; exact (EP _ F.Y_square ecy).le
    have b : 0 < sarea F.X F.Y F.B := by rw [sarea_cycle F.B F.X F.Y]; exact bxy
    exact line_pos hP d e b
  have hQ : Nine.QuadrilateralHull.ConvexQuad ptD F.P F.X ptC := by
    refine ⟨dpx, ?_, ?_, ?_⟩
    · rw [sarea_cycle ptC F.P F.X]; exact cpx
    · rw [sarea_cycle ptD F.X ptC, sarea_cycle ptC ptD F.X]; exact F.centralX.2.2
    · rw [sarea_cycle F.P ptC ptD, sarea_cycle ptD F.P ptC]; exact F.dPC
  have hY : Nine.QuadrilateralHull.InClosedQuad F.Y ptD F.P F.X ptC :=
    ⟨(F.dP_central F.centralY).le, pxy.le, xcy.le, cdy.le⟩
  have hZ : Nine.QuadrilateralHull.InClosedQuad F.Z ptD F.P F.X ptC :=
    ⟨dpz.le, hPXZ.le, xcz.le, F.centralZ.2.2.le⟩
  have hmin : σ / 2 ≤ minTriangleArea ![ptD, F.P, F.X, ptC, F.Y, F.Z] := by
    rw [show σ / 2 = (93 / 2000 : ℝ) by norm_num]
    exact min_sub F.floor _ ![0, 4, 5, 1, 6, 7] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hquad := QuadrilateralOccupancy.twoInteriorPoints hQ hY hZ hmin
  unfold Nine.QuadrilateralHull.quadArea at hquad
  exact ⟨cpz, F.two_inside 0 2 5 4 7 inP inZ (by decide), F.one_inside 0 4 5 7 inD,
    F.two_inside 3 1 4 5 7 inBX inBZ (by decide), F.one_inside 1 4 5 7 inC, by linarith only [hquad]⟩

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
