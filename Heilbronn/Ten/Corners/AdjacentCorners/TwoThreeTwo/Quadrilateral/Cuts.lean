module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.LeftBounds
public import Heilbronn.Ten.Hulls.QuadrilateralThree

/-!
# The EC and CP capacity cuts in the quadrilateral branch
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

structure QuadCuts (F : Frame) : Prop where
  ecY : 0 < sarea F.E ptC F.Y
  ecX : sarea F.E ptC F.X < 0
  cpY : sarea ptC F.P F.Y < 0
  cpZ : sarea ptC F.P F.Z < 0

namespace Frame

variable (F : Frame)

theorem p_below_EC (h : LeftBounds F) : sarea F.E ptC F.P < 0 := by
  rw [show sarea F.E ptC F.P = F.P.2 - F.l - (1 - F.l) * F.P.1 by unfold E ptE ptC sarea; ring]
  linarith only [h.y.2, h.l.1, mul_nonneg (sub_nonneg.mpr F.left_lt.le) F.P_square.1]

theorem eP_central (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B)
    (h : LeftBounds F) {T : Point} (ht : IsCentral F.b T) : 0 < sarea F.E F.P T := by
  have a : 0 ≤ sarea F.E F.P ptD := by rw [sarea_cycle ptD F.E F.P]; exact F.dEP.le
  have b : 0 ≤ sarea F.E F.P F.B := shape.2.1.le
  have c : 0 < sarea F.E F.P ptC := by rw [sarea_swap₂₃]; exact neg_pos.mpr (F.p_below_EC h)
  exact line_pos ht a b c

theorem quad_EPBC (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B)
    (h : LeftBounds F) : Nine.QuadrilateralHull.ConvexQuad F.E F.P F.B ptC := by
  refine ⟨shape.2.1, ?_, ?_, ?_⟩
  · rw [sarea_cycle ptC F.P F.B, sarea_cycle F.B ptC F.P]; exact F.bCP
  · rw [sarea_cycle F.E F.B ptC]; exact F.eBC_pos
  · rw [sarea_swap₁₂ F.E ptC]; exact neg_pos.mpr (F.p_below_EC h)

theorem central_in_EPBC (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B)
    (h : LeftBounds F) {T : Point} (ht : IsCentral F.b T) (he : sarea F.E ptC T < 0) :
    Nine.QuadrilateralHull.InQuad T F.E F.P F.B ptC := by
  refine ⟨F.eP_central shape h ht, F.pB_central ht, ht.2.1, ?_⟩
  rw [sarea_swap₁₂ F.E ptC]
  exact neg_pos.mpr he

theorem central_positive_CP_from_ray {T U : Point} (ht : T ∈ unitSquare) (hu : U ∈ unitSquare)
    (hr : 0 < sarea ptC T U) (he : 0 < sarea ptC F.P T) : 0 < sarea ptC F.P U := by
  have e : (1 - T.1) * sarea ptC F.P U - (1 - U.1) * sarea ptC F.P T =
      (1 - F.P.1) * sarea ptC T U := by
    unfold ptC sarea
    ring
  have hP : 0 < 1 - F.P.1 := by linarith only [F.bottom_half, F.P_horizontal_lt]
  by_contra! hn
  linarith only [e, mul_pos hP hr, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.1) hn,
    mul_nonneg (sub_nonneg.mpr hu.2.1) he.le]

theorem central_in_BCP {T : Point} (h : IsCentral F.b T) (hc : 0 < sarea ptC F.P T) :
    InTriangle T F.B ptC F.P := ⟨h.2.1, hc, F.pB_central h⟩

theorem central_in_DPC {T : Point} (h : IsCentral F.b T) (hc : sarea ptC F.P T < 0) :
    InTriangle T ptD F.P ptC := ⟨F.dP_central h, by rw [sarea_swap₁₂]; exact neg_pos.mpr hc, h.2.2⟩

/-- The capacity cuts fix both extreme EC signs and the CP signs of Y and Z. -/
theorem quad_cuts (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B) (H : LeftBounds F) :
    QuadCuts F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, cyz, -, -, czx⟩ := mesh_ccw F.dbc_pos F.mesh
  have nEX : sarea F.E ptC F.X ≠ 0 := F.nonzero 2 1 5 (by decide) (by decide) (by decide)
  have nEY : sarea F.E ptC F.Y ≠ 0 := F.nonzero 2 1 6 (by decide) (by decide) (by decide)
  have nEZ : sarea F.E ptC F.Z ≠ 0 := F.nonzero 2 1 7 (by decide) (by decide) (by decide)
  have nPY : sarea ptC F.P F.Y ≠ 0 := F.nonzero 1 4 6 (by decide) (by decide) (by decide)
  have nPZ : sarea ptC F.P F.Z ≠ 0 := F.nonzero 1 4 7 (by decide) (by decide) (by decide)
  have ey : 0 < sarea F.E ptC F.Y := by
    rcases nEY.lt_or_gt with ey | ey
    · exfalso
      have ez := nEZ.lt_or_gt.resolve_right (fun hp =>
        lt_asymm ey (F.central_positive_EC_from_ray F.Y_square F.Z_square cyz hp))
      have ex := nEX.lt_or_gt.resolve_right (fun hp =>
        lt_asymm ez (F.central_positive_EC_from_ray F.Z_square F.X_square czx hp))
      have hm : 93 / 2000 ≤ minTriangleArea ![F.E, F.P, F.B, ptC, F.X, F.Y, F.Z] :=
        min_sub F.floor _ ![2, 4, 3, 1, 5, 6, 7] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
      have hc : 2 * Nine.QuadrilateralHull.quadArea F.E F.P F.B ptC ≤ 1 := by
        unfold Nine.QuadrilateralHull.quadArea
        linarith only [F.EPBC_area_bound H]
      have h := QuadrilateralThree.minTriangleArea_lt_threshold (F.quad_EPBC shape H)
        (F.central_in_EPBC shape H F.centralX ex) (F.central_in_EPBC shape H F.centralY ey)
        (F.central_in_EPBC shape H F.centralZ ez) hc
      exact (not_lt_of_ge hm) h
    · exact ey
  have ex : sarea F.E ptC F.X < 0 := by
    rcases nEX.lt_or_gt with ex | ex
    · exact ex
    · have ez := F.central_positive_EC_from_ray F.Z_square F.X_square czx ex
      have hs := F.three_inside 0 2 1 5 6 7 ((F.central_cut F.centralX).1 ex)
        ((F.central_cut F.centralY).1 ey) ((F.central_cut F.centralZ).1 ez) (by decide) (by decide) (by decide)
      change (4427 / 500 : ℝ) * σ ≤ sarea ptD F.E ptC at hs
      linarith only [hs, F.dEC, H.l.1]
  have pz : sarea ptC F.P F.Z < 0 := by
    rcases nPZ.lt_or_gt with pz | pz
    · exact pz
    · have px := F.central_positive_CP_from_ray F.Z_square F.X_square czx pz
      have c := F.two_inside 3 1 4 5 7 (F.central_in_BCP F.centralX px) (F.central_in_BCP F.centralZ pz) (by decide)
      change (933 / 125 : ℝ) * σ ≤ sarea F.B ptC F.P at c
      linarith only [c, F.BCP_area_bound H]
  have py := nPY.lt_or_gt.resolve_right (fun hp =>
    lt_asymm pz (F.central_positive_CP_from_ray F.Y_square F.Z_square cyz hp))
  exact ⟨ey, ex, py, pz⟩

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
