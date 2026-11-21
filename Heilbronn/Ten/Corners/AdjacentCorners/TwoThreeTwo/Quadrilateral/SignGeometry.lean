module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Cuts

/-!
# The remaining fixed determinants of the quadrilateral-left branch
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame

open Nine.TypeII Nine.CornerFamilies

variable (F : Frame)

theorem dEB : 0 < sarea ptD F.E F.B := by
  rw [show sarea ptD F.E F.B = F.b * (1 - F.l) by unfold ptD E B ptE ptB sarea; ring]
  exact mul_pos F.bottom_pos (sub_pos.mpr F.left_lt)

theorem central_x_positive {T : Point} (h : IsCentral F.b T) : 0 < T.1 := by
  have e : sarea ptD F.B T = T.1 - F.b * (1 - T.2) := by unfold ptD B ptB sarea; ring
  have u : sarea ptC ptD T = 1 - T.2 := by unfold ptC ptD sarea; ring
  have v : 0 ≤ 1 - T.2 := by linarith only [u, h.2.2]
  have d : 0 < sarea ptD F.B T := h.1
  linarith only [e, d, mul_nonneg F.bottom_pos.le v]

theorem dE_central {T : Point} (h : IsCentral F.b T) : 0 < sarea ptD F.E T := by
  rw [show sarea ptD F.E T = (1 - F.l) * T.1 by unfold ptD E ptE sarea; ring]
  exact mul_pos (sub_pos.mpr F.left_lt) (F.central_x_positive h)

theorem eB_central {T : Point} (h : IsCentral F.b T) : 0 < sarea F.E F.B T := by
  have e : 0 ≤ sarea F.E F.B ptD := by rw [sarea_cycle ptD F.E F.B]; exact F.dEB.le
  exact line_pos h e (sarea_self₂₃ _ _).ge F.eBC_pos

/-- The two opposite-side EC signs fix the E-line determinant. -/
theorem e_ray_comparison {T U : Point} (ht : IsCentral F.b T) (hu : U ∈ unitSquare)
    (hT : sarea F.E ptC T < 0) (hU : 0 < sarea F.E ptC U) : 0 < sarea F.E T U := by
  have e : sarea F.E T U = T.1 * sarea F.E ptC U - U.1 * sarea F.E ptC T := by unfold E ptC ptE sarea; ring
  linarith only [e, mul_pos (F.central_x_positive ht) hU, mul_nonpos_of_nonneg_of_nonpos hu.1 hT.le]

theorem pXY : 0 < sarea F.P F.X F.Y := by
  obtain ⟨-, -, -, -, -, -, -, -, bxy, -, dxy, -, -⟩ := mesh_ccw F.dbc_pos F.mesh
  have e : sarea ptD F.B F.X * sarea F.P F.X F.Y =
      sarea ptD F.P F.X * sarea F.B F.X F.Y + sarea ptD F.X F.Y * sarea F.P F.B F.X := by
    unfold sarea
    ring
  by_contra! hn
  have x : 0 < sarea ptD F.B F.X := F.centralX.1
  linarith only [e, mul_nonpos_of_nonneg_of_nonpos x.le hn,
    mul_pos (F.dP_central F.centralX) bxy, mul_pos dxy (F.pB_central F.centralX)]

theorem pXZ (h : QuadCuts F) : 0 < sarea F.P F.X F.Z := by
  obtain ⟨-, -, -, -, -, -, -, dzx, -, -, -, -, czx⟩ := mesh_ccw F.dbc_pos F.mesh
  have e : sarea ptC ptD F.Z * sarea F.P F.X F.Z =
      sarea ptD F.P F.Z * sarea ptC F.Z F.X - sarea ptD F.Z F.X * sarea ptC F.P F.Z := by
    unfold sarea
    ring
  by_contra! hn
  linarith only [e, mul_nonpos_of_nonneg_of_nonpos F.centralZ.2.2.le hn,
    mul_pos (F.dP_central F.centralZ) czx, mul_neg_of_pos_of_neg dzx h.cpZ]

/-- Four catalogued leaves are clustered in the same fan of DPC. -/
theorem impossible_cluster (H : QuadCuts F) (hx : sarea ptC F.P F.X < 0) (hp : sarea F.P F.Y F.Z < 0) :
    False := by
  have xI := F.central_in_DPC F.centralX hx
  have yI := F.central_in_DPC F.centralY H.cpY
  have zI := F.central_in_DPC F.centralZ H.cpZ
  obtain ⟨-, -, -, -, -, cyx, -, -, -, cyz, -, -, -⟩ := mesh_ccw F.dbc_pos F.mesh
  have xF : InTriangle F.X F.P ptC F.Y := by
    refine ⟨xI.2.1, cyx, ?_⟩
    rw [sarea_cycle F.X F.Y F.P, sarea_cycle F.P F.X F.Y]
    exact F.pXY
  have zF : InTriangle F.Z F.P ptC F.Y := by
    refine ⟨zI.2.1, cyz, ?_⟩
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hp
  have hdist : ¬ Distributed ptD F.P ptC F.X F.Y F.Z :=
    fun hd => hd.2.2.2.2.1.2.1 ⟨Or.inl zF, Or.inl xF⟩
  have hm : (93 / 2000 : ℝ) ≤ minTriangleArea ![ptD, F.P, ptC, F.X, F.Y, F.Z] :=
    min_sub F.floor _ ![0, 4, 1, 5, 6, 7] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have b := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl xI) (Or.inl yI) (Or.inl zI) hdist
  rw [triangleArea_eq, abs_of_pos F.dPC,
    show sarea ptD F.P ptC = 1 - F.P.2 by unfold ptD ptC sarea; ring] at b
  linarith only [b, hm, F.P_square.2.2.1]

/-- The fifth immediate exclusion follows from the Plücker identity at Y. -/
theorem impossible_exterior (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B) (H : LeftBounds F)
    (hE : 0 < sarea F.E F.Y F.Z) (hP : sarea F.P F.Y F.Z < 0) : False := by
  obtain ⟨-, -, -, dzy, -, -, -, -, -, -, -, -, -⟩ := mesh_ccw F.dbc_pos F.mesh
  have e : -(sarea ptD F.E F.Y * sarea F.P F.Y F.Z) + sarea ptD F.P F.Y * sarea F.E F.Y F.Z +
      sarea ptD F.Z F.Y * sarea F.E F.P F.Y = 0 := by
    unfold sarea
    ring
  linarith only [e, mul_neg_of_pos_of_neg (F.dE_central F.centralY) hP,
    mul_pos (F.dP_central F.centralY) hE, mul_pos dzy (F.eP_central shape H F.centralY)]

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame
