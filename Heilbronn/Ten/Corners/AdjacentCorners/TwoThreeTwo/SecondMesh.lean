module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.TriangleCut
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Chamber

/-!
# The distributed mesh above EC in the triangular-left branch
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

variable (F : Frame)

theorem p_horizontal_floor : σ ≤ F.P.1 := by
  have k := F.signed 0 2 4 F.dEP
  change σ ≤ sarea ptD F.E F.P at k
  rw [show sarea ptD F.E F.P = (1 - F.l) * F.P.1 by unfold ptD E ptE sarea; ring] at k
  linarith only [k, mul_nonneg F.left_pos.le F.P_square.1]

theorem dbp_floor : σ ≤ F.b * (1 - F.P.2) - F.P.1 := by
  have k := F.signed 3 0 4 (by change 0 < sarea F.B ptD F.P; rw [sarea_swap₁₂]; exact neg_pos.mpr F.left)
  change σ ≤ sarea F.B ptD F.P at k
  rwa [show sarea F.B ptD F.P = F.b * (1 - F.P.2) - F.P.1 by unfold B ptB ptD sarea; ring] at k

theorem pB_central {T : Point} (h : IsCentral F.b T) : 0 < sarea F.P F.B T := by
  have e : 0 ≤ sarea F.P F.B ptD := by
    rw [sarea_cycle ptD F.P F.B, sarea_swap₂₃]
    exact neg_nonneg.mpr F.left.le
  have c : 0 < sarea F.P F.B ptC := by
    rw [sarea_cycle ptC F.P F.B, sarea_cycle F.B ptC F.P]
    exact F.bCP
  exact line_pos h e (sarea_self₂₃ _ _).ge c

theorem y_highest : F.X.2 < F.Y.2 ∧ F.Z.2 < F.Y.2 := by
  have h (T : Point) (hT : InTriangle F.Y ptC ptD T) : T.2 < F.Y.2 := by
    have e : sarea ptD T F.Y + sarea T ptC F.Y = F.Y.2 - T.2 := by unfold ptD ptC sarea; ring
    linarith only [e, hT.2.1, hT.2.2]
  exact ⟨h F.X F.mesh_y_near_DX, h F.Z F.mesh_y_near_DZ⟩

theorem p_below_y : F.P.2 < F.Y.2 := by
  by_contra! hn
  have cap : sarea F.B ptC F.P ≤ 1 - 3 * σ := by
    rw [show sarea F.B ptC F.P = 1 - F.P.1 - (1 - F.b) * (1 - F.P.2) by
      unfold B ptB ptC sarea; ring]
    have m := mul_le_mul_of_nonneg_right (show F.b ≤ 1 - F.b by linarith only [F.bottom_half])
      (sub_nonneg.mpr F.P_square.2.2.2)
    linarith only [m, F.dbp_floor, F.p_horizontal_floor]
  have inside (T : Point) (h : IsCentral F.b T) (hp : T.2 ≤ F.P.2)
      (hne : sarea ptC F.P T ≠ 0) : InTriangle T F.B ptC F.P := by
    refine ⟨h.2.1, ?_, F.pB_central h⟩
    rcases hne.lt_or_gt with h₁ | h₁
    · exfalso
      have ep : 0 < sarea F.P ptC T := by rw [sarea_swap₁₂]; exact neg_pos.mpr h₁
      have e : sarea ptD F.P T + sarea F.P ptC T = T.2 - F.P.2 := by unfold ptD ptC sarea; ring
      linarith only [e, ep, hp, F.dP_central h]
    · exact h₁
  have hx := F.nonzero 1 4 5 (by decide) (by decide) (by decide)
  have hy := F.nonzero 1 4 6 (by decide) (by decide) (by decide)
  have hz := F.nonzero 1 4 7 (by decide) (by decide) (by decide)
  have hX := inside F.X F.centralX (F.y_highest.1.le.trans hn) hx
  have hY := inside F.Y F.centralY hn hy
  have hZ := inside F.Z F.centralZ (F.y_highest.2.le.trans hn) hz
  have hcost := F.three_inside 3 1 4 5 6 7 hX hY hZ (by decide) (by decide) (by decide)
  change (4427 / 500 : ℝ) * σ ≤ sarea F.B ptC F.P at hcost
  linarith only [hcost, cap]

private theorem no_in_top_fan {T : Point} (hu : T.2 ≤ F.Y.2) :
    ¬ InTriangle T ptC ptD F.Y := by
  intro h
  have e : sarea ptD F.Y T + sarea F.Y ptC T = T.2 - F.Y.2 := by
    unfold ptD ptC sarea; ring
  linarith only [hu, e, h.2.1, h.2.2]

/-- The orientation of the second mesh fixes the EPZ sign. -/
theorem second_mesh (hp : InTriangle F.P ptD F.E F.B) : MeshLabelled ptD F.E ptC F.Z F.Y F.P := by
  obtain ⟨ep, -, ey, ez⟩ := F.triangle_cut hp
  have pI : InTriangle F.P ptD F.E ptC := (F.cut_in hp 4 (by decide)).1 ep
  have yI := (F.central_cut F.centralY).1 ey
  have zI := (F.central_cut F.centralZ).1 ez
  have hmin : τ ≤ minTriangleArea ![ptD, F.E, ptC, F.Z, F.Y, F.P] :=
    min_sub F.floor _ ![0, 2, 1, 7, 6, 4] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hdist : Distributed ptD F.E ptC F.Z F.Y F.P := by
    by_contra hn
    have k := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl zI) (Or.inl yI) (Or.inl pI) hn
    rw [triangleArea_eq, abs_of_pos F.dEC_pos, F.dEC] at k
    linarith only [k, hmin, F.left_pos]
  have pCut := fan_cases yI pI (F.nonzero 6 0 4 (by decide) (by decide) (by decide))
    (F.nonzero 6 2 4 (by decide) (by decide) (by decide)) (F.nonzero 6 1 4 (by decide) (by decide) (by decide))
  have zCut := fan_cases yI zI (F.nonzero 6 0 7 (by decide) (by decide) (by decide))
    (F.nonzero 6 2 7 (by decide) (by decide) (by decide)) (F.nonzero 6 1 7 (by decide) (by decide) (by decide))
  have pY := F.no_in_top_fan F.p_below_y.le
  have zY := F.no_in_top_fan F.y_highest.2.le
  rcases pCut with p | p | p <;> rcases zCut with z | z | z
  · exact (hdist.2.2.2.2.1.1 ⟨Or.inl p, Or.inl z⟩).elim
  · exact meshLabelled_of_distributed _ _ _ _ _ _ F.dEC_pos hdist
      (lt_of_lt_of_le (by norm_num) hmin) (Or.inl p) (Or.inl z)
  · exact (zY z).elim
  · have hmin' : τ ≤ minTriangleArea ![ptD, F.E, ptC, F.P, F.Y, F.Z] :=
      min_sub F.floor _ ![0, 2, 1, 4, 6, 7] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
    have rev : Distributed ptD F.E ptC F.P F.Y F.Z :=
      Nine.CornerFamilies.distributed_cyc (Nine.CornerFamilies.distributed_swap hdist)
    have hm := meshLabelled_of_distributed _ _ _ _ _ _ F.dEC_pos rev
      (lt_of_lt_of_le (by norm_num) hmin') (Or.inl z) (Or.inl p)
    obtain ⟨-, -, -, -, -, -, -, dZP, -, -, -, -, -⟩ := mesh_ccw F.dEC_pos hm
    rw [sarea_swap₂₃ ptD F.P F.Z] at dZP
    exact (lt_asymm (neg_pos.mp dZP) (F.dP_central F.centralZ)).elim
  · exact (hdist.2.2.2.2.1.2.1 ⟨Or.inl p, Or.inl z⟩).elim
  · exact (zY z).elim
  all_goals exact (pY p).elim

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame
