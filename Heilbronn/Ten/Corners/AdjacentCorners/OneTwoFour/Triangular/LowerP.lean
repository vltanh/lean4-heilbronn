module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.LowerPGeometry
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy

/-!
# The lower central point cannot be below EC
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII
open Nine.QuadrilateralHull (ConvexQuad InClosedQuad quadArea)

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame}

theorem z_in_e_r_p (M : Placement F) (below : sarea F.E F.C F.P < 0) :
    InTriangle (Z F) F.E (R F) F.P := by
  have p := p_in_e_r_c M below
  have x := x_in_e_r_c M.mesh
  have z := z_in_e_r_c M.mesh
  have floor := min_sub F.ordinary_floor ![F.E, R F, F.C, F.P, X F, Z F] ![2, 6, 1, 4, 7, 9]
    (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have dist : Distributed F.E (R F) F.C F.P (X F) (Z F) := by
    by_contra h
    have cap := triangleArea_le_half_of_mem_unitSquare F.E (R F) F.C
      ⟨by rfl, by norm_num [Frame.E, ptE], F.left_pos.le, F.left_lt.le⟩ (F.right_mem 0)
      (by norm_num [Frame.C, ptC, unitSquare])
    have lb := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl p) (Or.inl x) (Or.inl z) h
    linarith only [cap, lb, floor]
  rcases fan_cases p z (F.nonzero 4 2 9 (by decide) (by decide) (by decide))
    (F.nonzero 4 6 9 (by decide) (by decide) (by decide))
    (F.nonzero 4 1 9 (by decide) (by decide) (by decide)) with h | h | h
  · exact h
  · exact (dist.2.2.2.1.2.1 ⟨Or.inl (inTri_trans (occupancies M.mesh).x_rc_z h), Or.inl h⟩).elim
  · have sg := positive_at_interior (V := F.B) (W := F.C) (inTri_rot h) (b_c_e_pos F) F.p_central.2.1.le
      (by rw [sarea_self₂₃])
    exact ((F.right_sign 3).not_gt sg).elim

theorem e_b_r_p_quad (M : Placement F) (below : sarea F.E F.C F.P < 0) :
    Nine.QuadrilateralHull.ConvexQuad F.E F.B (R F) F.P ∧
      InClosedQuad (Y F) F.E F.B (R F) F.P ∧ InClosedQuad (Z F) F.E F.B (R F) F.P := by
  have yin := y_in_e_b_r M below
  have zin := z_in_e_r_p M below
  have h1 : 0 < sarea F.E F.B (R F) := e_b_right F 0
  have h2 := b_r_central F.p_central
  have h3 : 0 < sarea (R F) F.P F.E := by
    rw [sarea_cycle F.E (R F) F.P]
    exact (p_in_e_r_c M below).1
  have h4 : 0 < sarea F.P F.E F.B := by
    rw [← sarea_cycle F.P F.E F.B]
    exact e_b_central F.p_central F.p_mem
  have rpb : 0 < sarea (R F) F.P F.B := by rwa [sarea_cycle F.B (R F) F.P]
  have per : 0 < sarea F.P F.E (R F) := by rwa [sarea_cycle (R F) F.P F.E]
  have ebr : 0 < sarea F.B (R F) F.E := by rwa [sarea_cycle F.E F.B (R F)]
  have ebp : 0 < sarea F.E F.B F.P := e_b_central F.p_central F.p_mem
  refine ⟨⟨h1, h2, h3, h4⟩, ⟨yin.1.le, yin.2.1.le, ?_, ?_⟩, ⟨?_, ?_, zin.2.1.le, zin.2.2.le⟩⟩
  · exact (positive_at_interior yin h3 rpb.le (by rw [sarea_self₁₃])).le
  · exact (positive_at_interior (inTri_rot yin) h4 per.le (by rw [sarea_self₂₃])).le
  · exact (positive_at_interior (inTri_rot zin) h1 ebp.le (by rw [sarea_self₁₃])).le
  · exact (positive_at_interior zin ebr (by rw [sarea_self₂₃]) h2.le).le

theorem below_cut_bottom (M : Placement F) (below : sarea F.E F.C F.P < 0) :
    (13 / 100 : ℝ) < F.b ∧ (2697 / 9070 : ℝ) < F.l := by
  have hy := fan_floor F 2 3 6 8 (y_in_e_b_r M below)
  change 3 * σ ≤ sarea F.E F.B (R F) at hy
  rw [e_b_formula] at hy
  have v := mul_lt_mul_of_pos_left (coordinates M.mesh).r_height F.bottom_pos
  have r := mul_le_mul_of_nonneg_left (show (R F).1 - F.b ≤ 1 - F.b by
    have h : (R F).1 ≤ 1 := (F.right_mem 0).2.1
    linarith only [h]) F.left_pos.le
  have hl : (2697 / 9070 : ℝ) < F.l := by
    by_contra! h
    have k := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr F.bottom_lt.le)
    linarith only [hy, v, r, k, F.bottom_floor]
  have hb : (13 / 100 : ℝ) < F.b := by
    by_contra! h
    have k := mul_le_mul h (show 1 - F.l ≤ (1 - 2697 / 9070 : ℝ) by linarith only [hl])
      (sub_nonneg.mpr F.left_lt.le) (by norm_num)
    linarith only [F.bq_floor, k]
  exact ⟨hb, hl⟩

theorem e_b_r_p_cap (M : Placement F) (below : sarea F.E F.C F.P < 0) :
    2 * quadArea F.E F.B (R F) F.P < 721 / 1000 := by
  let T := 1 - (Y F).2
  let L := sarea F.D F.B (Y F)
  let d := sarea F.D F.B F.P
  let c := F.l - (R F).2
  let A := (R F).1 - F.b * c
  let W := 2 * quadArea F.E F.B (R F) F.P
  let cap : ℝ := 721 / 1000
  have bot := below_cut_bottom M below
  have g := coordinates M.mesh
  have k := right_complement M.mesh
  have T0 : 0 ≤ T := sub_nonneg.mpr (F.right_mem 2).2.2.2
  have yt : (Y F).2 < 161 / 1000 := by
    have h := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ (87 / 100 : ℝ) by linarith only [bot.1]) T0
    change (1 - F.b) * T ≤ (87 / 100 : ℝ) * T at h
    change (157 / 20 : ℝ) * σ ≤ (1 - F.b) * T at k
    unfold T at *
    linarith only [k, h]
  have Tlow : (839 / 1000 : ℝ) < T := by unfold T; linarith only [yt]
  have cpos : 0 < c := by unfold c; linarith only [bot.2, g.r_height]
  have cc : c ≤ 19 / 40 := by
    have hv : 0 ≤ (R F).2 := (F.right_mem 0).2.2.1
    unfold c
    linarith only [l_cap M.mesh, hv]
  have r1 : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  have rlo : (9 / 10 : ℝ) ≤ (R F).1 := by linarith only [g.r_floor, F.bottom_floor]
  have Apos : 0 < A := by
    have h := mul_le_mul_of_nonneg_left cc F.bottom_pos.le
    unfold A
    linarith only [h, rlo, b_cap M.mesh]
  have Lpos : 0 < L := d_b_right F 2
  have Leq : L = (Y F).1 - F.b * T := d_b_formula _ _
  have deq : d = F.P.1 - F.b * (1 - F.P.2) := d_b_formula _ _
  have dlow : σ ≤ d := F.signed 0 3 4 F.p_central.1
  have edge : σ ≤ L * (1 - F.P.2) - T * d := by
    have e := F.signed 0 4 8 (by
      change 0 < sarea F.D F.P (Y F)
      rw [sarea_cycle (Y F) F.D F.P]
      exact M.lower.2.2)
    change σ ≤ sarea F.D F.P (Y F) at e
    rw [Leq, deq]
    unfold Frame.D ptD sarea at e
    unfold T
    linarith only [e]
  have W_eq : W = A * F.P.2 + c * d := by
    unfold W A c quadArea Frame.E Frame.B ptE ptB sarea
    rw [deq]
    ring
  have atc : 0 ≤ A * T - c * L := by
    have eq : A * T - c * L = (R F).1 * T - c * (Y F).1 := by rw [Leq]; unfold A; ring
    have h := mul_le_mul rlo (show (4 / 5 : ℝ) ≤ T by linarith only [Tlow])
      (by norm_num : 0 ≤ (4 / 5 : ℝ)) (F.right_mem 0).1
    have h' := mul_le_mul cc g.y_x_cap (F.right_mem 2).1 (by norm_num : 0 ≤ (19 / 40 : ℝ))
    rw [eq]
    linarith only [h, h']
  have e1 := mul_le_mul_of_nonneg_left edge Apos.le
  have e2 := mul_le_mul_of_nonneg_right dlow atc
  have n : L * W ≤ A * (L - σ * (1 + T)) + c * σ * L := by
    rw [W_eq]
    linarith only [e1, e2]
  have Lhi : L ≤ 61193 / 100000 := by
    have hh := mul_le_mul bot.1.le Tlow.le (by norm_num : 0 ≤ (839 / 1000 : ℝ)) F.bottom_pos.le
    rw [Leq]
    linarith only [hh, g.y_x_cap]
  have h1 : L - σ * (1 + T) < cap * L := by unfold cap; linarith only [Lhi, Tlow]
  have h2 : σ < F.b * cap := by unfold cap; linarith only [bot.1]
  have p1 := mul_lt_mul_of_pos_left h1 Apos
  have p2 := mul_le_mul_of_nonneg_right h2.le (mul_nonneg cpos.le Lpos.le)
  have p3 := mul_le_mul_of_nonneg_right r1 (mul_nonneg (show 0 ≤ cap by norm_num [cap]) Lpos.le)
  have conv : L * W < L * cap := by
    unfold A cap at *
    linarith only [n, p1, p2, p3]
  exact lt_of_mul_lt_mul_left conv Lpos.le

/-- The below-EC cut gives a quadrilateral too small for its two interior labels. -/
theorem lower_p_exclusion (M : Placement F) (below : sarea F.E F.C F.P < 0) : False := by
  obtain ⟨quad, y, z⟩ := e_b_r_p_quad M below
  have floor : σ / 2 ≤ minTriangleArea ![F.E, F.B, R F, F.P, Y F, Z F] := by
    have hm : σ / 2 ≤ minTriangleArea F.vertices := by norm_num; exact F.ordinary_floor
    exact min_sub hm _ ![2, 3, 6, 4, 8, 9] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have h := QuadrilateralOccupancy.twoInteriorPoints quad y z floor
  linarith only [h, e_b_r_p_cap M below]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
