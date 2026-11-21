module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.TrianglePlacement
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.TriangleTable

/-!
# Exclusion of the triangular-left hull
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies Cert Cert.Expr TriangleTable

local notation "σ" => ((93 : ℝ) / 1000)

namespace Frame

variable (F : Frame)

private def raw : Fin 8 → ℝ := ![F.b, F.l, F.P.1, F.P.2, F.X.1, F.X.2, F.Z.1, F.Z.2]

private theorem raw_mem (h : TriangleBox F) (i : Fin 8) : (box i).1 ≤ raw F i ∧ raw F i ≤ (box i).2 := by
  fin_cases i <;> norm_num [box, raw]
  exacts [h.bottom, ⟨h.left.1, by linarith only [h.left.2]⟩,
    ⟨h.p_horizontal.1, by linarith only [h.p_horizontal.2]⟩,
    by exact ⟨by linarith only [h.p_vertical.1], by linarith only [h.p_vertical.2]⟩,
    by exact ⟨by linarith only [h.x_horizontal.1], by linarith only [h.x_horizontal.2]⟩,
    ⟨by linarith only [h.x_vertical.1], h.x_vertical.2⟩,
    by exact ⟨by linarith only [h.z_horizontal.1], by linarith only [h.z_horizontal.2]⟩,
    ⟨by linarith only [h.z_vertical.1], h.z_vertical.2⟩]

private def scaled (i : ℕ) : ℝ :=
  if h : i < 8 then
    let j : Fin 8 := ⟨i, h⟩
    (raw F j - (box j).1) / ((box j).2 - (box j).1 : ℝ)
  else 0

private theorem width_pos (i : Fin 8) : (box i).1 < (box i).2 := by fin_cases i <;> decide +kernel

private theorem scaled_mem (h : TriangleBox F) : ∀ i, 0 ≤ scaled F i ∧ scaled F i ≤ 1 := by
  intro i
  unfold scaled
  split
  · rename_i hi
    let j : Fin 8 := ⟨i, hi⟩
    have hd : 0 < ((box j).2 : ℝ) - (box j).1 := sub_pos.mpr (by exact_mod_cast width_pos j)
    have hb := raw_mem F h j
    exact ⟨div_nonneg (sub_nonneg.mpr hb.1) hd.le, (div_le_iff₀ hd).mpr (by linarith only [hb.2])⟩
  · norm_num

@[simp] private theorem eval_coord (i : Fin 8) : (coord i).eval (scaled F) = raw F i := by
  have hd : (((box i).2 : ℝ) - (box i).1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast width_pos i)).ne'
  simp only [coord, scaled, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, dite_eq_left i.isLt, Fin.eta]
  field_simp
  ring

private def actual : Fin 7 → Point := ![ptD, ptC, F.E, F.B, F.P, F.X, F.Z]

private theorem eval_point (i : Fin 7) :
    ((point i).1.eval (scaled F), (point i).2.eval (scaled F)) = actual F i := by
  fin_cases i <;> ext <;> simp [point, raw, actual, E, B, ptD, ptC, ptE, ptB]

private theorem eval_tri (i j k : Fin 7) :
    (tri i j k).eval (scaled F) = sarea (actual F i) (actual F j) (actual F k) := by
  simp only [tri, eval_esarea, eval_point]

private theorem triangle_positive_contradiction (left : InTriangle F.P ptD F.E F.B)
    (pxz : 0 < sarea F.P F.X F.Z) : False := by
  have box := F.triangle_box left
  have g := F.triangle_placement left pxz
  have dcp : σ ≤ -sarea ptD ptC F.P := by
    have hs := F.signed 0 4 1 F.dPC
    change σ ≤ sarea ptD F.P ptC at hs
    rwa [sarea_swap₂₃ ptD ptC F.P] at hs
  have bcx : σ ≤ sarea F.B ptC F.X := F.signed 3 1 5 F.centralX.2.1
  have dcx : σ ≤ -sarea ptD ptC F.X := by
    have hs := F.signed 1 0 5 F.centralX.2.2
    change σ ≤ sarea ptC ptD F.X at hs
    rwa [sarea_swap₁₂ ptD ptC F.X] at hs
  have dxz : σ ≤ -sarea ptD F.X F.Z := by
    obtain ⟨-, -, -, -, -, -, -, dzx, -, -, -, -, -⟩ := mesh_ccw F.dbc_pos F.mesh
    have hs := F.signed 0 7 5 dzx
    change σ ≤ sarea ptD F.Z F.X at hs
    rwa [sarea_swap₂₃ ptD F.X F.Z] at hs
  have dpz : σ ≤ sarea ptD F.P F.Z := F.signed 0 4 7 (F.dP_central F.centralZ)
  have cpz : σ ≤ sarea ptC F.P F.Z := F.signed 1 4 7 g.cpz
  have kpx : σ ≤ sarea F.P F.X F.Z := F.signed 4 5 7 pxz
  apply contradiction (scaled F) (scaled_mem F box)
  intro f hf
  rw [names, List.mem_append] at hf
  rcases hf with ha | ht
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    change 0 ≤ (affine i).eval (scaled F)
    unfold affine
    split
    · simp only [eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_mem F box _).1
    · simp only [eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_mem F box _).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    repeat' rcases ht with rfl | ht
    all_goals
      norm_num [Factor.expression, triangle, threshold, eval_tri, actual, quad];
      linarith only [dcp, bcx, dcx, dxz, dpz, cpz, kpx, g.dex, g.dpx, g.bcp, g.cpx, g.quad]

/-- All signs in the triangular-left branch force a triangle below the floor. -/
theorem left_triangle_contradiction (left : InTriangle F.P ptD F.E F.B) : False := by
  obtain ⟨-, -, -, ecz⟩ := F.triangle_cut left
  obtain ⟨-, -, -, -, ezp, -, -, -, -, -, -, -, -⟩ := mesh_ccw F.dEC_pos (F.second_mesh left)
  have epz : sarea F.E F.P F.Z < 0 := by
    rw [sarea_swap₂₃ F.E F.Z F.P]
    exact neg_neg_of_pos ezp
  have n := F.nonzero 4 5 7 (by decide) (by decide) (by decide)
  change sarea F.P F.X F.Z ≠ 0 at n
  rcases n.lt_or_gt with hn | hp
  · exact F.forbidden_chamber ecz epz hn
  · exact triangle_positive_contradiction F left hp

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
