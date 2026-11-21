module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.TwoUpperBounds
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.TwoUpperTable

/-!
# Exclusion of the two-upper cut
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Cert Cert.Expr Nine.CornerFamilies TwoUpperTable
open Nine.TypeII (ptB ptC ptD ptE)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((149 : ℝ) / 20)

variable {F : Frame}

private def raw (F : Frame) : Fin 12 → ℝ :=
  ![F.l, F.b, 1 - (R F).1, (R F).2, (Z F).1, (Z F).2, (X F).1, (X F).2,
    (Y F).1, (Y F).2, F.P.1, F.P.2]

private theorem raw_bounds (M : Placement F) (above : 0 < sarea F.E F.C F.P)
    (up : κ * σ ≤ 1 - F.l) (i : Fin 12) :
    (box i).1 ≤ raw F i ∧ raw F i ≤ (box i).2 := by
  have g := coordinates M.mesh
  have b := bottom_floor_two_upper M.mesh
  have heights := right_height_bound_two_upper M.mesh
  have xz := x_z_height_two_upper M.mesh
  have y := y_bounds_two_upper M up
  fin_cases i <;> norm_num [box, raw, threshold, kLower, gammaLower, bLower]
  · constructor <;> linarith only [left_contact_floor_two_upper M.mesh, left_contact_cap_two_upper M above up]
  · constructor <;> linarith only [b, g.w_bounds.1]
  · exact ⟨(F.right_mem 0).2.1, by linarith only [b, g.r_floor]⟩
  · exact ⟨(F.right_mem 0).2.2.1, heights.1⟩
  · constructor <;> linarith only [g.z_bound, g.z_y_floor, b, g.z_x_cap]
  · constructor <;> linarith only [xz.1.1, xz.1.2]
  · constructor <;> linarith only [g.x_large, g.x_cap, b]
  · constructor <;> linarith only [xz.2.1, xz.2.2]
  · constructor <;> linarith only [y.1, g.y_x_cap]
  · constructor <;> linarith only [y.2, heights.2]
  · constructor <;> linarith only [p_x_box_low M up, p_x_strong_cap M above]
  · exact ⟨(p_y_strong_floor M above).le, by linarith only [p_y_strong_cap M up]⟩

private def z (F : Frame) : ℕ → ℝ := CertificateBox.scale box (raw F)

private theorem eval_coord (F : Frame) (i : Fin 12) : (coord i).eval (z F) = raw F i :=
  CertificateBox.eval_coord box (raw F) box_width i

private def actual (F : Frame) : Fin 9 → Point := ![F.D, F.C, F.E, F.B, F.P, R F, X F, Y F, Z F]

private def label : Fin 9 → Fin 10 := ![0, 1, 2, 3, 4, 6, 7, 8, 9]

private theorem actual_eq (F : Frame) (i : Fin 9) : actual F i = F.vertices (label i) := by
  fin_cases i <;> rfl

private theorem eval_point (F : Frame) (i : Fin 9) :
    ((point i).1.eval (z F), (point i).2.eval (z F)) = actual F i := by
  fin_cases i <;> ext <;> norm_num [point, eval_coord, raw, actual,
    Frame.B, Frame.C, Frame.D, Frame.E, ptB, ptC, ptD, ptE]

private theorem eval_tri (F : Frame) (i j m : Fin 9) :
    (tri i j m).eval (z F) = sarea (actual F i) (actual F j) (actual F m) := by
  simp only [tri, eval_esarea, eval_point]

private theorem signed_nonneg (F : Frame) (dir : Bool) (i j k : Fin 9)
    (h : if dir then 0 < sarea (actual F i) (actual F j) (actual F k)
      else sarea (actual F i) (actual F j) (actual F k) < 0) :
    0 ≤ (signed dir i j k).eval (z F) := by
  cases dir
  · norm_num [signed, eval_tri, threshold, actual_eq] at *
    have ht := F.signed (label j) (label i) (label k) (by rw [sarea_swap₁₂]; exact neg_pos.mpr h)
    rw [sarea_swap₁₂] at ht
    linarith only [ht]
  · norm_num [signed, eval_tri, threshold, actual_eq] at *
    linarith only [F.signed (label i) (label j) (label k) h]

private theorem affine_nonneg (M : Placement F) (above : 0 < sarea F.E F.C F.P)
    (up : κ * σ ≤ 1 - F.l) (i : Fin 31) : 0 ≤ (affine i).eval (z F) := by
  by_cases hi : i.val < 24
  · by_cases h : i.val % 2 = 0
    · simp only [affine, dite_eq_left hi, ite_eq_left h, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_bounds M above up _).1
    · simp only [affine, dite_eq_left hi, ite_eq_right h, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_bounds M above up _).2
  · have e : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by
      have hi' : i.val < 31 := i.isLt
      apply Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext Fin.ext)))))
      simp
      omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [affine, eval_coord, raw, threshold]
    · linarith only [p_y_minus_x above]
    · linarith only [up]
    · linarith only [(coordinates M.mesh).r_height]
    · linarith only [(right_height_caps M.mesh).2]
    · linarith only [(right_height_caps M.mesh).1]
    · linarith only [(coordinates M.mesh).y_height]
    · linarith only [p_y_strong_cap M up]

private theorem signed_factors (M : Placement F) (above : 0 < sarea F.E F.C F.P)
    (up : κ * σ ≤ 1 - F.l) : ∀ e ∈ factors, 0 ≤ e.eval (z F) := by
  intro e he
  rw [factors, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact affine_nonneg M above up i
  obtain ⟨-, rcx, cbz, -, -, -, yxz, byx, rxz, -, bxz, rzy, cyx⟩ := mesh_ccw (outer_pos F) M.mesh
  have a : 0 < sarea F.C F.E (Z F) := by rw [sarea_swap₁₂]; exact neg_pos.mpr (right_below_e_c F 3)
  have b : sarea F.C F.E F.P < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos above
  have c : sarea F.C (R F) (X F) < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos rcx
  have d : sarea F.C (X F) (Y F) < 0 := by rw [sarea_swap₂₃]; exact neg_neg_of_pos cyx
  have e₁ : sarea F.B (Z F) (X F) < 0 := by rw [sarea_swap₂₃]; exact neg_neg_of_pos bxz
  have e₂ : sarea F.B (X F) (Y F) < 0 := by rw [sarea_swap₂₃]; exact neg_neg_of_pos byx
  have g : sarea (R F) (Z F) (X F) < 0 := by rw [sarea_swap₂₃]; exact neg_neg_of_pos rxz
  have h : 0 < sarea (R F) (Z F) F.P := by rw [sarea_cycle F.P (R F) (Z F)]; exact p_r_z M above
  have i : sarea (R F) (Y F) F.P < 0 := by rw [sarea_cycle F.P (R F) (Y F)]; exact pr_y_neg M above
  have j : sarea (Z F) (X F) (Y F) < 0 := by rw [sarea_swap₁₃]; exact neg_neg_of_pos yxz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signed_nonneg F true 0 2 3 F.dEB
  · exact signed_nonneg F true 0 3 4 F.p_central.1
  · exact signed_nonneg F false 0 5 4 (d_r_p_neg M)
  · exact signed_nonneg F true 1 2 8 a
  · exact signed_nonneg F false 1 2 4 b
  · exact signed_nonneg F true 1 3 8 cbz
  · exact signed_nonneg F false 1 5 6 c
  · exact signed_nonneg F false 1 6 7 d
  · exact signed_nonneg F true 2 3 7 (e_b_right F 2)
  · exact signed_nonneg F true 2 3 4 (e_b_central F.p_central F.p_mem)
  · exact signed_nonneg F false 2 8 6 (e_z_x_neg M up)
  · exact signed_nonneg F true 2 8 4 (e_right_p F 3 above)
  · exact signed_nonneg F false 3 8 6 e₁
  · exact signed_nonneg F false 3 6 7 e₂
  · exact signed_nonneg F false 5 8 6 g
  · exact signed_nonneg F true 5 8 7 rzy
  · exact signed_nonneg F true 5 8 4 h
  · exact signed_nonneg F false 5 7 4 i
  · exact signed_nonneg F false 8 6 7 j
  · exact signed_nonneg F true 0 7 8 M.middle.1
  · exact signed_nonneg F true 0 8 6 (d_z_x M)
  · exact signed_nonneg F true 0 4 7 (d_p_y M)
  · exact signed_nonneg F true 4 7 8 (p_y_z M)
  · exact signed_nonneg F true 4 8 6 (p_z_x M above)
  · norm_num [outerBudget, eval_tri, actual, threshold, gammaLower]
    have lo := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ)
    linarith only [lo, (area_bounds M.mesh).outer]
  · norm_num [baseComplement, eval_tri, actual, threshold, gammaLower]
    have lo := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ)
    linarith only [lo, (area_bounds M.mesh).capZ]

/-- The last EC cut contradicts the fixed cubic in the manuscript. -/
theorem two_upper_exclusion (M : Placement F) (aboveP : 0 < sarea F.E F.C F.P)
    (aboveQ : 0 < sarea F.E F.C F.Q) : False := by
  have up := both_upper_gap aboveP aboveQ
  exact table_false (z F) (CertificateBox.scale_mem box (raw F) box_width (raw_bounds M aboveP up))
    (signed_factors M aboveP up)

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
