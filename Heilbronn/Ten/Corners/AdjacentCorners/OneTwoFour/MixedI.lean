module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedIConstraints
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedITable

/-!
# Exclusion of the mixed I+II right support pair
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI

open Cert Cert.Expr

variable {F : Frame} {S : Support F} {N : Normal S} (M : PhysicalPair N false)

def raw : Fin 6 → ℝ := ![F.b, F.l, S.H.1, M.P.1, M.P.2, depth M]

theorem raw_bounds (i : Fin 6) : (box i).1 ≤ raw M i ∧ raw M i ≤ (box i).2 := by
  fin_cases i <;> norm_num [box, raw]
  · constructor <;> linarith only [N.bottom_large, M.bottom_small]
  · exact ⟨(left_lower M).le, (left_upper M).le⟩
  · constructor <;> linarith only [contact_x_lower M, contact_x_upper M]
  · constructor
    · linarith only [p_x_lower M]
    · linarith only [right_gap M, contact_x_upper M]
  · constructor
    · linarith only [p_y_lower M]
    · linarith only [p_y_upper M]
  · constructor <;> linarith only [depth_lower M, depth_upper M]

private def z : ℕ → ℝ := CertificateBox.scale box (raw M)

private theorem eval_coord (i : Fin 6) : (coord i).eval (z M) = raw M i :=
  CertificateBox.eval_coord box (raw M) box_width i

private theorem affine_nonneg (i : Fin 15) : 0 ≤ (Factor.affine i).expression.eval (z M) := by
  by_cases hi : i.val < 12
  · by_cases h : i.val % 2 = 0
    · simp only [Factor.expression, dite_eq_left hi, ite_eq_left h, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_bounds M _).1
    · simp only [Factor.expression, dite_eq_left hi, ite_eq_right h, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_bounds M _).2
  · have cases : i = 12 ∨ i = 13 ∨ i = 14 := by
      have hi' : i.val < 15 := i.isLt
      exact Or.imp Fin.ext (Or.imp Fin.ext Fin.ext) (by simp; omega)
    rcases cases with rfl | rfl | rfl <;>
      norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    · linarith only [contact_depth M]
    · linarith only [right_gap M]
    · linarith only [depth_gap M]

private theorem metric_nonneg (f : Factor) : 0 ≤ f.expression.eval (z M) := by
  cases f with
  | affine i => exact affine_nonneg M i
  | relation p =>
    have hd : depth M = M.P.1 - F.b - (1 - F.b) * M.P.2 := F.right_area M.P
    cases p <;> norm_num [Factor.expression, eval_coord, raw] <;> linarith only [hd]
  | bottom =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [F.bq_floor]
  | edge =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [epb M]
  | diagonal =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [ehp M]
  | gap =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [diagonal_gap M]
  | top =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [top_contact_flat M]
  | weighted =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [weighted_flat M]
  | product =>
    norm_num [Factor.expression, eval_coord, threshold, raw, eval_ofNat]
    linarith only [py M]

/-- The physical I+II orientation contradicts the fixed quartic row. -/
theorem exclusion (M : PhysicalPair N false) : False :=
  table_false (z M) (CertificateBox.scale_mem box (raw M) box_width (raw_bounds M)) (metric_nonneg M)

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI
