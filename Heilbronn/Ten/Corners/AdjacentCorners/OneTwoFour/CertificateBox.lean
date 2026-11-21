module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.Certificate

/-!
# Rescaling a rational box onto the checker coordinates
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.CertificateBox

open Cert Cert.Expr

variable {n : ℕ}

def coord (box : Fin n → ℚ × ℚ) (i : Fin n) : Expr :=
  k (box i).1 + k ((box i).2 - (box i).1) * v i.val

def scale (box : Fin n → ℚ × ℚ) (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then
    let j : Fin n := ⟨i, h⟩
    (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ)
  else 0

theorem scale_mem (box : Fin n → ℚ × ℚ) (w : Fin n → ℝ)
    (hwidth : ∀ j, (box j).1 < (box j).2)
    (h : ∀ j, (box j).1 ≤ w j ∧ w j ≤ (box j).2) (i : ℕ) :
    0 ≤ scale box w i ∧ scale box w i ≤ 1 := by
  unfold scale
  split
  · rename_i hi
    let j : Fin n := ⟨i, hi⟩
    have hb : 0 < ((box j).2 : ℝ) - (box j).1 := sub_pos.mpr (by exact_mod_cast hwidth j)
    have hP := h j
    change 0 ≤ (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ) ∧
      (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ) ≤ 1
    exact ⟨div_nonneg (sub_nonneg.mpr hP.1) hb.le, (div_le_iff₀ hb).mpr (by linarith only [hP.2])⟩
  · norm_num

theorem eval_coord (box : Fin n → ℚ × ℚ) (w : Fin n → ℝ)
    (hwidth : ∀ j, (box j).1 < (box j).2) (i : Fin n) :
    (coord box i).eval (scale box w) = w i := by
  have hd : (((box i).2 : ℝ) - (box i).1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast hwidth i)).ne'
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    scale, dite_eq_left i.isLt, Fin.eta]
  field_simp
  ring

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.CertificateBox
