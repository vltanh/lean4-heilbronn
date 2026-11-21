module

public import Heilbronn.Common.Bernstein
public import Heilbronn.Common.CertNotation

/-! The two Bernstein positivity checks for the convex top-pair branch. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Cert Expr

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (823/1000 : ℝ)

/-- The rational box used by the two Bernstein checks. -/
def anchorBox : List (ℚ × ℚ) := [(823/1000,227/250),(93/1000,823/1000),(93/1000,823/1000)]

def multipliedA : Expr :=
  v 0 - k (823/1000) + v 0 * v 2 - k (1000/823) * v 0 * v 1 * v 2

def upperU : Expr := 1 - v 0 + v 1 - k (1000/823) * v 1 * v 2

def multipliedDelta : Expr :=
  v 0 * (k (1000/823) * v 1 * v 2 - 1 + v 0 - k (823/1000)) + k (823/1000)

def exprE1 : Expr :=
  k (2*(93/1000)) * (multipliedA + v 0 * upperU) - multipliedA * upperU

def exprE2 : Expr :=
  k (8*(93/1000)) * multipliedDelta - multipliedA * upperU +
    k (93/1000) * (multipliedA + v 0 * upperU)

set_option maxRecDepth 8192 in
theorem checkE1 : bernsteinBoxCheck exprE1 anchorBox [2,4,5] 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem checkE2 : bernsteinBoxCheck exprE2 anchorBox [3,2,4] 1 = true := by decide +kernel

/-- The manuscript's two strict inequalities on the product-boundary anchor box. -/
theorem bernstein_slacks {h u w : ℝ} (hh : ρ ≤ h ∧ h ≤ 227/250)
    (hu : s ≤ u ∧ u ≤ ρ) (hw : s ≤ w ∧ w ≤ ρ) :
    let A := 1-ρ/h+w-u*w/ρ
    let U := 1-h+u-u*w/ρ
    let Δ := u*w/ρ-1+h+ρ/h-ρ
    0 < 2*s*(A+U)-A*U ∧ 0 < 8*s*Δ-A*U+s*(A+U) := by
  dsimp only
  let p : ℕ → ℝ := fun j => if j = 0 then h else if j = 1 then u else w
  have hp : ∀ i (hi : i < anchorBox.length), ((anchorBox[i]).1 : ℝ) ≤ p i ∧ p i ≤ (anchorBox[i]).2 := by
    intro i hi
    rcases i with _ | _ | _ | i
    · simpa [anchorBox,p] using hh
    · simpa [anchorBox,p] using hu
    · simpa [anchorBox,p] using hw
    · simp [anchorBox] at hi
      omega
  have h₁ := bernsteinBoxCheck_sound checkE1 p hp
  have h₂ := bernsteinBoxCheck_sound checkE2 p hp
  have hpos : 0 < h := (by norm_num : (0 : ℝ) < ρ).trans_le hh.1
  have hd : h ≠ 0 := hpos.ne'
  have eA : multipliedA.eval p = h*(1-ρ/h+w-u*w/ρ) := by
    norm_num [multipliedA,p]
    field_simp [hd]
  have eU : upperU.eval p = 1-h+u-u*w/ρ := by
    norm_num [upperU,p]
    ring
  have eD : multipliedDelta.eval p = h*(u*w/ρ-1+h+ρ/h-ρ) := by
    norm_num [multipliedDelta,p]
    field_simp [hd]
    ring
  constructor
  · apply pos_of_mul_pos_right _ hpos.le
    have he : exprE1.eval p = h*(2*s*((1-ρ/h+w-u*w/ρ)+(1-h+u-u*w/ρ))-
        (1-ρ/h+w-u*w/ρ)*(1-h+u-u*w/ρ)) := by
      simp only [exprE1,eval_plus,eval_minus,eval_times,eval_k,eval_v,eA,eU]
      norm_num [p]
      ring
    rw [← he]
    exact h₁
  · apply pos_of_mul_pos_right _ hpos.le
    have he : exprE2.eval p = h*(8*s*(u*w/ρ-1+h+ρ/h-ρ) -
        (1-ρ/h+w-u*w/ρ)*(1-h+u-u*w/ρ)+s*((1-ρ/h+w-u*w/ρ)+(1-h+u-u*w/ρ))) := by
      simp only [exprE2,eval_plus,eval_minus,eval_times,eval_k,eval_v,eA,eU,eD]
      norm_num [p]
      ring
    rw [← he]
    exact h₂

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
