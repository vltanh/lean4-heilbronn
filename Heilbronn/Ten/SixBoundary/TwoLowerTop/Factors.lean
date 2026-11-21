module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors

/-! The squares in the two-lower upper/top ledger use shifted coordinates. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert.Expr TwoLowerSide

def shiftedAffine (B : Box) (constant : ℚ) (coefficients : List ℚ) : Cert.Expr :=
  coefficients.zipIdx.foldl
    (fun E (c,i) => E + k c * (coordinate B i - k (B.lo i))) (k constant)

def squareFactor (B : Box) (constant : ℚ) (coefficients : List ℚ) : Cert.Expr :=
  let F := shiftedAffine B constant coefficients
  F * F

theorem squareFactor_nonneg (B : Box) (constant : ℚ) (coefficients : List ℚ)
    (z : ℕ → ℝ) : 0 ≤ (squareFactor B constant coefficients).eval z := by
  simp only [squareFactor,eval_times]
  exact mul_self_nonneg _

end Heilbronn.Ten.SixBoundary.TwoLowerTop
