module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0106 : List Expr := [
  boxFactor .narrow 10, -- L10
  (1 - coordinate .narrow 5) * (coordinate .narrow 4 - coordinate .narrow 12) - k s, -- left_px_S
  coordinate .narrow 4 * (coordinate .narrow 13 - coordinate .narrow 5) - k s, -- left_py_S
  coordinate .narrow 4 - coordinate .narrow 12 - k s] -- left_x_S

private def termsX0106 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0106.txt"

/-- The manuscript's 3 terms at X0106 give the contradiction. -/
theorem X0106_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0106, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0106 termsX0106 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
