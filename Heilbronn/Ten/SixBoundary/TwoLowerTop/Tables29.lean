module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0265 : List Expr := [
  triangleFactor .narrow 0 2 1 true 3, -- C_ABH_1
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 3 4 9 true 3, -- C_CES_1
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 24, -- L24
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 3 4 9 5 (24/5), -- Q_CESF_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 8 9 true 1, -- T_CRS+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 4 8 9 false 1, -- T_ERS-
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 5 * coordinate .narrow 2 - k (Box.rho .narrow), -- Vlow
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  (1 - coordinate .narrow 3) * (coordinate .narrow 12 - coordinate .narrow 4) - k s, -- top_px_S
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k s, -- top_py_S
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0265 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0265.txt"

/-- The 83 terms printed at X0265 give the contradiction. -/
theorem X0265_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0265, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0265 termsX0265 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
