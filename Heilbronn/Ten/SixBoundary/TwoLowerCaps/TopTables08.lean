module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0040 : List Expr := [
  triangleFactor .narrow 3 4 8 true 3, -- C_CER_1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 21, -- L21
  boxFactor .narrow 22, -- L22
  boxFactor .narrow 23, -- L23
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 8, -- L8
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  (1-coordinate .narrow 3)*(1-coordinate .narrow 4) - k (3*s), -- Top_pair
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  (1 - coordinate .narrow 3) * (coordinate .narrow 10 - coordinate .narrow 4) - k (3*s), -- top_px_R
  (1 - coordinate .narrow 4) * (coordinate .narrow 11 - coordinate .narrow 3) - k (3*s), -- top_py_R
  coordinate .narrow 10 - coordinate .narrow 4 - k (3*s), -- top_x_R
  coordinate .narrow 11 - coordinate .narrow 3 - k (3*s)] -- top_y_R

private def termsX0040 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0040.txt"

/-- The 22 terms printed at X0040 give the contradiction. -/
theorem X0040_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0040, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0040 termsX0040 (by decide +kernel) z hz h

def factorsX0041 : List Expr := [
  triangleFactor .narrow 4 5 9 false 3, -- C_EFS_1
  triangleFactor .narrow 5 1 9 true 3, -- C_FHS_1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 8, -- L8
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  coordinate .narrow 5 * coordinate .narrow 2 - k (Box.rho .narrow), -- Vlow
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k (3*s), -- top_py_S
  coordinate .narrow 12 - coordinate .narrow 4 - k (3*s), -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k (3*s)] -- top_y_S

private def termsX0041 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0041.txt"

/-- The 11 terms printed at X0041 give the contradiction. -/
theorem X0041_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0041, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0041 termsX0041 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
