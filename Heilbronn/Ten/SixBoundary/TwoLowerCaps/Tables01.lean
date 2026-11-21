module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0035 : List Expr := [
  boxFactor .central 11, -- L11
  boxFactor .central 2, -- L2
  boxFactor .central 22, -- L22
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 5 1 true 1, -- T_BFH+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 11) - k s, -- right_py_R
  coordinate .central 10 - coordinate .central 2 - k s, -- right_x_R
  coordinate .central 3 - coordinate .central 11 - k s, -- right_y_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 13 - coordinate .central 3 - k s] -- top_y_S

private def termsX0035 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0035.txt"

/-- The 24 terms printed at X0035 give the contradiction. -/
theorem X0035_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0035, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0035 termsX0035 (by decide +kernel) z hz h

def factorsX0042 : List Expr := [
  boxFactor .central 11, -- L11
  boxFactor .central 22, -- L22
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 5 1 true 1, -- T_BFH+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 5 - coordinate .central 3, -- he
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 11) - k s, -- right_py_R
  coordinate .central 3 - coordinate .central 11 - k s, -- right_y_R
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 13 - coordinate .central 3 - k s] -- top_y_S

private def termsX0042 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0042.txt"

/-- The 23 terms printed at X0042 give the contradiction. -/
theorem X0042_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0042, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0042 termsX0042 (by decide +kernel) z hz h

def factorsX0043 : List Expr := [
  boxFactor .central 11, -- L11
  boxFactor .central 22, -- L22
  boxFactor .central 25, -- L25
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 11) - k s, -- right_py_R
  coordinate .central 3 - coordinate .central 11 - k s, -- right_y_R
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s] -- top_px_S

private def termsX0043 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0043.txt"

/-- The 11 terms printed at X0043 give the contradiction. -/
theorem X0043_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0043, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0043 termsX0043 (by decide +kernel) z hz h

def factorsX0044 : List Expr := [
  triangleFactor .central 0 5 1 true (149/20), -- C_AFH_2
  boxFactor .central 10, -- L10
  boxFactor .central 22, -- L22
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 8, -- L8
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  coordinate .central 2 - coordinate .central 4, -- cf
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 11) - k s, -- right_py_R
  coordinate .central 3 - coordinate .central 11 - k s, -- right_y_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s] -- top_y_S

private def termsX0044 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0044.txt"

/-- The 10 terms printed at X0044 give the contradiction. -/
theorem X0044_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0044, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0044 termsX0044 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
