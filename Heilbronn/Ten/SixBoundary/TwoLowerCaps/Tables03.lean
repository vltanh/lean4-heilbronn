module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0049 : List Expr := [
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 20, -- L20
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  triangleFactor .central 3 4 1 true 1, -- T_CEH+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 10) - k s, -- left_px_R
  coordinate .central 4 - coordinate .central 10 - k s, -- left_x_R
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 12 - coordinate .central 4 - k s] -- top_x_S

private def termsX0049 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0049.txt"

/-- The 24 terms printed at X0049 give the contradiction. -/
theorem X0049_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0049, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0049 termsX0049 (by decide +kernel) z hz h

def factorsX0050 : List Expr := [
  triangleFactor .central 3 4 7 true 3, -- C_CEQ_1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 17, -- L17
  boxFactor .central 20, -- L20
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 9, -- L9
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 10) - k s, -- left_px_R
  coordinate .central 4 - coordinate .central 10 - k s, -- left_x_R
  coordinate .central 11 - coordinate .central 5 - k s, -- left_y_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s] -- top_y_S

private def termsX0050 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0050.txt"

/-- The 15 terms printed at X0050 give the contradiction. -/
theorem X0050_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0050, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0050 termsX0050 (by decide +kernel) z hz h

def factorsX0051 : List Expr := [
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 20, -- L20
  boxFactor .central 27, -- L27
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 9, -- L9
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 5 1 8 false 1, -- T_FHR-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 10) - k s, -- left_px_R
  coordinate .central 4 - coordinate .central 10 - k s, -- left_x_R
  coordinate .central 11 - coordinate .central 5 - k s, -- left_y_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s] -- top_py_S

private def termsX0051 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0051.txt"

/-- The 12 terms printed at X0051 give the contradiction. -/
theorem X0051_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0051, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0051 termsX0051 (by decide +kernel) z hz h

def factorsX0052 : List Expr := [
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 6 12 false, -- DX_PS
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 5 6 true 1, -- T_AFP+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 5 6 7 true 1, -- T_FPQ+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 3 - coordinate .central 0, -- ea
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 10) - k s, -- left_px_R
  coordinate .central 4 * (coordinate .central 11 - coordinate .central 5) - k s, -- left_py_R
  coordinate .central 11 - coordinate .central 5 - k s, -- left_y_R
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 12 - coordinate .central 4 - k s] -- top_x_S

private def termsX0052 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0052.txt"

/-- The 33 terms printed at X0052 give the contradiction. -/
theorem X0052_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0052, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0052 termsX0052 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
