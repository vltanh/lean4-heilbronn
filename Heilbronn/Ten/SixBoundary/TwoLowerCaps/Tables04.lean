module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0053 : List Expr := [
  triangleFactor .mixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .mixed 1 6 9 true 3, -- C_HPS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 5 7 true 1, -- T_AFQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 7 9 false 1, -- T_AQS-
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 5 6 7 false 1, -- T_FPQ-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 10) - k s, -- left_px_R
  coordinate .mixed 4 * (coordinate .mixed 11 - coordinate .mixed 5) - k s, -- left_py_R
  coordinate .mixed 11 - coordinate .mixed 5 - k s, -- left_y_R
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s] -- top_x_S

private def termsX0053 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0053.txt"

/-- The 39 terms printed at X0053 give the contradiction. -/
theorem X0053_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0053, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0053 termsX0053 (by decide +kernel) z hz h

def factorsX0054 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 0 2 7 1 (24/5), -- Q_ABQH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 7 true 1, -- T_AEQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 8 false 1, -- T_AHR-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 5 1 8 false 1, -- T_FHR-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 1 6 8 true 1, -- T_HPR+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 10) - k s, -- left_px_R
  coordinate .mixed 4 * (coordinate .mixed 11 - coordinate .mixed 5) - k s, -- left_py_R
  coordinate .mixed 4 - coordinate .mixed 10 - k s, -- left_x_R
  coordinate .mixed 11 - coordinate .mixed 5 - k s, -- left_y_R
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 3) * (coordinate .mixed 12 - coordinate .mixed 4) - k s, -- top_px_S
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s] -- top_y_S

private def termsX0054 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0054.txt"

/-- The 131 terms printed at X0054 give the contradiction. -/
theorem X0054_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0054, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0054 termsX0054 (by decide +kernel) z hz h

def factorsX0055 : List Expr := [
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  quadFactor .mixed 0 2 8 1 (24/5), -- Q_ABRH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 8 false 1, -- T_AHR-
  triangleFactor .mixed 2 5 1 true 1, -- T_BFH+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 5 1 8 false 1, -- T_FHR-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 10) - k s, -- left_px_R
  coordinate .mixed 4 - coordinate .mixed 10 - k s, -- left_x_R
  coordinate .mixed 11 - coordinate .mixed 5 - k s, -- left_y_R
  (1 - coordinate .mixed 3) * (coordinate .mixed 12 - coordinate .mixed 4) - k s, -- top_px_S
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s] -- top_y_S

private def termsX0055 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0055.txt"

/-- The 66 terms printed at X0055 give the contradiction. -/
theorem X0055_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0055, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0055 termsX0055 (by decide +kernel) z hz h

def factorsX0057 : List Expr := [
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 20, -- L20
  (1 - coordinate .narrow 5) * (coordinate .narrow 4 - coordinate .narrow 10) - k s, -- left_px_R
  coordinate .narrow 4 * (coordinate .narrow 11 - coordinate .narrow 5) - k s] -- left_py_R

private def termsX0057 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0057.txt"

/-- The 3 terms printed at X0057 give the contradiction. -/
theorem X0057_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0057, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0057 termsX0057 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
