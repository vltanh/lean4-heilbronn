module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0032 : List Expr := [
  triangleFactor .mixed 3 6 9 false (149/20), -- C_CPS_2
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s] -- right_y_S

private def termsX0032 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0032.txt"

/-- The manuscript's 6 terms at X0032 give the contradiction. -/
theorem X0032_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0032, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0032 termsX0032 (by decide +kernel) z hz h

def factorsX0034 : List Expr := [
  triangleFactor .mixed 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .mixed 3 7 9 false 3, -- C_CQS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  quadFactor .mixed 3 9 1 6 8, -- Q_CSHP_2
  quadFactor .mixed 3 9 7 6 (24/5), -- Q_CSQP_1
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 7 false 1, -- T_AHQ-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s, -- right_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0034 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0034.txt"

/-- The manuscript's 50 terms at X0034 give the contradiction. -/
theorem X0034_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0034, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0034 termsX0034 (by decide +kernel) z hz h

def factorsX0039 : List Expr := [
  boxFactor .narrow 4, -- L4
  coordinate .narrow 3 * (coordinate .narrow 12 - coordinate .narrow 2) - k s, -- right_px_S
  (1 - coordinate .narrow 2) * (coordinate .narrow 3 - coordinate .narrow 13) - k s, -- right_py_S
  coordinate .narrow 3 - coordinate .narrow 13 - k s] -- right_y_S

private def termsX0039 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0039.txt"

/-- The manuscript's 3 terms at X0039 give the contradiction. -/
theorem X0039_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0039, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0039 termsX0039 (by decide +kernel) z hz h

def factorsX0041 : List Expr := [
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 24, -- L24
  triangleFactor .central 0 1 9 false 1, -- T_AHS-
  triangleFactor .central 5 1 9 false 1, -- T_FHS-
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 12) - k s, -- left_px_S
  coordinate .central 4 - coordinate .central 12 - k s] -- left_x_S

private def termsX0041 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0041.txt"

/-- The manuscript's 5 terms at X0041 give the contradiction. -/
theorem X0041_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0041, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0041 termsX0041 (by decide +kernel) z hz h

def factorsX0040 : List Expr := [
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 24, -- L24
  triangleFactor .central 0 1 9 false 1, -- T_AHS-
  triangleFactor .central 5 1 9 false 1, -- T_FHS-
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 12) - k s, -- left_px_S
  coordinate .central 4 - coordinate .central 12 - k s] -- left_x_S

private def termsX0040 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0040.txt"

/-- The manuscript's 5 terms at X0040 give the contradiction. -/
theorem X0040_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0040, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0040 termsX0040 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
