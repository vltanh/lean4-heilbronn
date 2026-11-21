module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0016 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 8 12 false, -- DX_QS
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
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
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
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 7 9 false 1, -- T_AQS-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 9 true 1, -- T_BCS+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0016 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0016.txt"

/-- The manuscript's 138 terms at X0016 give the contradiction. -/
theorem X0016_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0016, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0016 termsX0016 (by decide +kernel) z hz h

def factorsX0017 : List Expr := [
  triangleFactor .mixed 4 6 9 true (149/20), -- C_EPS_2
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 2 3 9 true 1, -- T_BCS+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s] -- right_x_S

private def termsX0017 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0017.txt"

/-- The manuscript's 18 terms at X0017 give the contradiction. -/
theorem X0017_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0017, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0017 termsX0017 (by decide +kernel) z hz h

def factorsX0027 : List Expr := [
  triangleFactor .mixed 3 6 9 false (149/20), -- C_CPS_2
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s] -- right_y_S

private def termsX0027 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0027.txt"

/-- The manuscript's 6 terms at X0027 give the contradiction. -/
theorem X0027_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0027, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0027 termsX0027 (by decide +kernel) z hz h

def factorsX0028 : List Expr := [
  triangleFactor .mixed 3 6 9 false (149/20), -- C_CPS_2
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s] -- right_y_S

private def termsX0028 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0028.txt"

/-- The manuscript's 6 terms at X0028 give the contradiction. -/
theorem X0028_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0028, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0028 termsX0028 (by decide +kernel) z hz h

def factorsX0029 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 3 * (coordinate .mixed 12 - coordinate .mixed 2) - k s, -- right_px_S
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s] -- right_y_S

private def termsX0029 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0029.txt"

/-- The manuscript's 59 terms at X0029 give the contradiction. -/
theorem X0029_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0029, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0029 termsX0029 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
