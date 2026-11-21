module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0000 : List Expr := [
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  triangleFactor .central 2 3 9 true 1, -- T_BCS+
  triangleFactor .central 3 4 9 false 1, -- T_CES-
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 13) - k s, -- right_py_S
  coordinate .central 3 - coordinate .central 13 - k s] -- right_y_S

private def termsX0000 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0000.txt"

/-- The manuscript's 6 terms at X0000 give the contradiction. -/
theorem X0000_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0000, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0000 termsX0000 (by decide +kernel) z hz h

def factorsX0001 : List Expr := [
  boxFactor .central 26, -- L26
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  triangleFactor .central 2 3 9 true 1, -- T_BCS+
  triangleFactor .central 3 4 9 false 1, -- T_CES-
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 13) - k s, -- right_py_S
  coordinate .central 3 - coordinate .central 13 - k s] -- right_y_S

private def termsX0001 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0001.txt"

/-- The manuscript's 5 terms at X0001 give the contradiction. -/
theorem X0001_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0001, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0001 termsX0001 (by decide +kernel) z hz h

def factorsX0002 : List Expr := [
  boxFactor .central 26, -- L26
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  triangleFactor .central 2 3 9 true 1, -- T_BCS+
  triangleFactor .central 3 4 9 false 1, -- T_CES-
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 13) - k s, -- right_py_S
  coordinate .central 3 - coordinate .central 13 - k s] -- right_y_S

private def termsX0002 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0002.txt"

/-- The manuscript's 5 terms at X0002 give the contradiction. -/
theorem X0002_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0002, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0002 termsX0002 (by decide +kernel) z hz h

def factorsX0003 : List Expr := [
  separationFactor .central 0 6 8 true, -- DX_PQ
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 11, -- L11
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 16, -- L16
  boxFactor .central 19, -- L19
  boxFactor .central 26, -- L26
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 4 6 7 true 1, -- T_EPQ+
  triangleFactor .central 5 6 7 true 1, -- T_FPQ+
  coordinate .central 2 - coordinate .central 4, -- cf
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  (1 - coordinate .central 2) * (coordinate .central 3 - coordinate .central 13) - k s, -- right_py_S
  coordinate .central 3 - coordinate .central 13 - k s] -- right_y_S

private def termsX0003 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0003.txt"

/-- The manuscript's 19 terms at X0003 give the contradiction. -/
theorem X0003_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0003, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0003 termsX0003 (by decide +kernel) z hz h

def factorsX0004 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 2 3 4 1 (24/5), -- Q_BCEH_1
  quadFactor .mixed 4 5 1 6 (24/5), -- Q_EFHP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 5 7 true 1, -- T_AFQ+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 5 6 7 false 1, -- T_FPQ-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s] -- right_x_S

private def termsX0004 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0004.txt"

/-- The manuscript's 54 terms at X0004 give the contradiction. -/
theorem X0004_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0004, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0004 termsX0004 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
