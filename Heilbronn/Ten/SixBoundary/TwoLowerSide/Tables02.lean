module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0005 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 8 12 false, -- DX_QS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 3 9 1 6 (24/5), -- Q_CSHP_1
  quadFactor .mixed 4 1 6 9 (24/5), -- Q_EHPS_1
  coordinate .mixed 3 * (1 - coordinate .mixed 1) - k (4*s), -- Right_support
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 9 true 1, -- T_BCS+
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s] -- right_y_S

private def termsX0005 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0005.txt"

/-- The manuscript's 40 terms at X0005 give the contradiction. -/
theorem X0005_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0005, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0005 termsX0005 (by decide +kernel) z hz h

def factorsX0010 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .mixed 3 6 9 false 3, -- C_CPS_1
  triangleFactor .mixed 4 5 9 true 3, -- C_EFS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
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
  quadFactor .mixed 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .mixed 3 9 4 5 (24/5), -- Q_CSEF_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s, -- right_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0010 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0010.txt"

/-- The manuscript's 102 terms at X0010 give the contradiction. -/
theorem X0010_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0010, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0010 termsX0010 (by decide +kernel) z hz h

def factorsX0011 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 4 5 9 true 3, -- C_EFS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 8 12 false, -- DX_QS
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
  quadFactor .mixed 2 3 5 1 (24/5), -- Q_BCFH_1
  quadFactor .mixed 3 9 4 5 (24/5), -- Q_CSEF_1
  coordinate .mixed 3 * (1 - coordinate .mixed 1) - k (4*s), -- Right_support
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 7 9 false 1, -- T_AQS-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 9 true 1, -- T_BCS+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s, -- right_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0011 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0011.txt"

/-- The manuscript's 153 terms at X0011 give the contradiction. -/
theorem X0011_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0011, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0011 termsX0011 (by decide +kernel) z hz h

def factorsX0012 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .mixed 4 6 8 true 3, -- C_EPR_1
  triangleFactor .mixed 4 6 9 true (149/20), -- C_EPS_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 8 10 false, -- DX_QR
  separationFactor .mixed 0 8 12 false, -- DX_QS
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
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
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
  quadFactor .mixed 4 1 6 8 (24/5), -- Q_EHPR_1
  quadFactor .mixed 5 1 6 8 (24/5), -- Q_FHPR_1
  coordinate .mixed 3 * (1 - coordinate .mixed 1) - k (4*s), -- Right_support
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 3 4 true 1, -- T_ACE+
  triangleFactor .mixed 0 3 8 true 1, -- T_ACR+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 7 8 false 1, -- T_AQR-
  triangleFactor .mixed 0 8 9 false 1, -- T_ARS-
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 3 9 true 1, -- T_BCS+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 9 false 1, -- T_BHS-
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 4 9 false 1, -- T_CES-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 7 8 true 1, -- T_EQR+
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .mixed 6 7 8 false 1, -- T_PQR-
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  triangleFactor .mixed 6 8 9 false 1, -- T_PRS-
  triangleFactor .mixed 7 8 9 false 1, -- T_QRS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s, -- right_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0012 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0012.txt"

/-- The manuscript's 208 terms at X0012 give the contradiction. -/
theorem X0012_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0012, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0012 termsX0012 (by decide +kernel) z hz h

def factorsX0015 : List Expr := [
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 13) - k s, -- right_py_S
  coordinate .mixed 12 - coordinate .mixed 2 - k s, -- right_x_S
  coordinate .mixed 3 - coordinate .mixed 13 - k s] -- right_y_S

private def termsX0015 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0015.txt"

/-- The manuscript's 32 terms at X0015 give the contradiction. -/
theorem X0015_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0015, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0015 termsX0015 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
