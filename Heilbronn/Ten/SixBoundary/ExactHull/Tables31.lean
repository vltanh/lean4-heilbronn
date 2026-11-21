module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0456 : List Expr := [
  triangleFactor .weakMixed 3 6 8 false (149/20), -- C_CPR_2
  triangleFactor .weakMixed 3 6 9 false 3, -- C_CPS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .weakMixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .weakMixed 4 5 6 7 8, -- Q_EFPQ_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 9 false 1, -- T_BPS-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .weakMixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 6 7 9 true 1, -- T_PQS+
  triangleFactor .weakMixed 6 8 9 false 1, -- T_PRS-
  triangleFactor .weakMixed 7 8 9 true 1, -- T_QRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0456 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0456.txt"

/-- The 186 terms printed at N0456 give the contradiction. -/
theorem N0456_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0456, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0456 termsN0456 (by decide +kernel) z hz h

def factorsN0457 : List Expr := [
  triangleFactor .weakMixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 3 6 8 false (149/20), -- C_CPR_2
  triangleFactor .weakMixed 3 6 9 false 3, -- C_CPS_1
  triangleFactor .weakMixed 3 7 8 false 3, -- C_CQR_1
  triangleFactor .weakMixed 4 5 9 true 3, -- C_EFS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .weakMixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .weakMixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .weakMixed 5 7 9 true 1, -- T_FQS+
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 6 7 9 true 1, -- T_PQS+
  triangleFactor .weakMixed 7 8 9 false 1, -- T_QRS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0457 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0457.txt"

/-- The 202 terms printed at N0457 give the contradiction. -/
theorem N0457_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0457, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0457 termsN0457 (by decide +kernel) z hz h

def factorsN0458 : List Expr := [
  triangleFactor .weakMixed 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .weakMixed 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .weakMixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .weakMixed 3 6 8 false (149/20), -- C_CPR_2
  triangleFactor .weakMixed 3 7 8 false 3, -- C_CQR_1
  triangleFactor .weakMixed 4 5 9 true 3, -- C_EFS_1
  triangleFactor .weakMixed 6 8 9 false 3, -- C_PRS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  coordinate .weakMixed 1 * (coordinate .weakMixed 5 - coordinate .weakMixed 7) - k (2*s), -- Py
  quadFactor .weakMixed 2 3 4 6 8, -- Q_BCEP_2
  quadFactor .weakMixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 4 5 6 9 8, -- Q_EFPS_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 9 false 1, -- T_APS-
  triangleFactor .weakMixed 0 7 9 false 1, -- T_AQS-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 7 9 true 1, -- T_EQS+
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 7 true 1, -- T_FHQ+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .weakMixed 6 7 9 false 1, -- T_PQS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0458 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0458.txt"

/-- The 289 terms printed at N0458 give the contradiction. -/
theorem N0458_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0458, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0458 termsN0458 (by decide +kernel) z hz h

def factorsN0463 : List Expr := [
  triangleFactor .weakMixed 5 1 6 true (149/20), -- C_FHP_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  coordinate .weakMixed 1 * (coordinate .weakMixed 5 - coordinate .weakMixed 7) - k (2*s), -- Py
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0463 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0463.txt"

/-- The 59 terms printed at N0463 give the contradiction. -/
theorem N0463_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0463, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0463 termsN0463 (by decide +kernel) z hz h

def factorsN0465 : List Expr := [
  triangleFactor .weakMixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .weakMixed 3 6 8 false (149/20), -- C_CPR_2
  triangleFactor .weakMixed 5 1 7 true (149/20), -- C_FHQ_2
  triangleFactor .weakMixed 1 7 8 true 3, -- C_HQR_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 2 3 9 6 (24/5), -- Q_BCSP_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 5 8 true 1, -- T_CFR+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .weakMixed 5 7 9 false 1, -- T_FQS-
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 false 1, -- T_PRS-
  triangleFactor .weakMixed 7 8 9 true 1, -- T_QRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0465 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0465.txt"

/-- The 300 terms printed at N0465 give the contradiction. -/
theorem N0465_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0465, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0465 termsN0465 (by decide +kernel) z hz h

def factorsN0472 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 3 6 8 false (149/20), -- C_CPR_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 4 5 true 1, -- T_AEF+
  triangleFactor .weakMixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .weakMixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .weakMixed 0 5 8 true 1, -- T_AFR+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 5 6 true 1, -- T_BFP+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 8 false 1, -- T_BPR-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 8 false 1, -- T_FPR-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s)] -- up_R

private def termsN0472 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0472.txt"

/-- The 95 terms printed at N0472 give the contradiction. -/
theorem N0472_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0472, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0472 termsN0472 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
