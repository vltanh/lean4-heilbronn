module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0473 : List Expr := [
  triangleFactor .weakMixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .weakMixed 3 4 1 true 3, -- C_CEH_1
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .weakMixed 3 6 8 false (149/20), -- C_CPR_2
  triangleFactor .weakMixed 3 7 8 false 3, -- C_CQR_1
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
  quadFactor .weakMixed 2 3 8 6 8, -- Q_BCRP_2
  quadFactor .weakMixed 5 1 6 9 8, -- Q_FHPS_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 9 true 1, -- T_ABS+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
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
  triangleFactor .weakMixed 3 5 8 true 1, -- T_CFR+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 6 7 9 false 1, -- T_PQS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0473 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0473.txt"

/-- The 200 terms printed at N0473 give the contradiction. -/
theorem N0473_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0473, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0473 termsN0473 (by decide +kernel) z hz h

def factorsN0475 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 3 4 5 true (149/20), -- C_CEF_2
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 4 - coordinate .mixed 1] -- fb

private def termsN0475 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0475.txt"

/-- The 10 terms printed at N0475 give the contradiction. -/
theorem N0475_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0475, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0475 termsN0475 (by decide +kernel) z hz h

def factorsN0480 : List Expr := [
  triangleFactor .weakMixed 3 4 8 true 3, -- C_CER_1
  triangleFactor .weakMixed 3 6 9 false 3, -- C_CPS_1
  triangleFactor .weakMixed 5 1 9 true 3, -- C_FHS_1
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
  quadFactor .weakMixed 0 2 3 8 8, -- Q_ABCR_2
  quadFactor .weakMixed 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .weakMixed 2 4 5 6 (24/5), -- Q_BEFP_1
  quadFactor .weakMixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .weakMixed 3 4 8 6 8, -- Q_CERP_2
  quadFactor .weakMixed 3 4 8 7 (24/5), -- Q_CERQ_1
  quadFactor .weakMixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .weakMixed 0 5 6 false 1, -- T_AFP-
  triangleFactor .weakMixed 0 5 8 false 1, -- T_AFR-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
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

private def termsN0480 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0480.txt"

/-- The 323 terms printed at N0480 give the contradiction. -/
theorem N0480_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0480, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0480 termsN0480 (by decide +kernel) z hz h

def factorsN0484 : List Expr := [
  triangleFactor .weakMixed 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .weakMixed 5 1 9 true 3, -- C_FHS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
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
  quadFactor .weakMixed 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .weakMixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  spreadFactor .weakMixed 3 4 8 6 7 9 false true, -- S_CERP_QS_0+
  spreadFactor .weakMixed 3 5 1 6 7 8 false true, -- S_CFHP_QR_0+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 4 true 1, -- T_ABE+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 5 6 false 1, -- T_AFP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 0 6 9 true 1, -- T_APS+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 4 9 true 1, -- T_BES+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0484 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0484.txt"

/-- The 114 terms printed at N0484 give the contradiction. -/
theorem N0484_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0484, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0484 termsN0484 (by decide +kernel) z hz h

def factorsN0485 : List Expr := [
  triangleFactor .weakMixed 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .weakMixed 5 1 9 true 3, -- C_FHS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 5 9 true 1, -- T_BFS+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 5 6 9 false 1, -- T_FPS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0485 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0485.txt"

/-- The 35 terms printed at N0485 give the contradiction. -/
theorem N0485_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0485, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0485 termsN0485 (by decide +kernel) z hz h

def factorsN0487 : List Expr := [
  triangleFactor .mixed 2 3 4 true (149/20)] -- C_BCE_2

private def termsN0487 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0487.txt"

/-- The 1 terms printed at N0487 give the contradiction. -/
theorem N0487_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0487, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0487 termsN0487 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
