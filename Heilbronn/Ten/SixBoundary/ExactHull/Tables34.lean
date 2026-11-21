module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0498 : List Expr := [
  triangleFactor .weakMixed 0 2 8 true (149/20), -- C_ABR_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  quadFactor .weakMixed 3 4 5 8 (24/5), -- Q_CEFR_1
  coordinate .weakMixed 2 - coordinate .weakMixed 4] -- cf

private def termsN0498 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0498.txt"

/-- The 9 terms printed at N0498 give the contradiction. -/
theorem N0498_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0498, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0498 termsN0498 (by decide +kernel) z hz h

def factorsN0499 : List Expr := [
  triangleFactor .weakMixed 3 4 6 true (4427/500), -- C_CEP_3
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7] -- L7

private def termsN0499 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0499.txt"

/-- The 5 terms printed at N0499 give the contradiction. -/
theorem N0499_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0499, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0499 termsN0499 (by decide +kernel) z hz h

def factorsN0502 : List Expr := [
  triangleFactor .weakMixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .weakMixed 3 6 9 false 3, -- C_CPS_1
  triangleFactor .weakMixed 5 1 9 true 3, -- C_FHS_1
  triangleFactor .weakMixed 5 7 9 true 3, -- C_FQS_1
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
  quadFactor .weakMixed 2 3 4 5 (1000/91), -- Q_BCEF_3
  quadFactor .weakMixed 2 3 4 8 8, -- Q_BCER_2
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .weakMixed 4 5 1 9 (24/5), -- Q_EFHS_1
  quadFactor .weakMixed 5 1 7 9 (24/5), -- Q_FHQS_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .weakMixed 0 4 8 true 1, -- T_AER+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 5 7 false 1, -- T_BFQ-
  triangleFactor .weakMixed 2 5 8 false 1, -- T_BFR-
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .weakMixed 6 7 9 true 1, -- T_PQS+
  triangleFactor .weakMixed 6 8 9 false 1, -- T_PRS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0502 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0502.txt"

/-- The 342 terms printed at N0502 give the contradiction. -/
theorem N0502_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0502, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0502 termsN0502 (by decide +kernel) z hz h

def factorsN0504 : List Expr := [
  triangleFactor .mixed 2 3 4 true (149/20)] -- C_BCE_2

private def termsN0504 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0504.txt"

/-- The 1 terms printed at N0504 give the contradiction. -/
theorem N0504_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0504, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0504 termsN0504 (by decide +kernel) z hz h

def factorsN0505 : List Expr := [
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .mixed 3 5 6 true (149/20), -- C_CFP_2
  triangleFactor .mixed 4 7 8 false 3, -- C_EQR_1
  triangleFactor .mixed 5 1 9 true 3, -- C_FHS_1
  triangleFactor .mixed 5 6 9 true 3, -- C_FPS_1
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
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 2 3 4 6 8, -- Q_BCEP_2
  quadFactor .mixed 2 3 4 8 8, -- Q_BCER_2
  quadFactor .mixed 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .mixed 3 5 1 6 8, -- Q_CFHP_2
  quadFactor .mixed 4 5 1 9 (24/5), -- Q_EFHS_1
  quadFactor .mixed 4 5 6 7 8, -- Q_EFPQ_2
  quadFactor .mixed 4 5 8 7 (24/5), -- Q_EFRQ_1
  spreadFactor .mixed 4 5 6 7 8 9 false false, -- S_EFPQ_RS_0-
  spreadFactor .mixed 4 5 6 7 8 9 true false, -- S_EFPQ_RS_1-
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 2 8 true 1, -- T_ABR+
  triangleFactor .mixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 5 7 false 1, -- T_BFQ-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 5 8 true 1, -- T_CFR+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 6 9 true 1, -- T_EPS+
  triangleFactor .mixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .mixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .mixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .mixed 5 7 9 true 1, -- T_FQS+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  triangleFactor .mixed 6 8 9 false 1, -- T_PRS-
  triangleFactor .mixed 7 8 9 false 1, -- T_QRS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsN0505 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0505.txt"

/-- The 295 terms printed at N0505 give the contradiction. -/
theorem N0505_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0505, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0505 termsN0505 (by decide +kernel) z hz h

def factorsN0507 : List Expr := [
  triangleFactor .mixed 2 6 9 false 3, -- C_BPS_1
  triangleFactor .mixed 2 8 9 false 3, -- C_BRS_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .mixed 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .mixed 3 5 1 true 3, -- C_CFH_1
  triangleFactor .mixed 4 5 6 true 3, -- C_EFP_1
  triangleFactor .mixed 5 6 7 true 3, -- C_FPQ_1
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
  quadFactor .mixed 0 2 3 4 8, -- Q_ABCE_2
  quadFactor .mixed 0 2 9 6 (24/5), -- Q_ABSP_1
  quadFactor .mixed 2 3 4 8 8, -- Q_BCER_2
  quadFactor .mixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .mixed 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .mixed 3 4 8 7 (24/5), -- Q_CERQ_1
  quadFactor .mixed 4 5 1 6 (24/5), -- Q_EFHP_1
  quadFactor .mixed 4 5 1 9 (24/5), -- Q_EFHS_1
  spreadFactor .mixed 0 3 4 1 6 9 true true, -- S_ACEH_PS_1+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 6 9 false 1, -- T_BPS-
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .mixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 7 9 true 1, -- T_EQS+
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .mixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  triangleFactor .mixed 7 8 9 false 1, -- T_QRS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsN0507 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0507.txt"

/-- The 296 terms printed at N0507 give the contradiction. -/
theorem N0507_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0507, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0507 termsN0507 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
