module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0422 : List Expr := [
  triangleFactor .weakMixed 3 4 6 true (4427/500), -- C_CEP_3
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7] -- L7

private def termsN0422 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0422.txt"

/-- The 5 terms printed at N0422 give the contradiction. -/
theorem N0422_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0422, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0422 termsN0422 (by decide +kernel) z hz h

def factorsN0424 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 1 9 false 3, -- C_AHS_1
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .weakMixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .weakMixed 3 6 9 false 3, -- C_CPS_1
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
  quadFactor .weakMixed 0 9 5 1 (24/5), -- Q_ASFH_1
  quadFactor .weakMixed 2 3 4 9 8, -- Q_BCES_2
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 4 9 7 (24/5), -- Q_CESQ_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 4 9 true 1, -- T_AES+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 9 false 1, -- T_APS-
  triangleFactor .weakMixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 5 7 false 1, -- T_BFQ-
  triangleFactor .weakMixed 2 5 9 false 1, -- T_BFS-
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .weakMixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .weakMixed 5 7 9 true 1, -- T_FQS+
  triangleFactor .weakMixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  triangleFactor .weakMixed 7 8 9 true 1, -- T_QRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0424 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0424.txt"

/-- The 299 terms printed at N0424 give the contradiction. -/
theorem N0424_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0424, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0424 termsN0424 (by decide +kernel) z hz h

def factorsN0426 : List Expr := [
  triangleFactor .mixed 2 3 4 true (149/20)] -- C_BCE_2

private def termsN0426 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0426.txt"

/-- The 1 terms printed at N0426 give the contradiction. -/
theorem N0426_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0426, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0426 termsN0426 (by decide +kernel) z hz h

def factorsN0427 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .mixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .mixed 3 5 6 true (149/20), -- C_CFP_2
  triangleFactor .mixed 3 6 8 false 3, -- C_CPR_1
  triangleFactor .mixed 4 1 6 true 3, -- C_EHP_1
  triangleFactor .mixed 4 1 7 true (149/20), -- C_EHQ_2
  triangleFactor .mixed 4 7 9 false 3, -- C_EQS_1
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
  quadFactor .mixed 2 3 4 9 8, -- Q_BCES_2
  quadFactor .mixed 3 4 5 7 (24/5), -- Q_CEFQ_1
  quadFactor .mixed 3 4 9 6 8, -- Q_CESP_2
  quadFactor .mixed 3 4 9 7 (24/5), -- Q_CESQ_1
  quadFactor .mixed 3 8 9 6 (24/5), -- Q_CRSP_1
  quadFactor .mixed 3 9 1 6 (24/5), -- Q_CSHP_1
  quadFactor .mixed 4 5 6 7 8, -- Q_EFPQ_2
  quadFactor .mixed 4 5 9 7 (24/5), -- Q_EFSQ_1
  quadFactor .mixed 4 1 6 8 (24/5), -- Q_EHPR_1
  quadFactor .mixed 5 6 7 8 (24/5), -- Q_FPQR_1
  spreadFactor .mixed 2 3 8 1 7 9 false true, -- S_BCRH_QS_0+
  spreadFactor .mixed 3 4 1 6 7 9 true true, -- S_CEHP_QS_1+
  spreadFactor .mixed 3 8 1 6 7 9 false true, -- S_CRHP_QS_0+
  spreadFactor .mixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  spreadFactor .mixed 4 5 6 7 8 9 true true, -- S_EFPQ_RS_1+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 5 true 1, -- T_ABF+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .mixed 0 3 9 true 1, -- T_ACS+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 5 8 false 1, -- T_BFR-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 9 false 1, -- T_BHS-
  triangleFactor .mixed 2 6 9 false 1, -- T_BPS-
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .mixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .mixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .mixed 5 7 9 false 1, -- T_FQS-
  triangleFactor .mixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .mixed 6 8 9 true 1, -- T_PRS+
  triangleFactor .mixed 7 8 9 true 1, -- T_QRS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsN0427 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0427.txt"

/-- The 283 terms printed at N0427 give the contradiction. -/
theorem N0427_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0427, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0427 termsN0427 (by decide +kernel) z hz h

def factorsN0429 : List Expr := [
  triangleFactor .mixed 0 2 8 true 3, -- C_ABR_1
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .mixed 0 1 9 false 3, -- C_AHS_1
  triangleFactor .mixed 2 3 1 true 3, -- C_BCH_1
  triangleFactor .mixed 2 8 9 true 3, -- C_BRS_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .mixed 3 5 6 true (149/20), -- C_CFP_2
  triangleFactor .mixed 3 6 9 false 3, -- C_CPS_1
  triangleFactor .mixed 4 5 6 true 3, -- C_EFP_1
  triangleFactor .mixed 5 6 7 true 3, -- C_FPQ_1
  triangleFactor .mixed 1 7 8 true 3, -- C_HQR_1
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
  quadFactor .mixed 0 3 9 6 (24/5), -- Q_ACSP_1
  quadFactor .mixed 0 7 4 1 8, -- Q_AQEH_2
  quadFactor .mixed 0 8 4 1 8, -- Q_AREH_2
  quadFactor .mixed 2 3 4 6 8, -- Q_BCEP_2
  quadFactor .mixed 2 3 4 9 8, -- Q_BCES_2
  quadFactor .mixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .mixed 3 5 1 7 (24/5), -- Q_CFHQ_1
  quadFactor .mixed 4 5 1 6 (24/5), -- Q_EFHP_1
  quadFactor .mixed 4 5 6 8 (24/5), -- Q_EFPR_1
  spreadFactor .mixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 9 true 1, -- T_AES+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .mixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .mixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .mixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .mixed 4 7 8 true 1, -- T_EQR+
  triangleFactor .mixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .mixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .mixed 5 7 9 false 1, -- T_FQS-
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .mixed 6 8 9 true 1, -- T_PRS+
  triangleFactor .mixed 7 8 9 true 1, -- T_QRS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsN0429 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0429.txt"

/-- The 333 terms printed at N0429 give the contradiction. -/
theorem N0429_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0429, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0429 termsN0429 (by decide +kernel) z hz h

def factorsN0432 : List Expr := [
  triangleFactor .mixed 0 1 8 false (4427/500)] -- C_AHR_3

private def termsN0432 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0432.txt"

/-- The 1 terms printed at N0432 give the contradiction. -/
theorem N0432_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0432, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0432 termsN0432 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
