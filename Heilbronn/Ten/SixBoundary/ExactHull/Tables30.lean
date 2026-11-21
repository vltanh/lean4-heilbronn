module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0435 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 2 6 8 false 3, -- C_BPR_1
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .weakMixed 3 4 9 true 3, -- C_CES_1
  triangleFactor .weakMixed 4 1 6 true 3, -- C_EHP_1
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
  quadFactor .weakMixed 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .weakMixed 0 2 8 6 (24/5), -- Q_ABRP_1
  quadFactor .weakMixed 0 2 9 6 (24/5), -- Q_ABSP_1
  quadFactor .weakMixed 0 4 5 1 8, -- Q_AEFH_2
  quadFactor .weakMixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  quadFactor .weakMixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  quadFactor .weakMixed 4 5 6 8 (24/5), -- Q_EFPR_1
  quadFactor .weakMixed 4 1 6 7 (24/5), -- Q_EHPQ_1
  quadFactor .weakMixed 4 1 6 8 (24/5), -- Q_EHPR_1
  quadFactor .weakMixed 5 6 7 8 (24/5), -- Q_FPQR_1
  spreadFactor .weakMixed 0 2 9 1 6 7 false true, -- S_ABSH_PQ_0+
  spreadFactor .weakMixed 0 2 9 1 6 7 true true, -- S_ABSH_PQ_1+
  spreadFactor .weakMixed 3 4 1 6 7 9 false true, -- S_CEHP_QS_0+
  spreadFactor .weakMixed 3 8 1 6 7 9 false true, -- S_CRHP_QS_0+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .weakMixed 0 4 9 true 1, -- T_AES+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 9 false 1, -- T_APS-
  triangleFactor .weakMixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .weakMixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .weakMixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .weakMixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .weakMixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .weakMixed 5 7 9 true 1, -- T_FQS+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .weakMixed 6 7 9 true 1, -- T_PQS+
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

private def termsN0435 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0435.txt"

/-- The 342 terms printed at N0435 give the contradiction. -/
theorem N0435_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0435, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0435 termsN0435 (by decide +kernel) z hz h

def factorsN0436 : List Expr := [
  triangleFactor .weakMixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .weakMixed 4 5 6 true 3, -- C_EFP_1
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 9, -- L9
  quadFactor .weakMixed 3 4 5 6 (1000/91), -- Q_CEFP_3
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1] -- fb

private def termsN0436 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0436.txt"

/-- The 11 terms printed at N0436 give the contradiction. -/
theorem N0436_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0436, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0436 termsN0436 (by decide +kernel) z hz h

def factorsN0439 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .weakMixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .weakMixed 0 1 9 false 3, -- C_AHS_1
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .weakMixed 3 1 8 false 3, -- C_CHR_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 5 1 8, -- Q_ABFH_2
  quadFactor .weakMixed 3 9 1 6 (24/5), -- Q_CSHP_1
  quadFactor .weakMixed 5 1 6 8 (24/5), -- Q_FHPR_1
  spreadFactor .weakMixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .weakMixed 0 5 9 true 1, -- T_AFS+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 6 9 false 1, -- T_APS-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 8 false 1, -- T_BPR-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 6 9 false 1, -- T_FPS-
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0439 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0439.txt"

/-- The 190 terms printed at N0439 give the contradiction. -/
theorem N0439_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0439, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0439 termsN0439 (by decide +kernel) z hz h

def factorsN0451 : List Expr := [
  triangleFactor .weakMixed 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .weakMixed 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .weakMixed 0 7 8 true 3, -- C_AQR_1
  triangleFactor .weakMixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .weakMixed 3 1 8 false 3, -- C_CHR_1
  triangleFactor .weakMixed 4 5 9 true 3, -- C_EFS_1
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
  quadFactor .weakMixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .weakMixed 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .weakMixed 3 4 9 6 (24/5), -- Q_CESP_1
  quadFactor .weakMixed 3 8 1 7 (24/5), -- Q_CRHQ_1
  quadFactor .weakMixed 3 9 1 6 (24/5), -- Q_CSHP_1
  quadFactor .weakMixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  spreadFactor .weakMixed 3 8 1 6 7 9 false true, -- S_CRHP_QS_0+
  spreadFactor .weakMixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 5 6 false 1, -- T_AFP-
  triangleFactor .weakMixed 0 5 8 false 1, -- T_AFR-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 0 6 9 true 1, -- T_APS+
  triangleFactor .weakMixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 3 8 true 1, -- T_BCR+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 6 9 false 1, -- T_BPS-
  triangleFactor .weakMixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0451 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0451.txt"

/-- The 377 terms printed at N0451 give the contradiction. -/
theorem N0451_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0451, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0451 termsN0451 (by decide +kernel) z hz h

def factorsN0452 : List Expr := [
  triangleFactor .weakMixed 5 1 6 true (149/20), -- C_FHP_2
  triangleFactor .weakMixed 5 1 7 true (149/20), -- C_FHQ_2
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
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0452 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0452.txt"

/-- The 66 terms printed at N0452 give the contradiction. -/
theorem N0452_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0452, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0452 termsN0452 (by decide +kernel) z hz h

def factorsN0453 : List Expr := [
  triangleFactor .weakMixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .weakMixed 2 1 8 false 3, -- C_BHR_1
  triangleFactor .weakMixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .weakMixed 4 5 9 true 3, -- C_EFS_1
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
  quadFactor .weakMixed 0 3 5 1 8, -- Q_ACFH_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 4 5 true 1, -- T_AEF+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 4 8 true 1, -- T_BER+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 6 true 1, -- T_CHP+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0453 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0453.txt"

/-- The 234 terms printed at N0453 give the contradiction. -/
theorem N0453_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0453, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0453 termsN0453 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
