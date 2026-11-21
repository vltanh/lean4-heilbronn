module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0407 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 4 5 1 true (149/20), -- C_EFH_2
  triangleFactor .mixed 4 5 8 true 3, -- C_EFR_1
  triangleFactor .mixed 4 6 9 false 3, -- C_EPS_1
  triangleFactor .mixed 5 1 9 true 3, -- C_FHS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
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
  quadFactor .mixed 4 5 1 7 8, -- Q_EFHQ_2
  quadFactor .mixed 4 9 1 6 (24/5), -- Q_ESHP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .mixed 0 4 7 true 1, -- T_AEQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .mixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .mixed 4 1 8 false 1, -- T_EHR-
  triangleFactor .mixed 4 1 9 false 1, -- T_EHS-
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsN0407 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0407.txt"

/-- The 270 terms printed at N0407 give the contradiction. -/
theorem N0407_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0407, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0407 termsN0407 (by decide +kernel) z hz h

def factorsN0408 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .weakMixed 4 5 1 true (149/20), -- C_EFH_2
  triangleFactor .weakMixed 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .weakMixed 5 6 9 true 3, -- C_FPS_1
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
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 4 5 1 7 8, -- Q_EFHQ_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 4 true 1, -- T_ACE+
  triangleFactor .weakMixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 9 false 1, -- T_APS-
  triangleFactor .weakMixed 0 7 9 false 1, -- T_AQS-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 4 9 true 1, -- T_BES+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 1 9 false 1, -- T_EHS-
  triangleFactor .weakMixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .weakMixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .weakMixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .weakMixed 5 7 9 true 1, -- T_FQS+
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 6 7 9 false 1, -- T_PQS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0408 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0408.txt"

/-- The 161 terms printed at N0408 give the contradiction. -/
theorem N0408_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0408, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0408 termsN0408 (by decide +kernel) z hz h

def factorsN0416 : List Expr := [
  triangleFactor .weakMixed 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .weakMixed 4 5 6 true 3, -- C_EFP_1
  triangleFactor .weakMixed 4 1 6 true (149/20), -- C_EHP_2
  triangleFactor .weakMixed 4 1 7 true (149/20), -- C_EHQ_2
  triangleFactor .weakMixed 4 6 9 false 3, -- C_EPS_1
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
  quadFactor .weakMixed 3 4 1 7 8, -- Q_CEHQ_2
  quadFactor .weakMixed 3 8 1 7 (24/5), -- Q_CRHQ_1
  spreadFactor .weakMixed 3 4 1 6 7 9 true true, -- S_CEHP_QS_1+
  spreadFactor .weakMixed 3 4 9 6 7 8 true true, -- S_CESP_QR_1+
  spreadFactor .weakMixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .weakMixed 0 5 6 false 1, -- T_AFP-
  triangleFactor .weakMixed 0 5 7 false 1, -- T_AFQ-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 8 true 1, -- T_BCR+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .weakMixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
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

private def termsN0416 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0416.txt"

/-- The 213 terms printed at N0416 give the contradiction. -/
theorem N0416_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0416, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0416 termsN0416 (by decide +kernel) z hz h

def factorsN0417 : List Expr := [
  triangleFactor .weakMixed 4 1 6 true (149/20), -- C_EHP_2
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
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  coordinate .weakMixed 1 * (coordinate .weakMixed 5 - coordinate .weakMixed 7) - k (2*s), -- Py
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 5 6 7 true 1, -- T_FPQ+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0417 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0417.txt"

/-- The 74 terms printed at N0417 give the contradiction. -/
theorem N0417_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0417, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0417 termsN0417 (by decide +kernel) z hz h

def factorsN0420 : List Expr := [
  triangleFactor .weakMixed 0 2 9 true 3, -- C_ABS_1
  triangleFactor .weakMixed 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .weakMixed 0 5 8 false (149/20), -- C_AFR_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  spreadFactor .weakMixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 1 true 1, -- T_ABH+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 5 6 false 1, -- T_AFP-
  triangleFactor .weakMixed 0 5 9 false 1, -- T_AFS-
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 6 9 true 1, -- T_APS+
  triangleFactor .weakMixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0420 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0420.txt"

/-- The 77 terms printed at N0420 give the contradiction. -/
theorem N0420_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0420, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0420 termsN0420 (by decide +kernel) z hz h

def factorsN0421 : List Expr := [
  triangleFactor .weakMixed 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 0 8 9 true 3, -- C_ARS_1
  triangleFactor .weakMixed 2 3 1 true 3, -- C_BCH_1
  triangleFactor .weakMixed 3 4 6 true (149/20), -- C_CEP_2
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
  quadFactor .weakMixed 0 2 5 1 8, -- Q_ABFH_2
  quadFactor .weakMixed 0 3 8 6 (24/5), -- Q_ACRP_1
  quadFactor .weakMixed 2 3 8 6 (24/5), -- Q_BCRP_1
  quadFactor .weakMixed 3 5 9 6 (24/5), -- Q_CFSP_1
  quadFactor .weakMixed 3 9 1 6 (24/5), -- Q_CSHP_1
  spreadFactor .weakMixed 3 8 1 6 7 9 true true, -- S_CRHP_QS_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 6 9 true 1, -- T_APS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .weakMixed 2 4 5 true 1, -- T_BEF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .weakMixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 6 9 false 1, -- T_FPS-
  triangleFactor .weakMixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .weakMixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0421 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0421.txt"

/-- The 265 terms printed at N0421 give the contradiction. -/
theorem N0421_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0421, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0421 termsN0421 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
