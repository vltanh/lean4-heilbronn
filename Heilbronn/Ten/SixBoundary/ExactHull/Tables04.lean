module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0054 : List Expr := [
  triangleFactor .central 4 6 7 false (149/20), -- C_EPQ_2
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 19, -- L19
  boxFactor .central 7, -- L7
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0054 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0054.txt"

/-- The 7 terms printed at N0054 give the contradiction. -/
theorem N0054_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0054, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0054 termsN0054 (by decide +kernel) z hz h

def factorsN0061 : List Expr := [
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 3 4 6 true (149/20), -- C_CEP_2
  boxFactor .central 1, -- L1
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 7, -- L7
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1] -- T_HPQ-

private def termsN0061 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0061.txt"

/-- The 17 terms printed at N0061 give the contradiction. -/
theorem N0061_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0061, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0061 termsN0061 (by decide +kernel) z hz h

def factorsN0066 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .central 4 5 7 true (149/20), -- C_EFQ_2
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 6 8 5 (24/5), -- Q_APRF_1
  quadFactor .central 2 6 8 5 (24/5), -- Q_BPRF_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0066 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0066.txt"

/-- The 126 terms printed at N0066 give the contradiction. -/
theorem N0066_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0066, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0066 termsN0066 (by decide +kernel) z hz h

def factorsN0068 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 2 3 5 true (149/20), -- C_BCF_2
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 1 7 8 true 3, -- C_HQR_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 3 8 8, -- Q_ABCR_2
  quadFactor .central 2 6 8 5 (24/5), -- Q_BPRF_1
  quadFactor .central 3 5 1 7 (24/5), -- Q_CFHQ_1
  quadFactor .central 4 5 1 7 8, -- Q_EFHQ_2
  quadFactor .central 5 1 7 6 (24/5), -- Q_FHQP_1
  quadFactor .central 5 1 7 8 (24/5), -- Q_FHQR_1
  quadFactor .central 1 7 6 8 (24/5), -- Q_HQPR_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 5 7 false 1, -- T_BFQ-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 7 8 true 1, -- T_BQR+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 7 false 1, -- T_FPQ-
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0068 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0068.txt"

/-- The 151 terms printed at N0068 give the contradiction. -/
theorem N0068_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0068, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0068 termsN0068 (by decide +kernel) z hz h

def factorsN0069 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 0 6 8 true 3, -- C_APR_1
  triangleFactor .central 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 4 5 9 true 3, -- C_EFS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 8 (24/5), -- Q_ABPR_1
  quadFactor .central 0 2 8 5 (24/5), -- Q_ABRF_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 5 9 (24/5), -- Q_CEFS_1
  quadFactor .central 4 5 1 7 8, -- Q_EFHQ_2
  quadFactor .central 5 1 7 6 (24/5), -- Q_FHQP_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 9 true 1, -- T_ACS+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 0 7 9 true 1, -- T_AQS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 7 true 1, -- T_BEQ+
  triangleFactor .central 2 4 8 true 1, -- T_BER+
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 2 8 9 true 1, -- T_BRS+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 7 false 1, -- T_FPQ-
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0069 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0069.txt"

/-- The 214 terms printed at N0069 give the contradiction. -/
theorem N0069_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0069, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0069 termsN0069 (by decide +kernel) z hz h

def factorsN0072 : List Expr := [
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 0 4 9 true 3, -- C_AES_1
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 0 8 9 true 3, -- C_ARS_1
  triangleFactor .central 2 3 9 true (149/20), -- C_BCS_2
  triangleFactor .central 2 6 9 true 3, -- C_BPS_1
  triangleFactor .central 2 8 9 true 3, -- C_BRS_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 4 5 9 true 3, -- C_EFS_1
  triangleFactor .central 1 7 8 true 3, -- C_HQR_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 9 (24/5), -- Q_ABPS_1
  quadFactor .central 0 2 8 9 (24/5), -- Q_ABRS_1
  quadFactor .central 0 4 8 9 (24/5), -- Q_AERS_1
  quadFactor .central 2 4 8 9 (24/5), -- Q_BERS_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 4 5 1 7 8, -- Q_EFHQ_2
  quadFactor .central 1 7 6 8 (24/5), -- Q_HQPR_1
  spreadFactor .central 0 3 8 1 6 9 false false, -- S_ACRH_PS_0-
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 5 true 1, -- T_ABF+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 8 true 1, -- T_AER+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 7 9 true 1, -- T_AQS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 2 7 9 true 1, -- T_BQS+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 9 false 1, -- T_FQS-
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0072 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0072.txt"

/-- The 316 terms printed at N0072 give the contradiction. -/
theorem N0072_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0072, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0072 termsN0072 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
