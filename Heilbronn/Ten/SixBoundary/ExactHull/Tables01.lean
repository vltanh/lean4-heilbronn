module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0011 : List Expr := [
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 0 5 8 false (149/20), -- C_AFR_2
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 0 8 9 true 3, -- C_ARS_1
  triangleFactor .central 2 3 5 true (149/20), -- C_BCF_2
  triangleFactor .central 2 3 9 true (149/20), -- C_BCS_2
  triangleFactor .central 2 5 8 false (149/20), -- C_BFR_2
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 8 9 (24/5), -- Q_ABRS_1
  quadFactor .central 0 3 8 1 (1000/91), -- Q_ACRH_3
  quadFactor .central 0 6 8 9 (24/5), -- Q_APRS_1
  quadFactor .central 0 6 9 5 (24/5), -- Q_APSF_1
  quadFactor .central 0 6 9 1 (24/5), -- Q_APSH_1
  quadFactor .central 2 3 8 9 8, -- Q_BCRS_2
  quadFactor .central 2 6 4 5 8, -- Q_BPEF_2
  quadFactor .central 2 6 8 9 (24/5), -- Q_BPRS_1
  quadFactor .central 2 6 9 5 (24/5), -- Q_BPSF_1
  spreadFactor .central 0 3 8 1 6 9 false false, -- S_ACRH_PS_0-
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 7 9 true 1, -- T_AQS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 2 7 9 true 1, -- T_BQS+
  triangleFactor .central 2 8 9 true 1, -- T_BRS+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 8 false 1, -- T_CQR-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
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

private def termsN0011 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0011.txt"

/-- The 192 terms printed at N0011 give the contradiction. -/
theorem N0011_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0011, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0011 termsN0011 (by decide +kernel) z hz h

def factorsN0013 : List Expr := [
  triangleFactor .central 0 2 9 true 3, -- C_ABS_1
  triangleFactor .central 0 3 8 true 3, -- C_ACR_1
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 0 5 8 false (149/20), -- C_AFR_2
  triangleFactor .central 0 8 9 true 3, -- C_ARS_1
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 1 9 false 3, -- C_BHS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 14, -- L14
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
  quadFactor .central 0 2 8 9 (24/5), -- Q_ABRS_1
  quadFactor .central 0 2 9 5 (24/5), -- Q_ABSF_1
  quadFactor .central 2 3 9 7 (24/5), -- Q_BCSQ_1
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 7 9 true 1, -- T_AQS+
  triangleFactor .central 2 4 1 true 1, -- T_BEH+
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 1 9 false 1, -- T_BHS-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 7 true 1, -- T_CEQ+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0013 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0013.txt"

/-- The 134 terms printed at N0013 give the contradiction. -/
theorem N0013_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0013, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0013 termsN0013 (by decide +kernel) z hz h

def factorsN0014 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 8 true 3, -- C_BCR_1
  triangleFactor .central 3 4 6 true 3, -- C_CEP_1
  triangleFactor .central 3 4 7 true (149/20), -- C_CEQ_2
  triangleFactor .central 4 7 8 true 3, -- C_EQR_1
  triangleFactor .central 5 7 8 true 3, -- C_FQR_1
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 3 8 1 (1000/91), -- Q_ACRH_3
  quadFactor .central 0 6 9 1 (24/5), -- Q_APSH_1
  quadFactor .central 2 3 4 5 (1000/91), -- Q_BCEF_3
  quadFactor .central 2 3 8 1 (1000/91), -- Q_BCRH_3
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 9 6 (24/5), -- Q_CESP_1
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 5 1 7 8 (24/5), -- Q_FHQR_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 0 8 9 true 1, -- T_ARS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 8 false 1, -- T_CQR-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0014 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0014.txt"

/-- The 323 terms printed at N0014 give the contradiction. -/
theorem N0014_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0014, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0014 termsN0014 (by decide +kernel) z hz h

def factorsN0015 : List Expr := [
  triangleFactor .central 0 3 4 true (149/20), -- C_ACE_2
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 2 3 7 true 3, -- C_BCQ_1
  triangleFactor .central 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .central 3 4 6 true 3, -- C_CEP_1
  triangleFactor .central 3 1 8 false 3, -- C_CHR_1
  triangleFactor .central 5 7 8 true 3, -- C_FQR_1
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
  quadFactor .central 0 6 9 1 (24/5), -- Q_APSH_1
  quadFactor .central 0 9 5 1 (24/5), -- Q_ASFH_1
  quadFactor .central 2 3 8 1 (1000/91), -- Q_BCRH_3
  quadFactor .central 2 6 5 1 (24/5), -- Q_BPFH_1
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 9 6 (24/5), -- Q_CESP_1
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  quadFactor .central 4 1 7 8 (24/5), -- Q_EHQR_1
  quadFactor .central 5 1 7 8 (24/5), -- Q_FHQR_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 7 true 1, -- T_AEQ+
  triangleFactor .central 0 4 8 false 1, -- T_AER-
  triangleFactor .central 0 4 9 true 1, -- T_AES+
  triangleFactor .central 0 5 1 true 1, -- T_AFH+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 7 9 false 1, -- T_CQS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 1 8 true 1, -- T_EHR+
  triangleFactor .central 4 1 9 true 1, -- T_EHS+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 7 false 1, -- T_FPQ-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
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

private def termsN0015 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0015.txt"

/-- The 318 terms printed at N0015 give the contradiction. -/
theorem N0015_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0015, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0015 termsN0015 (by decide +kernel) z hz h

def factorsN0022 : List Expr := [
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 9 true (149/20), -- C_BCS_2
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
  quadFactor .central 0 2 3 8 (24/5), -- Q_ABCR_1
  quadFactor .central 0 2 6 9 (24/5), -- Q_ABPS_1
  quadFactor .central 0 6 8 9 (24/5), -- Q_APRS_1
  quadFactor .central 2 3 8 9 8, -- Q_BCRS_2
  quadFactor .central 2 6 8 9 (24/5), -- Q_BPRS_1
  quadFactor .central 2 6 9 1 (24/5), -- Q_BPSH_1
  quadFactor .central 3 8 1 7 (24/5), -- Q_CRHQ_1
  spreadFactor .central 2 3 8 1 6 9 false false, -- S_BCRH_PS_0-
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 7 9 true 1, -- T_BQS+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 9 false 1, -- T_CQS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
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

private def termsN0022 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0022.txt"

/-- The 238 terms printed at N0022 give the contradiction. -/
theorem N0022_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0022, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0022 termsN0022 (by decide +kernel) z hz h

def factorsN0025 : List Expr := [
  triangleFactor .central 0 2 9 true 3, -- C_ABS_1
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 0 8 9 true 3, -- C_ARS_1
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 2 5 1 true (149/20), -- C_BFH_2
  triangleFactor .central 2 1 9 false 3, -- C_BHS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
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
  quadFactor .central 0 2 3 9 8, -- Q_ABCS_2
  quadFactor .central 0 3 8 9 8, -- Q_ACRS_2
  quadFactor .central 2 3 5 9 (24/5), -- Q_BCFS_1
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 9 true 1, -- T_ACS+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 7 9 true 1, -- T_AQS+
  triangleFactor .central 0 8 9 true 1, -- T_ARS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 9 true 1, -- T_BCS+
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 5 7 true 1, -- T_BFQ+
  triangleFactor .central 2 5 9 true 1, -- T_BFS+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 1 9 true 1, -- T_EHS+
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 7 9 false 1, -- T_FQS-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0025 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0025.txt"

/-- The 176 terms printed at N0025 give the contradiction. -/
theorem N0025_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0025, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0025 termsN0025 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
