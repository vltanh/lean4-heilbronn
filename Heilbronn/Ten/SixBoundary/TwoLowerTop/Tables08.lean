module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0126 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 2 3 5 true (149/20), -- C_BCF_2
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 2 6 8 true 3, -- C_BPR_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 11 false, -- DY_PR
  separationFactor .central 1 9 11 false, -- DY_QR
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 3 8 8, -- Q_ABCR_2
  quadFactor .central 2 6 8 5 (24/5), -- Q_BPRF_1
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 7 8 true 1, -- T_BQR+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsX0126 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0126.txt"

/-- The 104 terms printed at X0126 give the contradiction. -/
theorem X0126_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0126, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0126 termsX0126 (by decide +kernel) z hz h

def factorsX0127 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 0 6 8 true 3, -- C_APR_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 5 7 9 true 3, -- C_FQS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 11 false, -- DY_PR
  separationFactor .central 1 7 13 false, -- DY_PS
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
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
  quadFactor .central 0 2 6 5 (24/5), -- Q_ABPF_1
  quadFactor .central 0 2 8 5 (24/5), -- Q_ABRF_1
  quadFactor .central 0 2 9 5 8, -- Q_ABSF_2
  quadFactor .central 0 6 9 5 8, -- Q_APSF_2
  quadFactor .central 2 6 9 5 (24/5), -- Q_BPSF_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 2 8 9 false 1, -- T_BRS-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 7 false 1, -- T_FPQ-
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 true 1, -- T_HRS+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0127 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0127.txt"

/-- The 299 terms printed at X0127 give the contradiction. -/
theorem X0127_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0127, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0127 termsX0127 (by decide +kernel) z hz h

def factorsX0129 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 4 9 true 3, -- C_BES_1
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 5 6 9 true 3, -- C_FPS_1
  triangleFactor .central 1 7 9 true 3, -- C_HQS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 8 10 false, -- DX_QR
  separationFactor .central 0 8 12 false, -- DX_QS
  separationFactor .central 0 10 12 false, -- DX_RS
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 11 false, -- DY_PR
  separationFactor .central 1 7 13 false, -- DY_PS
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
  quadFactor .central 0 2 4 7 (24/5), -- Q_ABEQ_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 6 9 5 (24/5), -- Q_APSF_1
  quadFactor .central 2 3 4 7 (24/5), -- Q_BCEQ_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  quadFactor .central 5 7 6 9 (24/5), -- Q_FQPS_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 6 true 1, -- T_AEP+
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 true 1, -- T_HRS+
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0129 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0129.txt"

/-- The 371 terms printed at X0129 give the contradiction. -/
theorem X0129_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0129, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0129 termsX0129 (by decide +kernel) z hz h

def factorsX0131 : List Expr := [
  triangleFactor .central 0 2 4 true 3, -- C_ABE_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 4 9 true 3, -- C_BES_1
  triangleFactor .central 5 7 9 true 3, -- C_FQS_1
  triangleFactor .central 1 7 9 true 3, -- C_HQS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 8 10 false, -- DX_QR
  separationFactor .central 0 8 12 false, -- DX_QS
  separationFactor .central 0 10 12 false, -- DX_RS
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 11 false, -- DY_PR
  separationFactor .central 1 7 13 false, -- DY_PS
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
  quadFactor .central 0 2 4 7 (24/5), -- Q_ABEQ_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 8 5 1 (24/5), -- Q_ARFH_1
  quadFactor .central 0 9 5 1 8, -- Q_ASFH_2
  quadFactor .central 2 6 9 5 (24/5), -- Q_BPSF_1
  quadFactor .central 4 9 5 7 (24/5), -- Q_ESFQ_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 true 1, -- T_HRS+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0131 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0131.txt"

/-- The 331 terms printed at X0131 give the contradiction. -/
theorem X0131_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0131, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0131 termsX0131 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
