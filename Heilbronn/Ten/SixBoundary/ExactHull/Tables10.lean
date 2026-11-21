module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0155 : List Expr := [
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 3 4 6 true 3, -- C_CEP_1
  triangleFactor .central 3 6 8 false 3, -- C_CPR_1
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 9 7 (24/5), -- Q_ABSQ_1
  quadFactor .central 0 6 8 1 (24/5), -- Q_APRH_1
  quadFactor .central 0 9 8 1 8, -- Q_ASRH_2
  quadFactor .central 2 9 8 1 8, -- Q_BSRH_2
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 9 false 1, -- T_CQS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 6 9 true 1, -- T_EPS+
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0155 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0155.txt"

/-- The 309 terms printed at N0155 give the contradiction. -/
theorem N0155_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0155, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0155 termsN0155 (by decide +kernel) z hz h

def factorsN0156 : List Expr := [
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 4 7 true 3, -- C_AEQ_1
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 0 8 9 false 3, -- C_ARS_1
  triangleFactor .central 2 4 8 true (149/20), -- C_BER_2
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 2 8 9 false 3, -- C_BRS_1
  triangleFactor .central 4 6 8 false 3, -- C_EPR_1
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
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 9 7 (24/5), -- Q_ABSQ_1
  quadFactor .central 0 2 9 8 (24/5), -- Q_ABSR_1
  quadFactor .central 4 5 1 6 8, -- Q_EFHP_2
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 4 true 1, -- T_ABE+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 9 true 1, -- T_AES+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 1 6 false 1, -- T_BHP-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 7 9 false 1, -- T_CQS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 6 true 1, -- T_EFP+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 1 7 true 1, -- T_EHQ+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0156 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0156.txt"

/-- The 227 terms printed at N0156 give the contradiction. -/
theorem N0156_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0156, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0156 termsN0156 (by decide +kernel) z hz h

def factorsN0161 : List Expr := [
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .central 3 5 6 true (149/20), -- C_CFP_2
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 2, -- L2
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5)] -- Q_ABPH_1

private def termsN0161 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0161.txt"

/-- The 11 terms printed at N0161 give the contradiction. -/
theorem N0161_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0161, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0161 termsN0161 (by decide +kernel) z hz h

def factorsN0162 : List Expr := [
  triangleFactor .central 0 1 6 false 3, -- C_AHP_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 3 5 6 true (149/20), -- C_CFP_2
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 2, -- L2
  boxFactor .central 5, -- L5
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  coordinate .central 5 - coordinate .central 0] -- ha

private def termsN0162 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0162.txt"

/-- The 11 terms printed at N0162 give the contradiction. -/
theorem N0162_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0162, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0162 termsN0162 (by decide +kernel) z hz h

def factorsN0172 : List Expr := [
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 2 3 5 true (149/20), -- C_BCF_2
  triangleFactor .central 2 3 7 true 3, -- C_BCQ_1
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 2 6 8 true 3, -- C_BPR_1
  triangleFactor .central 3 4 5 true (149/20), -- C_CEF_2
  triangleFactor .central 3 4 6 true 3, -- C_CEP_1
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
  quadFactor .central 0 3 9 7 (24/5), -- Q_ACSQ_1
  quadFactor .central 2 3 9 5 8, -- Q_BCSF_2
  quadFactor .central 2 3 9 7 (24/5), -- Q_BCSQ_1
  quadFactor .central 2 6 8 1 (24/5), -- Q_BPRH_1
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 3 4 8 7 (24/5), -- Q_CERQ_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 9 false 1, -- T_AES-
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 1 6 false 1, -- T_AHP-
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 8 true 1, -- T_BQR+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 false 1, -- T_CFR-
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 8 false 1, -- T_CQR-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 9 true 1, -- T_EPS+
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 7 false 1, -- T_FPQ-
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0172 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0172.txt"

/-- The 193 terms printed at N0172 give the contradiction. -/
theorem N0172_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0172, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0172 termsN0172 (by decide +kernel) z hz h

def factorsN0174 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 3 4 5 true (149/20), -- C_CEF_2
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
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
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0174 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0174.txt"

/-- The 69 terms printed at N0174 give the contradiction. -/
theorem N0174_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0174, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0174 termsN0174 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
