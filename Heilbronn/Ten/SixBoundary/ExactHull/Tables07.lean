module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0108 : List Expr := [
  triangleFactor .central 5 6 7 false (149/20), -- C_FPQ_2
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 9, -- L9
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1] -- T_HPQ-

private def termsN0108 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0108.txt"

/-- The 7 terms printed at N0108 give the contradiction. -/
theorem N0108_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0108, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0108 termsN0108 (by decide +kernel) z hz h

def factorsN0116 : List Expr := [
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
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
  quadFactor .central 0 2 3 9 (24/5), -- Q_ABCS_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 2 6 5 1 (24/5), -- Q_BPFH_1
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 4 5 6 9 (24/5), -- Q_EFPS_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 2 4 9 false 1, -- T_BES-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 9 true 1, -- T_EPS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0116 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0116.txt"

/-- The 223 terms printed at N0116 give the contradiction. -/
theorem N0116_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0116, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0116 termsN0116 (by decide +kernel) z hz h

def factorsN0117 : List Expr := [
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 3 6 8 false 3, -- C_CPR_1
  triangleFactor .central 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .central 4 5 9 true 3, -- C_EFS_1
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
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 8 9 false 1, -- T_BRS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0117 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0117.txt"

/-- The 196 terms printed at N0117 give the contradiction. -/
theorem N0117_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0117, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0117 termsN0117 (by decide +kernel) z hz h

def factorsN0118 : List Expr := [
  triangleFactor .central 0 2 9 true 3, -- C_ABS_1
  triangleFactor .central 0 3 4 true (149/20), -- C_ACE_2
  triangleFactor .central 0 3 9 true 3, -- C_ACS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 2 8 9 false 3, -- C_BRS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 6 9 1 (24/5), -- Q_APSH_1
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 6 9 true 1, -- T_EPS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 8 true 1, -- T_HPR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0118 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0118.txt"

/-- The 159 terms printed at N0118 give the contradiction. -/
theorem N0118_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0118, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0118 termsN0118 (by decide +kernel) z hz h

def factorsN0120 : List Expr := [
  triangleFactor .central 0 5 9 false 3, -- C_AFS_1
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 0 7 9 false 3, -- C_AQS_1
  triangleFactor .central 0 8 9 false 3, -- C_ARS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 2 8 9 false 3, -- C_BRS_1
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
  quadFactor .central 0 2 9 8 (24/5), -- Q_ABSR_1
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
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

private def termsN0120 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0120.txt"

/-- The 299 terms printed at N0120 give the contradiction. -/
theorem N0120_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0120, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0120 termsN0120 (by decide +kernel) z hz h

def factorsN0123 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 2 3 7 true 3, -- C_BCQ_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 3 8 7 6 (24/5), -- Q_CRQP_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 4 8 true 1, -- T_BER+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0123 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0123.txt"

/-- The 162 terms printed at N0123 give the contradiction. -/
theorem N0123_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0123, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0123 termsN0123 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
