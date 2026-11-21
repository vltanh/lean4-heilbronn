module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0236 : List Expr := [
  triangleFactor .central 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 1 8 false 3, -- C_BHR_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 5 1 6 true 3, -- C_FHP_1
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
  quadFactor .central 0 2 3 4 (24/5), -- Q_ABCE_1
  quadFactor .central 0 2 3 9 (24/5), -- Q_ABCS_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 3 5 1 7 (24/5), -- Q_CFHQ_1
  quadFactor .central 4 5 1 6 8, -- Q_EFHP_2
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  quadFactor .central 4 5 8 6 (24/5), -- Q_EFRP_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  quadFactor .central 5 7 6 9 (24/5), -- Q_FQPS_1
  spreadFactor .central 2 3 5 1 6 8 true true, -- S_BCFH_PR_1+
  spreadFactor .central 4 5 7 6 8 9 true false, -- S_EFQP_RS_1-
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 8 true 1, -- T_AFR+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 4 7 true 1, -- T_BEQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 1 9 true 1, -- T_EHS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0236 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0236.txt"

/-- The 355 terms printed at N0236 give the contradiction. -/
theorem N0236_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0236, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0236 termsN0236 (by decide +kernel) z hz h

def factorsN0238 : List Expr := [
  triangleFactor .central 0 2 5 true 3, -- C_ABF_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 3 9 true 3, -- C_BCS_1
  triangleFactor .central 2 5 1 true (149/20), -- C_BFH_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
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
  quadFactor .central 0 2 3 9 (24/5), -- Q_ABCS_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 3 9 1 8, -- Q_ACSH_2
  quadFactor .central 2 3 4 8 8, -- Q_BCER_2
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 4 5 8 6 (24/5), -- Q_EFRP_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 5 8 true 1, -- T_BFR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0238 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0238.txt"

/-- The 164 terms printed at N0238 give the contradiction. -/
theorem N0238_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0238, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0238 termsN0238 (by decide +kernel) z hz h

def factorsN0239 : List Expr := [
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 2 3 5 true (149/20), -- C_BCF_2
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 4 6 8 false 3, -- C_EPR_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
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
  quadFactor .central 0 2 3 9 (24/5), -- Q_ABCS_1
  quadFactor .central 0 3 4 7 8, -- Q_ACEQ_2
  quadFactor .central 0 8 5 1 (24/5), -- Q_ARFH_1
  quadFactor .central 2 3 4 8 8, -- Q_BCER_2
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 3 4 7 6 (24/5), -- Q_CEQP_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 3 5 1 7 (24/5), -- Q_CFHQ_1
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  quadFactor .central 4 5 8 6 (24/5), -- Q_EFRP_1
  quadFactor .central 5 1 7 6 (24/5), -- Q_FHQP_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  1 - (coordinate .central 5 - coordinate .central 3) * (coordinate .central 2 - coordinate .central 4) - k (8*s), -- Qup
  spreadFactor .central 2 9 5 1 7 8 false true, -- S_BSFH_QR_0+
  spreadFactor .central 4 5 7 6 8 9 false false, -- S_EFQP_RS_0-
  spreadFactor .central 4 5 7 6 8 9 true false, -- S_EFQP_RS_1-
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 9 false 1, -- T_CQS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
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
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0239 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0239.txt"

/-- The 335 terms printed at N0239 give the contradiction. -/
theorem N0239_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0239, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0239 termsN0239 (by decide +kernel) z hz h

def factorsN0241 : List Expr := [
  triangleFactor .central 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 5 1 7 true 3, -- C_FHQ_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 8 10 false, -- DX_QR
  separationFactor .central 0 8 12 false, -- DX_QS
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
  quadFactor .central 0 2 5 1 8, -- Q_ABFH_2
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 8 true 1, -- T_AFR+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0241 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0241.txt"

/-- The 363 terms printed at N0241 give the contradiction. -/
theorem N0241_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0241, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0241 termsN0241 (by decide +kernel) z hz h

def factorsN0244 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 0 4 8 true (149/20), -- C_AER_2
  triangleFactor .central 0 1 6 false 3, -- C_AHP_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 8 true (149/20), -- C_BCR_2
  triangleFactor .central 2 4 8 true (149/20), -- C_BER_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 5 1 7 true 3, -- C_FHQ_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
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
  quadFactor .central 0 2 6 8 (24/5), -- Q_ABPR_1
  quadFactor .central 0 3 4 8 (1000/91), -- Q_ACER_3
  quadFactor .central 2 3 4 7 (24/5), -- Q_BCEQ_1
  quadFactor .central 2 3 4 9 (24/5), -- Q_BCES_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 4 5 1 7 8, -- Q_EFHQ_2
  quadFactor .central 4 5 7 6 (24/5), -- Q_EFQP_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 4 true 1, -- T_ABE+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 7 true 1, -- T_AEQ+
  triangleFactor .central 0 4 9 true 1, -- T_AES+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 8 true 1, -- T_BQR+
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0244 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0244.txt"

/-- The 322 terms printed at N0244 give the contradiction. -/
theorem N0244_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0244, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0244 termsN0244 (by decide +kernel) z hz h

def factorsN0246 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .central 0 4 5 true 3, -- C_AEF_1
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 0 4 8 true (149/20), -- C_AER_2
  triangleFactor .central 0 8 9 false 3, -- C_ARS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 4 5 true 3, -- C_BEF_1
  triangleFactor .central 2 1 8 false 3, -- C_BHR_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 16, -- L16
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
  quadFactor .central 0 2 4 8 8, -- Q_ABER_2
  quadFactor .central 0 2 9 8 (24/5), -- Q_ABSR_1
  quadFactor .central 2 3 9 7 (24/5), -- Q_BCSQ_1
  quadFactor .central 2 3 9 8 (24/5), -- Q_BCSR_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 4 5 8 7 (24/5), -- Q_EFRQ_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 5 8 true 1, -- T_BFR+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 7 true 1, -- T_CEQ+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0246 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0246.txt"

/-- The 168 terms printed at N0246 give the contradiction. -/
theorem N0246_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0246, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0246 termsN0246 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
