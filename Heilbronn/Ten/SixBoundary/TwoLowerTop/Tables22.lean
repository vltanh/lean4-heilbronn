module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0207 : List Expr := [
  quadFactor .mixed 0 2 4 5 (1000/91), -- Q_ABEF_3
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1] -- fb

private def termsX0207 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0207.txt"

/-- The 2 terms printed at X0207 give the contradiction. -/
theorem X0207_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0207, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0207 termsX0207 (by decide +kernel) z hz h

def factorsX0208 : List Expr := [
  triangleFactor .mixed 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .mixed 0 7 8 true 3, -- C_AQR_1
  triangleFactor .mixed 0 8 9 false 3, -- C_ARS_1
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 10 12 false, -- DX_RS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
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
  quadFactor .mixed 0 4 9 8 (24/5), -- Q_AESR_1
  quadFactor .mixed 0 7 5 1 8, -- Q_AQFH_2
  quadFactor .mixed 0 7 8 1 (24/5), -- Q_AQRH_1
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 2 3 1 6 (24/5), -- Q_BCHP_1
  quadFactor .mixed 3 5 8 6 (24/5), -- Q_CFRP_1
  quadFactor .mixed 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .mixed 4 5 1 7 (24/5), -- Q_EFHQ_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 true 1, -- T_APR+
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 0 8 9 false 1, -- T_ARS-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .mixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 1 8 false 1, -- T_CHR-
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 6 8 true 1, -- T_HPR+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
  triangleFactor .mixed 1 8 9 true 1, -- T_HRS+
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .mixed 6 8 9 false 1, -- T_PRS-
  triangleFactor .mixed 7 8 9 false 1, -- T_QRS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0208 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0208.txt"

/-- The 324 terms printed at X0208 give the contradiction. -/
theorem X0208_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0208, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0208 termsX0208 (by decide +kernel) z hz h

def factorsX0210 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 2 4 5 true (149/20), -- C_BEF_2
  triangleFactor .mixed 2 5 9 false (149/20), -- C_BFS_2
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 6 9 false 1, -- T_CPS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 13 - coordinate .mixed 3 - k s] -- top_y_S

private def termsX0210 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0210.txt"

/-- The 51 terms printed at X0210 give the contradiction. -/
theorem X0210_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0210, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0210 termsX0210 (by decide +kernel) z hz h

def factorsX0211 : List Expr := [
  triangleFactor .mixed 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 3 5 6 true (149/20), -- C_CFP_2
  triangleFactor .mixed 4 5 6 true 3, -- C_EFP_1
  triangleFactor .mixed 5 6 9 true 3, -- C_FPS_1
  triangleFactor .mixed 1 7 9 true 3, -- C_HQS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 10 12 false, -- DX_RS
  separationFactor .mixed 1 9 11 false, -- DY_QR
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
  quadFactor .mixed 0 2 9 1 (1000/91), -- Q_ABSH_3
  quadFactor .mixed 0 9 5 1 8, -- Q_ASFH_2
  quadFactor .mixed 2 9 5 6 8, -- Q_BSFP_2
  quadFactor .mixed 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .mixed 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .mixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  spreadFactor .mixed 3 9 1 6 7 8 true true, -- S_CSHP_QR_1+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 2 8 true 1, -- T_ABR+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 5 7 true 1, -- T_CFQ+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 1 8 false 1, -- T_CHR-
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .mixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
  triangleFactor .mixed 1 8 9 true 1, -- T_HRS+
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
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
  (1 - coordinate .mixed 3) * (coordinate .mixed 12 - coordinate .mixed 4) - k s, -- top_px_S
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0211 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0211.txt"

/-- The 367 terms printed at X0211 give the contradiction. -/
theorem X0211_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0211, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0211 termsX0211 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
