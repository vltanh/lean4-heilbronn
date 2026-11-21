module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0212 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 5 6 9 true 3, -- C_FPS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 10 12 false, -- DX_RS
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
  quadFactor .mixed 0 2 4 6 (24/5), -- Q_ABEP_1
  quadFactor .mixed 0 2 8 6 (24/5), -- Q_ABRP_1
  quadFactor .mixed 2 9 5 6 8, -- Q_BSFP_2
  quadFactor .mixed 4 9 5 7 (24/5), -- Q_ESFQ_1
  quadFactor .mixed 5 6 7 9 (24/5), -- Q_FPQS_1
  spreadFactor .mixed 0 2 8 1 6 7 true true, -- S_ABRH_PQ_1+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .mixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .mixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 8 9 true 1, -- T_HRS+
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .mixed 6 8 9 false 1, -- T_PRS-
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

private def termsX0212 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0212.txt"

/-- The 364 terms printed at X0212 give the contradiction. -/
theorem X0212_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0212, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0212 termsX0212 (by decide +kernel) z hz h

def factorsX0213 : List Expr := [
  triangleFactor .mixed 2 4 6 true 3, -- C_BEP_1
  triangleFactor .mixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .mixed 5 6 9 true 3, -- C_FPS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 0 2 4 6 (24/5), -- Q_ABEP_1
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 2 3 1 6 (24/5), -- Q_BCHP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 4 9 true 1, -- T_BES+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0213 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0213.txt"

/-- The 72 terms printed at X0213 give the contradiction. -/
theorem X0213_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0213, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0213 termsX0213 (by decide +kernel) z hz h

def factorsX0214 : List Expr := [
  triangleFactor .mixed 0 2 9 true 3, -- C_ABS_1
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 10 12 false, -- DX_RS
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
  quadFactor .mixed 0 9 5 1 8, -- Q_ASFH_2
  quadFactor .mixed 2 3 8 1 (24/5), -- Q_BCRH_1
  quadFactor .mixed 5 1 6 9 (24/5), -- Q_FHPS_1
  spreadFactor .mixed 0 2 9 1 6 7 true true, -- S_ABSH_PQ_1+
  spreadFactor .mixed 0 3 5 1 7 8 true true, -- S_ACFH_QR_1+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .mixed 0 8 9 false 1, -- T_ARS-
  triangleFactor .mixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 4 5 true 1, -- T_BEF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 1 9 false 1, -- T_EHS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .mixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 6 8 false 1, -- T_FPR-
  triangleFactor .mixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 8 9 true 1, -- T_HRS+
  triangleFactor .mixed 6 8 9 false 1, -- T_PRS-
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

private def termsX0214 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0214.txt"

/-- The 280 terms printed at X0214 give the contradiction. -/
theorem X0214_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0214, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0214 termsX0214 (by decide +kernel) z hz h

def factorsX0215 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 4 6 true 3, -- C_AEP_1
  triangleFactor .mixed 0 1 9 false (4427/500), -- C_AHS_3
  triangleFactor .mixed 0 6 9 false 3, -- C_APS_1
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .mixed 3 6 9 false 3, -- C_CPS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 12 false, -- DX_PS
  separationFactor .mixed 0 8 12 false, -- DX_QS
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
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 0 4 9 6 (24/5), -- Q_AESP_1
  quadFactor .mixed 0 9 5 1 (1000/91), -- Q_ASFH_3
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 7 true 1, -- T_AEQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 7 9 false 1, -- T_AQS-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 9 false 1, -- T_BHS-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 6 7 9 true 1, -- T_PQS+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0215 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0215.txt"

/-- The 131 terms printed at X0215 give the contradiction. -/
theorem X0215_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0215, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0215 termsX0215 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
