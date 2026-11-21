module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0075 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 2 4 6 true (149/20), -- C_BEP_2
  triangleFactor .mixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7] -- low_P

private def termsX0075 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0075.txt"

/-- The manuscript's 23 terms at X0075 give the contradiction. -/
theorem X0075_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0075, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0075 termsX0075 (by decide +kernel) z hz h

def factorsX0076 : List Expr := [
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .mixed 0 6 8 false 3, -- C_APR_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .mixed 3 6 8 false 3, -- C_CPR_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 8 10 false, -- DX_QR
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 0 2 8 6 (24/5), -- Q_ABRP_1
  quadFactor .mixed 2 3 8 6 (24/5), -- Q_BCRP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 0 7 8 false 1, -- T_AQR-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .mixed 4 7 8 true 1, -- T_EQR+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9] -- low_Q

private def termsX0076 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0076.txt"

/-- The manuscript's 94 terms at X0076 give the contradiction. -/
theorem X0076_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0076, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0076 termsX0076 (by decide +kernel) z hz h

def factorsX0080 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 0 1 8 false 3, -- C_AHR_1
  triangleFactor .mixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .mixed 4 5 6 true 3, -- C_EFP_1
  triangleFactor .mixed 4 5 7 true 3, -- C_EFQ_1
  triangleFactor .mixed 4 7 9 false 3, -- C_EQS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 1 9 11 false, -- DY_QR
  separationFactor .mixed 1 9 13 false, -- DY_QS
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
  quadFactor .mixed 0 2 9 1 (24/5), -- Q_ABSH_1
  quadFactor .mixed 2 3 4 5 8, -- Q_BCEF_2
  quadFactor .mixed 2 3 4 8 (24/5), -- Q_BCER_1
  quadFactor .mixed 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .mixed 3 4 5 7 (24/5), -- Q_CEFQ_1
  quadFactor .mixed 3 4 8 6 (24/5), -- Q_CERP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 4 8 true 1, -- T_AER+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 4 8 true 1, -- T_BER+
  triangleFactor .mixed 2 5 7 false 1, -- T_BFQ-
  triangleFactor .mixed 2 5 8 false 1, -- T_BFR-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 8 false 1, -- T_BHR-
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0080 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0080.txt"

/-- The manuscript's 306 terms at X0080 give the contradiction. -/
theorem X0080_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0080, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0080 termsX0080 (by decide +kernel) z hz h

def factorsX0081 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 2 3 8 true 3, -- C_BCR_1
  triangleFactor .mixed 4 5 6 true 3, -- C_EFP_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 1 9 11 false, -- DY_QR
  separationFactor .mixed 1 9 13 false, -- DY_QS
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
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 0 2 9 1 (24/5), -- Q_ABSH_1
  quadFactor .mixed 0 8 9 1 (24/5), -- Q_ARSH_1
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 2 3 8 1 (24/5), -- Q_BCRH_1
  quadFactor .mixed 2 3 8 6 (24/5), -- Q_BCRP_1
  quadFactor .mixed 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .mixed 4 5 1 7 (24/5), -- Q_EFHQ_1
  spreadFactor .mixed 3 4 9 6 7 8 false false, -- S_CESP_QR_0-
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 5 true 1, -- T_ABF+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 2 9 true 1, -- T_ABS+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 4 8 true 1, -- T_BER+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .mixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 * (coordinate .mixed 13 - coordinate .mixed 5) - k s, -- left_py_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0081 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0081.txt"

/-- The manuscript's 298 terms at X0081 give the contradiction. -/
theorem X0081_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0081, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0081 termsX0081 (by decide +kernel) z hz h

def factorsX0082 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 2 4 9 true (149/20), -- C_BES_2
  triangleFactor .mixed 4 5 7 true 3, -- C_EFQ_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 1 9 13 false, -- DY_QS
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
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 2 4 8 6 (24/5), -- Q_BERP_1
  quadFactor .mixed 3 4 5 9 (24/5), -- Q_CEFS_1
  quadFactor .mixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  spreadFactor .mixed 0 2 8 1 6 7 false true, -- S_ABRH_PQ_0+
  spreadFactor .mixed 0 2 8 9 6 7 true true, -- S_ABRS_PQ_1+
  spreadFactor .mixed 3 4 9 6 7 8 false true, -- S_CESP_QR_0+
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 4 true 1, -- T_ABE+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 4 8 true 1, -- T_AER+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 4 8 true 1, -- T_BER+
  triangleFactor .mixed 2 5 6 true 1, -- T_BFP+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 9 false 1, -- T_BHS-
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .mixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 7 true 1, -- T_EHQ+
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 7 true 1, -- T_FHQ+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .mixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0082 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0082.txt"

/-- The manuscript's 412 terms at X0082 give the contradiction. -/
theorem X0082_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0082, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0082 termsX0082 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
