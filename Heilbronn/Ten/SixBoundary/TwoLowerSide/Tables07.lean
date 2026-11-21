module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0070 : List Expr := [
  triangleFactor .mixed 2 3 4 true (149/20)] -- C_BCE_2

private def termsX0070 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0070.txt"

/-- The manuscript's 1 terms at X0070 give the contradiction. -/
theorem X0070_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0070, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0070 termsX0070 (by decide +kernel) z hz h

def factorsX0071 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 2 9 true 3, -- C_ABS_1
  triangleFactor .mixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .mixed 4 5 7 true 3, -- C_EFQ_1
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
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 5 7 false 1, -- T_BFQ-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 1 8 false 1, -- T_CHR-
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .mixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .mixed 1 6 8 true 1, -- T_HPR+
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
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
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s)] -- up_R

private def termsX0071 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0071.txt"

/-- The manuscript's 222 terms at X0071 give the contradiction. -/
theorem X0071_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0071, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0071 termsX0071 (by decide +kernel) z hz h

def factorsX0072 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 2 3 8 true 3, -- C_BCR_1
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
  quadFactor .mixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .mixed 4 5 7 true 1, -- T_EFQ+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .mixed 4 1 9 false 1, -- T_EHS-
  triangleFactor .mixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .mixed 6 8 9 true 1, -- T_PRS+
  triangleFactor .mixed 7 8 9 true 1, -- T_QRS+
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

private def termsX0072 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0072.txt"

/-- The manuscript's 279 terms at X0072 give the contradiction. -/
theorem X0072_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0072, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0072 termsX0072 (by decide +kernel) z hz h

def factorsX0073 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  triangleFactor .mixed 3 4 7 true 3, -- C_CEQ_1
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
  quadFactor .mixed 0 2 8 6 (24/5), -- Q_ABRP_1
  quadFactor .mixed 2 3 8 6 (24/5), -- Q_BCRP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 8 true 1, -- T_ACR+
  triangleFactor .mixed 0 4 7 false 1, -- T_AEQ-
  triangleFactor .mixed 0 4 8 false 1, -- T_AER-
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .mixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .mixed 4 7 8 true 1, -- T_EQR+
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

private def termsX0073 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0073.txt"

/-- The manuscript's 352 terms at X0073 give the contradiction. -/
theorem X0073_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0073, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0073 termsX0073 (by decide +kernel) z hz h

def factorsX0074 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 2 4 6 true (149/20), -- C_BEP_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .mixed 4 5 7 true 3, -- C_EFQ_1
  triangleFactor .mixed 4 6 7 true 3, -- C_EPQ_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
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
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 4 7 true 1, -- T_BEQ+
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9] -- low_Q

private def termsX0074 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0074.txt"

/-- The manuscript's 84 terms at X0074 give the contradiction. -/
theorem X0074_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0074, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0074 termsX0074 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
