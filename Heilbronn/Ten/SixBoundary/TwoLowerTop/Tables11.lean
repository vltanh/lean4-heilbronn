module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0148 : List Expr := [
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 4 9 5 7 (24/5), -- Q_ESFQ_1
  quadFactor .central 4 9 1 7 (24/5), -- Q_ESHQ_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  squareFactor .central (4) [-1, -1, 0, -6, -10, 0, 9, -1, -1, 10, -6, 3, 0, -10], -- SOS0
  squareFactor .central (1) [-2, 1, 3, -10, 8, 0, 4, -2, 2, -5, 6, 4, -8, 1], -- SOS43
  squareFactor .central (2) [2, -1, -2, 10, -8, 0, -6, 2, 0, 3, -3, -5, 9, -4], -- SOS47
  squareFactor .central (3) [1, 0, -1, -3, -10, 0, 2, 0, 0, 8, -4, 0, 1, -5], -- SOS48
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 8 false 1, -- T_CHR-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 true 1, -- T_HRS+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0148 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0148.txt"

/-- The 505 terms printed at X0148 give the contradiction. -/
theorem X0148_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0148, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0148 termsX0148 (by decide +kernel) z hz h

def factorsX0150 : List Expr := [
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 5 1 7 true 3, -- C_FHQ_1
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
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 8 1 (24/5), -- Q_ABRH_1
  quadFactor .central 0 6 8 1 (24/5), -- Q_APRH_1
  quadFactor .central 4 9 1 7 (24/5), -- Q_ESHQ_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 8 false 1, -- T_CHR-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 true 1, -- T_HRS+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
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

private def termsX0150 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0150.txt"

/-- The 269 terms printed at X0150 give the contradiction. -/
theorem X0150_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0150, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0150 termsX0150 (by decide +kernel) z hz h

def factorsX0151 : List Expr := [
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 9 false (4427/500), -- C_BHS_3
  triangleFactor .central 3 1 9 false 3, -- C_CHS_1
  triangleFactor .central 1 7 9 true 3, -- C_HQS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 1 7 9 false, -- DY_PQ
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 9 1 (1000/91), -- Q_ABSH_3
  quadFactor .central 0 6 9 1 8, -- Q_APSH_2
  quadFactor .central 2 3 9 7 (24/5), -- Q_BCSQ_1
  quadFactor .central 2 9 5 1 (1000/91), -- Q_BSFH_3
  quadFactor .central 1 7 6 9 (24/5), -- Q_HQPS_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0151 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0151.txt"

/-- The 125 terms printed at X0151 give the contradiction. -/
theorem X0151_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0151, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0151 termsX0151 (by decide +kernel) z hz h

def factorsX0152 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 1 9 false (4427/500), -- C_AHS_3
  triangleFactor .central 0 7 9 false 3, -- C_AQS_1
  triangleFactor .central 1 7 9 true 3, -- C_HQS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 6 12 false, -- DX_PS
  separationFactor .central 0 8 12 false, -- DX_QS
  separationFactor .central 1 7 9 false, -- DY_PQ
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 9 5 1 (1000/91), -- Q_ASFH_3
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 4 - coordinate .central 1, -- fb
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0152 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0152.txt"

/-- The 62 terms printed at X0152 give the contradiction. -/
theorem X0152_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0152, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0152 termsX0152 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
