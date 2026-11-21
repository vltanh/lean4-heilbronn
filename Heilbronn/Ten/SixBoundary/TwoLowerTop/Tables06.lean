module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0098 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 0 7 9 false 3, -- C_AQS_1
  triangleFactor .central 2 5 1 true 3, -- C_BFH_1
  triangleFactor .central 4 5 7 true 3, -- C_EFQ_1
  triangleFactor .central 4 1 7 true 3, -- C_EHQ_1
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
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
  quadFactor .central 0 2 3 4 (24/5), -- Q_ABCE_1
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 5 1 (24/5), -- Q_ABFH_1
  quadFactor .central 0 9 5 1 8, -- Q_ASFH_2
  quadFactor .central 0 9 5 7 (24/5), -- Q_ASFQ_1
  spreadFactor .central 0 3 9 7 6 8 false false, -- S_ACSQ_PR_0-
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 4 8 true 1, -- T_BER+
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 1 8 true 1, -- T_EHR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 8 true 1, -- T_HPR+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0098 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0098.txt"

/-- The 336 terms printed at X0098 give the contradiction. -/
theorem X0098_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0098, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0098 termsX0098 (by decide +kernel) z hz h

def factorsX0100 : List Expr := [
  triangleFactor .central 2 3 4 true 3, -- C_BCE_1
  triangleFactor .central 4 5 1 true 3, -- C_EFH_1
  triangleFactor .central 5 6 9 true 3, -- C_FPS_1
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
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 4 9 5 1 (24/5), -- Q_ESFH_1
  quadFactor .central 4 9 5 6 (24/5), -- Q_ESFP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 8 9 true 1, -- T_ARS+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 1 8 false 1, -- T_EHR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0100 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0100.txt"

/-- The 379 terms printed at X0100 give the contradiction. -/
theorem X0100_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0100, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0100 termsX0100 (by decide +kernel) z hz h

def factorsX0101 : List Expr := [
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 2 3 4 true 3, -- C_BCE_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 4 5 1 true 3, -- C_EFH_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 4 1 9 false 3, -- C_EHS_1
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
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
  quadFactor .central 0 2 3 4 (24/5), -- Q_ABCE_1
  quadFactor .central 0 9 5 7 (24/5), -- Q_ASFQ_1
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  quadFactor .central 4 9 5 1 (24/5), -- Q_ESFH_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 1 7 true 1, -- T_EHQ+
  triangleFactor .central 4 1 8 false 1, -- T_EHR-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0101 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0101.txt"

/-- The 257 terms printed at X0101 give the contradiction. -/
theorem X0101_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0101, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0101 termsX0101 (by decide +kernel) z hz h

def factorsX0102 : List Expr := [
  triangleFactor .central 0 4 5 true (149/20), -- C_AEF_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
  triangleFactor .central 5 6 9 true 3, -- C_FPS_1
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
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 4 5 7 6 (24/5), -- Q_EFQP_1
  squareFactor .central (3) [1, 0, 0, 0, -1, 0, -10, 1, -1, -2, -5, 4, 3, 2], -- SOS107
  squareFactor .central (2) [1, 2, 0, -3, 4, -1, 5, 1, -1, 8, 3, -3, -3, -10], -- SOS108
  squareFactor .central (2) [2, 0, 0, -1, -1, 1, -10, 2, -2, -3, -6, 5, 8, 0], -- SOS109
  squareFactor .central (4) [-2, -1, 0, -4, -2, 2, 6, -2, -1, 3, 5, -10, -3, -1], -- SOS110
  squareFactor .central (1) [1, 1, 0, 1, 2, 1, -9, 1, 2, -5, -1, 10, 3, -2], -- SOS115
  squareFactor .central (3) [-2, -1, 0, 4, 0, 0, 6, -1, 1, 9, 3, -10, -8, -3], -- SOS116
  squareFactor .central (3) [3, -1, 0, 4, -3, 2, -10, 0, -6, 1, -5, -5, 7, 1], -- SOS121
  squareFactor .central (2) [1, 2, 0, 6, 6, 0, -10, 2, -3, -3, -3, 3, 2, 0], -- SOS123
  squareFactor .central (7) [0, -5, 1, -3, -7, 2, 0, 1, -7, 5, -4, 3, -10, 3], -- SOS125
  squareFactor .central (2) [3, 0, 0, 2, 0, 1, -10, 3, -1, -5, -2, 4, 6, -1], -- SOS127
  squareFactor .central (1) [-2, 0, 0, -10, 10, 1, 3, -2, 5, -5, -1, -1, 9, -10], -- SOS129
  squareFactor .central (1) [0, -4, 0, 5, -3, 2, 10, -2, -1, 7, -5, -9, -2, -3], -- SOS133
  squareFactor .central (5) [1, 4, 1, -6, 0, 4, -7, -1, -9, -10, 6, 2, 8, -4], -- SOS134
  squareFactor .central (5) [1, 1, 1, -7, 2, -1, -2, 0, 1, 0, 8, -1, -10, 2], -- SOS136
  squareFactor .central (10) [-1, -3, 1, 0, -3, 0, -6, -2, 3, -1, 10, -5, -9, -4], -- SOS137
  squareFactor .central (1) [3, -1, 0, 2, 0, 1, -10, 3, -1, -5, -3, 4, 7, -1], -- SOS140
  squareFactor .central (0) [4, 0, 0, -1, 0, -2, -1, 2, 1, -10, -1, -6, 5, 6], -- SOS143
  squareFactor .central (4) [0, -2, 0, -10, -2, 0, 3, 0, 1, -1, -6, 2, -2, 4], -- SOS149
  squareFactor .central (1) [2, 0, 0, 10, 0, 1, -3, 0, 1, -1, 9, -10, 1, -4], -- SOS153
  squareFactor .central (10) [2, 3, 1, -10, -2, -1, -10, 2, -10, 4, -9, 6, -6, 5], -- SOS154
  squareFactor .central (3) [0, -3, 0, -10, -3, 1, 4, -2, 0, -1, -3, 8, -4, 0], -- SOS156
  squareFactor .central (1) [-2, 3, 0, -6, 2, -3, 8, -1, 4, 3, -10, -8, 0, 6], -- SOS159
  squareFactor .central (0) [3, 2, 0, -1, -1, -3, -2, 0, -6, 10, -4, 5, 2, -6], -- SOS161
  squareFactor .central (1) [0, -3, 0, 3, -4, -1, 1, 1, 1, 3, 2, 2, -10, 0], -- SOS164
  squareFactor .central (8) [3, -1, 1, -3, -2, 1, -3, -1, -4, 3, 0, -10, -5, 3], -- SOS165
  squareFactor .central (10) [3, -4, 1, -10, -5, -3, 4, 2, -2, -1, -3, -3, -7, 1], -- SOS168
  squareFactor .central (4) [2, -9, 0, -4, -8, 1, 3, -2, 3, 10, 8, -6, -8, -2], -- SOS169
  squareFactor .central (4) [3, -7, 0, 2, -9, -3, 9, 5, 0, -5, -2, -1, -10, 1], -- SOS171
  squareFactor .central (6) [1, -3, 1, -10, 0, -8, 3, 3, 1, 8, -6, -1, -10, 6], -- SOS173
  squareFactor .central (2) [-3, -3, 0, -10, -4, 1, 2, -3, 4, 1, 3, -2, -1, 2], -- SOS174
  squareFactor .central (1) [2, -2, 0, 5, 0, 1, 2, 1, -6, 10, -5, 3, 1, -7], -- SOS176
  squareFactor .central (4) [3, -6, 0, 2, -7, -3, 10, 6, 1, -7, -3, 1, -9, 1], -- SOS177
  squareFactor .central (2) [-2, -1, 0, -8, -1, 0, 10, -2, 1, 6, -2, 3, -6, -3], -- SOS18
  squareFactor .central (2) [2, 3, 0, 4, 3, 0, -10, 6, -6, -6, -6, 0, 6, 2], -- SOS180
  squareFactor .central (4) [4, -9, 0, 7, -10, 1, -10, 1, -3, 1, 9, 0, -4, -4], -- SOS186
  squareFactor .central (0) [3, 0, 0, 4, 0, 1, 2, 0, -5, 10, -3, 3, 1, -8], -- SOS187
  squareFactor .central (7) [6, -2, 1, 2, -4, 2, -10, 4, -4, -2, 2, -1, 1, -4], -- SOS188
  squareFactor .central (7) [2, 0, 1, 0, -3, -1, -10, 2, 0, 2, -5, -4, 0, 4], -- SOS189
  squareFactor .central (1) [0, 1, 0, -7, 1, -2, 10, 1, 2, -1, -6, 5, -2, -2], -- SOS192
  squareFactor .central (2) [1, 2, 0, -6, 3, -2, 0, 2, -4, 8, -10, 9, -8, 5], -- SOS193
  squareFactor .central (10) [1, -3, 1, -9, -7, -1, -2, 2, -2, 2, -1, -2, -7, 1], -- SOS198
  squareFactor .central (4) [1, -1, 0, -8, -1, -1, 3, 0, 1, 4, 6, -5, -10, 4], -- SOS43
  squareFactor .central (1) [1, 3, 0, 3, 3, 0, -10, 1, -2, -2, 2, 0, 5, -2], -- SOS52
  squareFactor .central (4) [4, 5, 0, 4, 7, 0, -10, 2, -2, -1, 3, -7, -9, 9], -- SOS53
  squareFactor .central (2) [4, 5, 0, 4, 7, 0, -10, 1, -1, 1, 5, -7, -10, 9], -- SOS57
  squareFactor .central (1) [0, 1, 0, -10, 2, 0, 4, 0, 1, 1, 3, -5, -8, 6], -- SOS68
  squareFactor .central (4) [3, 4, 0, 2, 2, 0, -10, 2, -1, -7, 1, -1, 0, 3], -- SOS70
  squareFactor .central (4) [2, 3, 0, 2, 2, 0, -10, 3, -1, -6, 1, -1, 0, 3], -- SOS81
  squareFactor .central (1) [-3, -5, 0, -3, -7, 1, 3, -2, -4, 4, -1, 9, 3, -10], -- SOS86
  squareFactor .central (3) [0, 0, 0, -10, 0, -1, 8, -2, 4, -4, 8, -4, -2, -7], -- SOS97
  squareFactor .central (10) [1, -5, 1, -3, -6, 1, -6, 1, -5, 4, -1, -5, 0, -5], -- SOS98
  squareFactor .central (2) [-3, 2, 0, 2, 3, -1, 8, -1, 4, -4, 8, -9, -10, 2], -- SOS99
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0102 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0102.txt"

/-- The 651 terms printed at X0102 give the contradiction. -/
theorem X0102_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0102, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0102 termsX0102 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
