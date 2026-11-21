module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0073 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 4 9 true (149/20), -- C_AES_2
  triangleFactor .central 0 1 6 false 3, -- C_AHP_1
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 0 8 9 true 3, -- C_ARS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 4 9 true (149/20), -- C_BES_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .central 2 8 9 true 3, -- C_BRS_1
  triangleFactor .central 4 6 9 false 3, -- C_EPS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 6 10 false, -- DX_PR
  separationFactor .central 0 8 10 false, -- DX_QR
  separationFactor .central 0 8 12 false, -- DX_QS
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 13 false, -- DY_PS
  separationFactor .central 1 11 13 false, -- DY_RS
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
  quadFactor .central 0 2 8 7 (24/5), -- Q_ABRQ_1
  quadFactor .central 0 2 8 9 (24/5), -- Q_ABRS_1
  quadFactor .central 0 4 8 7 (24/5), -- Q_AERQ_1
  quadFactor .central 0 8 9 1 8, -- Q_ARSH_2
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 true 1, -- T_AEP+
  triangleFactor .central 0 4 8 true 1, -- T_AER+
  triangleFactor .central 0 6 8 false 1, -- T_APR-
  triangleFactor .central 2 4 8 true 1, -- T_BER+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 8 true 1, -- T_HPR+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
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

private def termsX0073 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0073.txt"

/-- The 250 terms printed at X0073 give the contradiction. -/
theorem X0073_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0073, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0073 termsX0073 (by decide +kernel) z hz h

def factorsX0074 : List Expr := [
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 2 7 9 false 3, -- C_BQS_1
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 4 9 (24/5), -- Q_ABES_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0074 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0074.txt"

/-- The 119 terms printed at X0074 give the contradiction. -/
theorem X0074_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0074, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0074 termsX0074 (by decide +kernel) z hz h

def factorsX0075 : List Expr := [
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 0 7 9 false 3, -- C_AQS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 6 12 false, -- DX_PS
  separationFactor .central 0 8 12 false, -- DX_QS
  separationFactor .central 1 7 9 false, -- DY_PQ
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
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
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 3 9 7 8, -- Q_ACSQ_2
  quadFactor .central 0 4 9 7 (24/5), -- Q_AESQ_1
  quadFactor .central 0 9 5 1 8, -- Q_ASFH_2
  quadFactor .central 3 4 9 6 (24/5), -- Q_CESP_1
  quadFactor .central 3 9 1 6 (24/5), -- Q_CSHP_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 5 - coordinate .central 0, -- ha
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0075 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0075.txt"

/-- The 93 terms printed at X0075 give the contradiction. -/
theorem X0075_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0075, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0075 termsX0075 (by decide +kernel) z hz h

def factorsX0088 : List Expr := [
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
  quadFactor .central 0 2 5 1 (24/5), -- Q_ABFH_1
  quadFactor .central 4 9 5 6 (24/5), -- Q_ESFP_1
  squareFactor .central (2) [0, 0, 0, -1, -4, 0, -10, 1, 1, 1, 5, -1, 0, 3], -- SOS101
  squareFactor .central (3) [-1, -3, 2, -10, -8, 0, 0, 0, -2, -6, 3, 8, -1, 5], -- SOS105
  squareFactor .central (1) [2, -1, 2, 0, 0, 0, 6, 3, -1, 7, -4, 3, -1, -10], -- SOS106
  squareFactor .central (3) [6, -5, -1, 3, -10, 0, -3, 4, -4, -3, 5, 1, -3, 2], -- SOS108
  squareFactor .central (2) [-2, 0, -1, -2, -10, 0, -3, 1, -1, 4, -3, 4, 3, -3], -- SOS111
  squareFactor .central (2) [1, -2, -5, 7, 9, 0, -1, 5, 0, -7, 0, -10, 0, 1], -- SOS112
  squareFactor .central (3) [0, 0, 1, -5, -3, 0, 1, 4, 0, 2, -8, 1, 10, -7], -- SOS118
  squareFactor .central (6) [3, 2, 3, -4, 4, 1, -10, 0, 2, -6, 2, -2, -4, 7], -- SOS121
  squareFactor .central (6) [3, 3, 2, -5, 5, 1, -10, -1, 2, -9, 5, 2, -6, 8], -- SOS130
  squareFactor .central (2) [0, 0, 3, -5, 9, 0, 0, -2, -3, -8, 10, 8, -7, -1], -- SOS131
  squareFactor .central (1) [-1, 2, -2, 5, -10, 0, 0, -5, 3, 1, 9, -7, 0, -4], -- SOS133
  squareFactor .central (1) [9, -1, -1, -1, 2, 0, -10, 5, 2, -10, 3, -4, 4, 9], -- SOS135
  squareFactor .central (3) [6, 2, 5, 2, -3, 0, 3, 4, 0, -10, 5, -7, 0, 0], -- SOS139
  squareFactor .central (5) [7, -4, -2, 3, -10, 1, -1, 3, -4, -1, 2, -1, -4, 0], -- SOS141
  squareFactor .central (1) [-6, 9, 2, -6, -6, 0, 1, -7, 3, -10, 9, 0, 2, 4], -- SOS144
  squareFactor .central (9) [-6, 0, -2, -10, -4, 1, -6, -3, 1, 1, 2, 3, -3, 0], -- SOS146
  squareFactor .central (0) [2, -1, 1, 0, -6, 0, 9, 2, -1, 5, -2, 2, 2, -10], -- SOS149
  squareFactor .central (1) [3, -1, -2, 10, -3, 2, -5, 4, -1, 3, -2, -7, 1, -2], -- SOS153
  squareFactor .central (5) [-2, 0, 1, -5, -1, -1, 7, -2, 1, -5, -2, 10, -3, -5], -- SOS154
  squareFactor .central (5) [-5, -2, 0, -2, -3, 0, 8, 3, 1, 0, -8, 10, -3, -5], -- SOS155
  squareFactor .central (6) [-5, -3, 0, -2, -2, 0, 10, 1, 1, -1, -8, 10, -4, -7], -- SOS157
  squareFactor .central (2) [-4, -3, 4, -6, -3, -2, 6, -1, -2, 3, 10, 0, -8, -2], -- SOS158
  squareFactor .central (2) [-3, 0, 0, 7, -10, 0, -6, 1, 1, 5, 0, 0, -10, 7], -- SOS160
  squareFactor .central (10) [5, -3, -3, -2, -7, 1, 1, 1, 0, -7, -1, 2, 2, -9], -- SOS163
  squareFactor .central (2) [2, -5, 5, -6, 10, 0, -6, 6, -8, 4, -5, 6, -6, 5], -- SOS165
  squareFactor .central (0) [2, 1, 2, 4, 7, 0, 0, -2, 0, -10, 3, -4, -3, 5], -- SOS170
  squareFactor .central (6) [-6, 3, 3, -1, -2, -1, 7, 0, 5, 7, -4, -7, -1, -10], -- SOS174
  squareFactor .central (1) [0, -1, 2, -1, 2, 0, -10, 0, -1, 1, -1, 1, 2, 3], -- SOS175
  squareFactor .central (4) [1, 0, 0, -9, -10, 0, 4, 0, 1, -1, 9, 0, 0, -8], -- SOS177
  squareFactor .central (10) [0, -1, 2, -4, -6, 1, -8, -1, 2, -7, 5, -1, 3, -4], -- SOS184
  squareFactor .central (8) [4, 3, 2, 8, 3, 5, -8, 6, 2, -10, -1, 0, -1, -5], -- SOS185
  squareFactor .central (2) [3, 3, 2, 3, -10, 0, -2, 1, -2, -2, -1, 2, 4, -2], -- SOS186
  squareFactor .central (3) [0, -2, -1, 7, 6, 0, -4, 1, -1, -5, -2, 10, -1, -8], -- SOS187
  squareFactor .central (3) [0, -1, 4, -10, -3, -3, 4, -4, -2, -2, 4, 7, -3, -2], -- SOS192
  squareFactor .central (5) [4, -1, 1, -1, -8, 0, -10, -5, -3, -5, 5, 3, 0, 5], -- SOS194
  squareFactor .central (1) [2, 0, -2, -4, 4, 1, -10, 0, 1, 1, -3, 1, 4, 4], -- SOS198
  squareFactor .central (0) [4, -1, -3, -5, 7, 0, 0, 2, 1, -8, 3, 1, -7, 10], -- SOS199
  squareFactor .central (1) [-2, 0, -1, -2, -5, 1, -1, 2, 0, -2, 10, -1, -2, -1], -- SOS203
  squareFactor .central (0) [1, 1, 1, 3, 5, 0, 0, -2, 0, 1, -10, 4, 0, 0], -- SOS204
  squareFactor .central (2) [-1, -1, 2, -4, -8, 2, 6, -2, -2, -5, 3, -4, 10, -7], -- SOS205
  squareFactor .central (1) [2, -1, 4, -4, -10, -1, -1, -2, 0, 0, 4, -3, 6, -2], -- SOS207
  squareFactor .central (2) [0, 2, 0, 0, 6, 0, 10, 2, 1, -3, -8, -1, -2, -2], -- SOS209
  squareFactor .central (3) [5, 2, -1, -1, 9, 2, -10, -5, 1, -3, -7, 7, -4, 7], -- SOS211
  squareFactor .central (2) [0, 2, 2, 0, 3, 0, 7, -1, 0, -2, -10, 4, 1, -3], -- SOS216
  squareFactor .central (3) [-8, -3, 3, -2, 9, 1, -3, -7, -4, 8, -10, 5, 0, -6], -- SOS218
  squareFactor .central (8) [-3, 1, -1, -8, -3, 0, -4, 3, -2, 1, -4, 10, -1, -4], -- SOS221
  squareFactor .central (3) [2, 2, 1, -1, 10, 1, 8, -3, 3, -2, -2, -4, -9, 1], -- SOS223
  squareFactor .central (6) [2, 2, 3, -10, 9, 0, -3, -1, 1, 4, 4, -5, -4, -6], -- SOS227
  squareFactor .central (1) [0, 0, 0, -5, 4, 0, 1, 0, 0, 5, -10, 5, 5, -3], -- SOS229
  squareFactor .central (5) [0, 1, -2, 4, 5, 0, -9, 7, -2, -3, -10, -7, 6, 2], -- SOS232
  squareFactor .central (9) [4, -4, 3, -8, -9, 0, 1, 2, -2, 10, -3, -10, -1, -3], -- SOS235
  squareFactor .central (0) [0, 3, 3, 10, -5, -1, -4, 3, -1, 1, 4, 0, -2, -4], -- SOS239
  squareFactor .central (5) [-4, -7, 2, -7, -9, 3, -4, 5, -4, 10, -2, 9, 0, -6], -- SOS240
  squareFactor .central (2) [6, 2, -2, -3, 7, -1, 10, 6, 2, 2, -5, -8, -5, 1], -- SOS243
  squareFactor .central (7) [3, 1, 5, -2, 5, -3, 10, -5, -2, 5, -1, -7, -6, -10], -- SOS247
  squareFactor .central (10) [6, -9, 6, -9, -5, 3, -5, 6, -4, 4, -2, 7, -2, -7], -- SOS248
  squareFactor .central (7) [0, -2, 2, -10, 9, 0, -3, -4, 3, -8, 5, 5, -1, -3], -- SOS249
  squareFactor .central (1) [-1, -2, -1, -2, -3, 2, 5, 1, 0, -8, -9, -6, 10, 2], -- SOS253
  squareFactor .central (0) [1, 0, 0, 2, -1, -2, 1, 1, 0, 10, -1, -4, -2, -4], -- SOS254
  squareFactor .central (5) [-3, -2, 1, 4, -10, -1, 5, 2, 0, -5, 3, -1, -5, -3], -- SOS256
  squareFactor .central (5) [-1, 0, -1, 3, -4, -1, 7, 3, -1, -4, -10, -6, 6, -5], -- SOS257
  squareFactor .central (6) [-8, -6, 1, -7, -10, 0, 2, -3, 3, 4, 0, -3, 4, -5], -- SOS259
  squareFactor .central (4) [3, -2, 8, 3, -10, 0, -6, 1, 0, -1, 1, -7, 2, 3], -- SOS261
  squareFactor .central (1) [-2, -8, 0, -5, -1, -4, 3, -4, 1, 10, -3, -1, 5, -7], -- SOS263
  squareFactor .central (5) [3, -7, 3, 6, -1, 2, -8, 4, -1, 6, -10, 5, 0, -4], -- SOS264
  squareFactor .central (6) [-2, 1, -1, 3, -5, -2, 9, 3, -1, -3, -10, -7, 6, -6], -- SOS265
  squareFactor .central (3) [-2, 1, 3, 5, 5, 5, -5, 5, 1, 0, -10, 8, 0, -4], -- SOS266
  squareFactor .central (8) [4, -9, 3, -4, -6, -8, 10, 0, -5, -8, -3, -5, -4, 4], -- SOS269
  squareFactor .central (1) [2, 3, -2, -6, 6, -2, -2, -2, 0, 10, -6, -1, 5, -5], -- SOS271
  squareFactor .central (2) [10, 0, 7, 2, -1, 6, -8, -5, 6, -9, -6, 3, 8, 1], -- SOS272
  squareFactor .central (9) [0, 2, 9, -2, 5, 10, -9, -2, 2, -10, -5, -2, -4, 9], -- SOS276
  squareFactor .central (1) [-2, 0, 2, 3, 0, 0, 3, 1, -1, 1, -7, -10, 7, -2], -- SOS278
  squareFactor .central (1) [-3, 0, -2, 0, -5, 1, 0, -1, 2, -1, -10, -1, 4, 4], -- SOS279
  squareFactor .central (7) [-3, -5, 4, 0, 0, 6, -10, 0, 0, -6, -4, 9, 1, -3], -- SOS281
  squareFactor .central (1) [0, 6, -5, 9, -4, 6, -2, 3, 7, -6, -6, 2, 10, -8], -- SOS283
  squareFactor .central (4) [-1, -7, 0, -4, -4, -7, 10, 2, -2, -4, -2, 0, -1, -2], -- SOS285
  squareFactor .central (2) [3, 3, 2, -10, -9, 1, -4, -2, -2, 4, 5, -2, 2, 1], -- SOS286
  squareFactor .central (2) [-2, 4, 5, 3, 2, 4, 0, -1, 5, -10, -3, 2, 1, 1], -- SOS288
  squareFactor .central (3) [-1, -1, 0, -10, -8, 0, 8, -1, -1, 8, 5, -1, 0, -8], -- SOS29
  squareFactor .central (5) [-10, 7, 0, 2, -5, 8, -6, 3, 10, -5, -4, 1, 4, -1], -- SOS291
  squareFactor .central (2) [4, -2, -1, -2, 3, 0, -1, 3, -1, -1, -10, -3, 7, 0], -- SOS295
  squareFactor .central (4) [3, 8, 6, 4, -3, 7, -7, -1, 10, -9, -8, -4, 8, 3], -- SOS296
  squareFactor .central (7) [4, 7, 8, -4, 3, 1, 7, -2, -9, -5, -4, 4, -10, 1], -- SOS297
  squareFactor .central (4) [3, 1, 0, -1, 4, 1, 4, 0, -2, -10, -2, 7, 0, -7], -- SOS299
  squareFactor .central (1) [1, 8, 10, -8, 5, -9, 7, 0, 4, 10, -6, 7, -3, -7], -- SOS300
  squareFactor .central (3) [1, 6, 0, -2, -1, 0, 1, 4, 4, -4, -7, 7, 10, -10], -- SOS302
  squareFactor .central (4) [1, 9, 2, -1, -3, 0, 3, 7, 5, -7, -2, 10, 3, -9], -- SOS305
  squareFactor .central (1) [-3, -1, -8, 4, -10, 5, -5, 2, -2, 10, 2, -6, 5, -6], -- SOS307
  squareFactor .central (7) [-4, 0, -3, -10, -5, 7, -3, -8, 5, 5, -4, -3, 7, -4], -- SOS308
  squareFactor .central (2) [3, 5, 0, -6, -10, -6, 7, 2, 1, -2, -1, -4, 3, 0], -- SOS309
  squareFactor .central (2) [-1, -2, 0, -10, -8, 0, 7, -1, 1, 7, 2, 1, 0, -7], -- SOS31
  squareFactor .central (7) [1, -1, -5, 4, -10, 4, -4, 5, 1, 3, -5, -6, 9, -10], -- SOS312
  squareFactor .central (9) [1, 0, -5, 4, -10, 2, 0, 5, 0, -1, -7, -3, 8, -10], -- SOS313
  squareFactor .central (5) [1, 2, 0, 0, -10, -3, 2, 3, 1, -3, -3, -6, 5, 0], -- SOS317
  squareFactor .central (1) [0, 3, -6, 1, -10, 3, 0, 2, -3, 7, 2, -2, 3, -6], -- SOS318
  squareFactor .central (7) [-4, 3, -10, 5, -9, 3, -3, 0, -1, 2, -6, 1, 7, -10], -- SOS319
  squareFactor .central (3) [-3, -3, -4, 4, 7, 2, 1, 0, -2, -6, -4, -6, 9, -10], -- SOS320
  squareFactor .central (2) [0, 3, 4, -1, 0, -7, 10, -3, 0, 5, -7, -5, -4, -1], -- SOS324
  squareFactor .central (9) [-7, 3, -5, -1, -4, -10, 9, -7, -4, 1, -3, 7, -8, -8], -- SOS326
  squareFactor .central (2) [-3, -4, -8, 3, -10, 7, -3, 4, 1, 4, 3, -3, 6, -7], -- SOS327
  squareFactor .central (4) [-6, -2, -6, 2, -10, 7, -3, -6, -2, -2, -10, 7, 7, -3], -- SOS328
  squareFactor .central (8) [-7, -3, -2, 2, -10, 3, -3, -2, 0, 2, -7, -4, 8, -8], -- SOS331
  squareFactor .central (2) [3, 1, 0, -2, 2, 0, 6, 1, 0, 0, 6, -1, -10, 0], -- SOS332
  squareFactor .central (0) [1, -1, 0, -1, -2, 0, -4, -1, 0, -5, 10, -5, 2, 0], -- SOS336
  squareFactor .central (1) [0, -1, 0, -5, -7, -1, -7, -1, 2, 7, 6, -8, 10, -4], -- SOS337
  squareFactor .central (2) [-1, -2, -2, 2, -10, 1, 1, 2, -2, -3, 5, 3, 1, -5], -- SOS338
  squareFactor .central (6) [-2, -5, -5, -1, -10, 9, 3, -2, 4, 0, -7, -4, 4, -3], -- SOS339
  squareFactor .central (0) [6, -4, 6, -6, -2, 2, 0, 0, -5, -6, 7, 1, -7, 10], -- SOS342
  squareFactor .central (3) [-5, -3, 0, 2, -3, -3, 5, 1, -6, -1, 3, -7, 4, -10], -- SOS343
  squareFactor .central (2) [-1, -1, 1, -4, -10, 0, 5, -1, 2, -6, 8, -8, -1, 4], -- SOS345
  squareFactor .central (2) [-10, -3, -3, -1, 7, 10, 7, -4, -3, -3, -4, 5, -10, 3], -- SOS348
  squareFactor .central (3) [1, -2, -2, 5, -6, 0, -10, 1, -1, 0, -1, 2, 1, 3], -- SOS40
  squareFactor .central (4) [-1, 1, 2, -10, -7, 0, 7, 2, 2, 9, -1, 5, 0, -8], -- SOS43
  squareFactor .central (2) [0, 0, 1, -4, -6, 0, 8, -4, 0, 3, 9, -10, 0, -5], -- SOS61
  squareFactor .central (1) [3, 2, 0, 4, 5, 1, -10, 1, 2, -9, -1, 1, 6, 2], -- SOS64
  squareFactor .central (2) [1, 0, -3, 3, -2, 0, -10, 1, 1, -5, -3, 1, 5, 3], -- SOS66
  squareFactor .central (1) [-1, 0, 0, 1, 9, 0, -10, 1, 0, -3, -4, 6, 0, 3], -- SOS67
  squareFactor .central (0) [3, 2, -1, 4, 4, 0, -10, 2, 2, -7, 0, -1, 5, 3], -- SOS70
  squareFactor .central (1) [-1, -2, 1, -4, -4, -1, 5, 2, -3, 10, -1, 4, -3, -6], -- SOS75
  squareFactor .central (0) [2, 3, -1, 5, 3, 0, -10, -1, 2, -9, 2, -5, 5, 5], -- SOS76
  squareFactor .central (1) [2, 0, -3, 5, -4, 0, -10, 3, 1, -6, -4, 0, 9, 4], -- SOS83
  squareFactor .central (9) [-1, 0, 0, -8, 2, 1, -2, -9, 0, -7, 0, 3, -10, 8], -- SOS87
  squareFactor .central (3) [-2, 1, -1, -3, -2, 0, -7, 4, 1, -4, -7, 10, 8, -2], -- SOS88
  squareFactor .central (1) [-2, 0, -2, 1, 2, 0, 3, 1, 1, -10, -4, 1, 5, -1], -- SOS89
  squareFactor .central (1) [0, -1, 2, -5, -3, 0, 2, 2, -2, 10, -2, 5, 0, -7], -- SOS91
  squareFactor .central (0) [2, 1, -1, 1, -7, 0, -4, 3, 1, -10, 5, 2, 10, -2], -- SOS94
  squareFactor .central (9) [3, 2, 1, -6, -2, 1, -10, -6, -1, -7, 1, 6, -5, 4], -- SOS97
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 1 8 true 1, -- T_EHR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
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

private def termsX0088 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0088.txt"

/-- The 644 terms printed at X0088 give the contradiction. -/
theorem X0088_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0088, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0088 termsX0088 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
