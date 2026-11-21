module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0089 : List Expr := [
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 0 5 9 false 3, -- C_AFS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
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
  quadFactor .central 0 3 4 7 8, -- Q_ACEQ_2
  quadFactor .central 0 3 8 1 8, -- Q_ACRH_2
  quadFactor .central 0 6 4 7 (24/5), -- Q_APEQ_1
  quadFactor .central 4 9 5 6 (24/5), -- Q_ESFP_1
  quadFactor .central 4 9 7 6 (24/5), -- Q_ESQP_1
  squareFactor .central (2) [3, 2, 0, 0, 1, 1, -10, 5, -2, -9, 0, 0, 0, 8], -- SOS112
  squareFactor .central (1) [-3, 0, 0, 0, 0, 0, 9, -2, 0, 1, 10, -9, -4, -5], -- SOS119
  squareFactor .central (3) [6, 3, 1, 3, 1, 2, -10, 4, -3, -10, 3, 0, -1, 4], -- SOS124
  squareFactor .central (8) [-4, -8, 3, -1, -10, 0, 2, 3, -6, -4, 4, 2, -1, -9], -- SOS134
  squareFactor .central (4) [3, -3, 1, 3, -3, -2, -10, -1, 2, 0, 5, -2, -8, 4], -- SOS137
  squareFactor .central (4) [5, 1, 1, 2, 0, 2, -10, 4, -2, -8, 2, 0, 0, 2], -- SOS140
  squareFactor .central (2) [2, 3, -1, 4, 3, 1, -10, 2, -2, -2, 2, 2, 2, -2], -- SOS142
  squareFactor .central (0) [2, 1, 0, 8, 0, 1, -10, 1, -4, -2, 2, -5, 1, 1], -- SOS144
  squareFactor .central (3) [-5, -7, -3, 0, -4, -2, 2, -10, 6, 6, 8, 1, -5, -7], -- SOS146
  squareFactor .central (2) [1, 4, 2, -7, 3, 4, 5, 4, -5, 8, 2, 6, -6, -10], -- SOS147
  squareFactor .central (1) [-2, -2, -1, 4, -2, -2, -10, -4, 3, -7, -2, -2, 5, 7], -- SOS148
  squareFactor .central (4) [3, -1, 3, -3, -1, 0, -10, 0, -2, -5, 3, 1, 2, 1], -- SOS154
  squareFactor .central (6) [3, -1, 2, 0, -2, 2, -10, 4, -6, -6, -1, 5, 3, -3], -- SOS155
  squareFactor .central (1) [-1, -4, -1, -7, -2, 3, 10, 5, 4, 7, -9, 6, 4, -7], -- SOS157
  squareFactor .central (5) [3, 0, 2, -2, -1, 1, -10, 3, -1, -6, 4, 0, 0, 1], -- SOS165
  squareFactor .central (6) [2, -1, 2, -3, -2, 0, -10, 2, -2, -6, 2, 1, 2, 0], -- SOS166
  squareFactor .central (4) [2, 1, 2, -3, 1, -1, -10, 1, 0, -1, 7, -1, -1, 0], -- SOS167
  squareFactor .central (4) [-5, -7, 1, -4, -10, -1, 5, -3, 2, -6, -3, 2, 1, -1], -- SOS169
  squareFactor .central (2) [-3, -2, -4, -5, 1, -6, 4, -10, 4, 9, -7, 0, 1, -2], -- SOS171
  squareFactor .central (6) [-10, -2, 0, -2, -1, 1, 6, -5, 4, -7, 1, 1, -7, 0], -- SOS175
  squareFactor .central (2) [10, 4, 2, 6, -2, -8, -3, 9, 10, -5, -10, 3, 9, -9], -- SOS188
  squareFactor .central (7) [2, -3, 3, -6, -2, 0, -10, 2, -1, -4, 3, -3, 2, 1], -- SOS190
  squareFactor .central (3) [-2, -1, 4, 1, -3, 5, -4, 6, 0, -10, 8, -2, -1, 0], -- SOS192
  squareFactor .central (2) [1, 0, -1, -10, 1, -2, 5, -1, -1, 8, 2, -1, -1, -10], -- SOS193
  squareFactor .central (2) [4, -10, -4, 4, -8, -1, 6, -3, -1, -5, -1, 4, -1, -4], -- SOS196
  squareFactor .central (5) [-1, -3, 0, -2, -4, 0, -10, 3, -1, 3, 3, 5, -2, -1], -- SOS197
  squareFactor .central (10) [2, -5, 1, -7, -2, -3, 6, -3, -10, -2, -8, 9, -6, -2], -- SOS199
  squareFactor .central (4) [3, 2, 0, -10, 7, 2, 7, -4, 2, -5, 4, -3, 0, -8], -- SOS200
  squareFactor .central (4) [-5, -8, 0, -6, -8, 2, -1, -3, -2, -1, 10, 2, 1, -6], -- SOS201
  squareFactor .central (0) [2, -2, 0, -10, -2, 2, 6, 0, -2, -4, 6, 4, 6, -5], -- SOS206
  squareFactor .central (1) [-2, 5, 0, 3, 1, 2, -10, 2, 5, -1, -4, 2, 3, 1], -- SOS207
  squareFactor .central (2) [9, -7, 0, -9, -7, -9, -1, -2, 3, 10, 8, -5, -8, 6], -- SOS209
  squareFactor .central (5) [1, -2, 1, -4, -4, 4, -10, 5, 6, 4, -4, 4, 3, -3], -- SOS213
  squareFactor .central (1) [-3, -2, 0, -1, -6, 4, 1, -3, 8, -10, -3, 5, 10, -6], -- SOS218
  squareFactor .central (4) [-3, -2, 1, -10, -3, -2, 5, -4, 3, -5, 6, -3, 4, -4], -- SOS22
  squareFactor .central (4) [-2, -1, 0, -9, 0, -3, 7, -2, -7, 2, -5, 10, -4, 0], -- SOS221
  squareFactor .central (2) [5, 1, 0, -3, 1, -9, -3, 7, -9, 10, -3, 10, -8, 1], -- SOS222
  squareFactor .central (0) [3, 1, 0, 2, -7, -1, -10, 2, 7, 1, -4, 6, 4, 2], -- SOS223
  squareFactor .central (3) [8, 2, 0, -1, 1, -2, -6, 3, 4, -10, 0, 6, -1, 3], -- SOS227
  squareFactor .central (2) [8, -3, 0, 8, -3, 4, -9, -5, -4, -10, 6, 7, 0, -5], -- SOS229
  squareFactor .central (7) [2, 0, 1, -2, -1, 2, -10, 5, -1, -3, -1, 7, -3, 0], -- SOS230
  squareFactor .central (8) [5, -6, 1, -2, -10, -3, -3, 7, 0, 0, -3, 4, -2, -3], -- SOS232
  squareFactor .central (10) [9, 2, 1, -1, -2, 0, -10, 4, -4, -6, 1, 7, -6, -1], -- SOS233
  squareFactor .central (5) [1, -1, 1, -2, -1, 2, -10, 2, -6, 0, 7, 2, -6, 1], -- SOS234
  squareFactor .central (4) [1, -3, 0, -10, -6, -4, -4, -1, 2, 8, 4, 1, 7, -7], -- SOS235
  squareFactor .central (3) [10, 4, 0, -1, 4, -2, -4, 1, 6, -9, 2, 3, -6, 6], -- SOS236
  squareFactor .central (10) [0, -1, 1, 3, 8, 10, 4, 8, -7, -10, -3, 2, -6, -7], -- SOS245
  squareFactor .central (6) [6, -2, 1, -7, -2, -3, -10, 7, -9, 10, -8, 7, 6, -6], -- SOS247
  squareFactor .central (1) [-1, 8, 0, -8, 6, 0, 7, 0, 7, 6, 5, -3, 0, -10], -- SOS252
  squareFactor .central (1) [5, 5, 0, 3, 9, 2, -10, -1, 0, -9, -3, -2, 4, 4], -- SOS253
  squareFactor .central (2) [5, 1, 0, 3, 4, 4, -10, 4, 0, -4, -3, -3, 3, 2], -- SOS255
  squareFactor .central (7) [-6, -3, 1, -10, -5, 4, -2, -6, 5, -5, 4, 4, 4, -5], -- SOS256
  squareFactor .central (2) [0, 2, 0, -8, 1, -2, 0, -2, 3, -1, 8, -10, 8, -4], -- SOS257
  squareFactor .central (2) [10, 0, 0, 7, 2, 0, -9, 8, 1, -7, -6, 4, 4, -2], -- SOS260
  squareFactor .central (2) [8, -3, 0, -5, -3, -4, -3, -9, 3, 10, 8, 3, -9, 0], -- SOS261
  squareFactor .central (3) [3, 0, 0, -5, 1, -2, -1, 2, 1, 1, 0, 10, -5, -1], -- SOS264
  squareFactor .central (4) [9, 3, 0, 10, 2, 5, -9, 5, -5, -5, -4, -3, 2, -4], -- SOS265
  squareFactor .central (5) [-1, -1, 1, -3, -4, 1, -10, -2, 8, 10, -3, 9, -7, 0], -- SOS269
  squareFactor .central (5) [10, 2, 0, -7, 2, -3, -8, 8, -7, 0, -3, 9, 3, -2], -- SOS270
  squareFactor .central (1) [3, 0, 0, 8, 4, -3, -9, 5, -1, 0, -8, 10, -10, 7], -- SOS274
  squareFactor .central (2) [1, 2, 0, 2, 3, 9, -10, 9, -4, -5, 9, -5, 0, 1], -- SOS275
  squareFactor .central (3) [6, 4, 0, 3, 7, 2, -10, 3, -5, -5, -2, -3, 1, 3], -- SOS279
  squareFactor .central (1) [4, -2, 0, 2, -3, -1, -1, -1, -1, -3, -10, 4, 6, -2], -- SOS280
  squareFactor .central (1) [3, 7, 0, -4, 4, -4, 10, 0, -2, 2, 0, -6, 1, -6], -- SOS283
  squareFactor .central (0) [3, 2, 0, 2, 6, 3, -10, 0, -1, -2, -2, -5, 5, 4], -- SOS285
  squareFactor .central (1) [4, -2, 0, -2, -4, 2, -1, -3, 4, -9, 10, -10, 8, -5], -- SOS286
  squareFactor .central (0) [0, 0, 0, 1, 3, 5, -10, 4, 6, -3, -4, 1, 4, 4], -- SOS287
  squareFactor .central (7) [1, -4, 1, -6, -9, -1, -10, 2, -5, -4, -7, 2, 5, 2], -- SOS288
  squareFactor .central (1) [-3, 8, 1, 1, 10, 3, 5, -1, 6, -7, 1, 2, -9, 4], -- SOS29
  squareFactor .central (4) [-10, 2, 0, -1, 7, 3, 1, -5, -3, 0, -2, 7, -7, -1], -- SOS290
  squareFactor .central (4) [4, 2, 0, -3, 0, -4, -3, -3, -10, 5, 6, -4, -4, -1], -- SOS293
  squareFactor .central (5) [-6, -10, 0, -3, -7, 9, 2, -2, 9, -5, -7, 6, 4, -5], -- SOS295
  squareFactor .central (5) [-10, 9, 0, -5, 6, 2, 9, -4, -4, 1, -4, -4, -6, 4], -- SOS296
  squareFactor .central (9) [-1, 4, 0, -6, 3, 0, -7, -3, -2, -8, 4, 3, -10, 6], -- SOS31
  squareFactor .central (1) [0, 3, -1, 5, 3, 0, -5, -3, -1, -10, 8, -5, -6, 7], -- SOS32
  squareFactor .central (7) [-2, 1, -1, -2, 1, -1, -2, -4, -3, -7, 6, 0, -10, 4], -- SOS35
  squareFactor .central (0) [3, 0, 0, -1, 0, 0, -10, 3, -4, -6, 3, -2, 5, 4], -- SOS66
  squareFactor .central (1) [-3, -1, 1, -4, -1, -1, 10, -4, -1, 6, 1, 1, -7, -2], -- SOS67
  squareFactor .central (5) [-1, -6, 0, -7, -10, 1, -5, -1, 1, 3, 3, -4, 7, -5], -- SOS68
  squareFactor .central (0) [2, 1, 0, 2, 1, 0, -10, 2, -1, -5, -2, 1, 7, 2], -- SOS72
  squareFactor .central (2) [-4, -4, 0, -1, -5, 0, -3, 2, -6, -3, -3, 10, 2, -1], -- SOS74
  squareFactor .central (2) [-1, -1, 0, -8, -3, 0, -6, 1, -5, -1, -2, 6, 10, -3], -- SOS76
  squareFactor .central (2) [-2, -2, 1, -2, -3, -1, 10, -2, 2, 4, -1, 2, -6, -3], -- SOS77
  squareFactor .central (0) [2, 1, 0, 1, 0, 1, -10, 2, -1, -6, -1, 0, 8, 2], -- SOS78
  squareFactor .central (7) [-2, 0, 0, -4, -1, 0, 1, -1, -2, -10, -7, 10, 0, -1], -- SOS83
  squareFactor .central (1) [0, 7, -2, -4, 9, 4, 6, -5, 4, -9, 3, -10, 0, 2], -- SOS84
  squareFactor .central (2) [-7, -5, 0, -8, -8, -1, 3, 0, -10, -8, 4, 3, 5, 0], -- SOS89
  squareFactor .central (1) [-1, 0, 1, 0, 0, 0, 9, 0, 3, 6, -2, 3, -10, -2], -- SOS90
  squareFactor .central (4) [5, 7, 0, 1, 10, 0, -5, 0, -5, 2, -4, 2, -4, 0], -- SOS92
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 7 false 1, -- T_AFQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 8 false 1, -- T_CHR-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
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

private def termsX0089 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0089.txt"

/-- The 651 terms printed at X0089 give the contradiction. -/
theorem X0089_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0089, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0089 termsX0089 (by decide +kernel) z hz h

def factorsX0091 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 4 7 true 3, -- C_BEQ_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
  triangleFactor .central 5 6 9 true 3, -- C_FPS_1
  triangleFactor .central 6 7 9 false 3, -- C_PQS_1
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 6 9 7 (24/5), -- Q_APSQ_1
  quadFactor .central 2 6 9 7 (24/5), -- Q_BPSQ_1
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  quadFactor .central 4 9 7 6 (24/5), -- Q_ESQP_1
  1 - (coordinate .central 5 - coordinate .central 3) * (coordinate .central 2 - coordinate .central 4) - k ((24/5)*s), -- Qup
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 6 true 1, -- T_AEP+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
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

private def termsX0091 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0091.txt"

/-- The 354 terms printed at X0091 give the contradiction. -/
theorem X0091_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0091, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0091 termsX0091 (by decide +kernel) z hz h

def factorsX0093 : List Expr := [
  triangleFactor .central 0 2 4 true 3, -- C_ABE_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 4 5 true (149/20), -- C_BEF_2
  triangleFactor .central 2 4 9 true 3, -- C_BES_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
  triangleFactor .central 5 6 9 true 3, -- C_FPS_1
  triangleFactor .central 6 7 9 false 3, -- C_PQS_1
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
  quadFactor .central 0 2 4 8 (24/5), -- Q_ABER_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 3 9 7 8, -- Q_ACSQ_2
  quadFactor .central 0 4 9 5 (24/5), -- Q_AESF_1
  quadFactor .central 0 6 9 7 (24/5), -- Q_APSQ_1
  quadFactor .central 2 6 9 1 8, -- Q_BPSH_2
  quadFactor .central 2 6 9 7 (24/5), -- Q_BPSQ_1
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  quadFactor .central 4 9 5 6 (24/5), -- Q_ESFP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 true 1, -- T_HRS+
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0093 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0093.txt"

/-- The 360 terms printed at X0093 give the contradiction. -/
theorem X0093_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0093, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0093 termsX0093 (by decide +kernel) z hz h

def factorsX0097 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 4 1 7 true 3, -- C_EHQ_1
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
  quadFactor .central 2 3 4 8 (24/5), -- Q_BCER_1
  quadFactor .central 4 9 5 7 (24/5), -- Q_ESFQ_1
  spreadFactor .central 0 6 9 1 7 8 true true, -- S_APSH_QR_1+
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 8 9 true 1, -- T_ARS+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 1 8 true 1, -- T_EHR+
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0097 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0097.txt"

/-- The 359 terms printed at X0097 give the contradiction. -/
theorem X0097_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0097, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0097 termsX0097 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
