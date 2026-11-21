module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0158 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 4 1 7 true 3, -- C_EHQ_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 6 12 false, -- DX_PS
  separationFactor .central 0 8 12 false, -- DX_QS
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
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 5 1 7 9 (24/5), -- Q_FHQS_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 5 6 true 1, -- T_AFP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 9 false 1, -- T_CFS-
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 6 7 true 1, -- T_FPQ+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 6 7 9 true 1, -- T_PQS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0158 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0158.txt"

/-- The 92 terms printed at X0158 give the contradiction. -/
theorem X0158_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0158, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0158 termsX0158 (by decide +kernel) z hz h

def factorsX0159 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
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
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 4 9 1 6 (24/5), -- Q_ESHP_1
  triangleFactor .mixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 5 7 true 1, -- T_AFQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 3 5 9 false 1, -- T_CFS-
  triangleFactor .mixed 3 1 6 true 1, -- T_CHP+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 9 false 1, -- T_CPS-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 1 6 true 1, -- T_EHP+
  triangleFactor .mixed 5 6 7 false 1, -- T_FPQ-
  triangleFactor .mixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .mixed 6 7 9 false 1, -- T_PQS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0159 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0159.txt"

/-- The 88 terms printed at X0159 give the contradiction. -/
theorem X0159_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0159, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0159 termsX0159 (by decide +kernel) z hz h

def factorsX0160 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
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
  squareFactor .mixed (6) [-2, -3, 0, -1, -3, 1, 0, -1, 8, -7, 0, 4, -10, -1], -- SOS105
  squareFactor .mixed (2) [3, -5, -3, 3, -6, 0, 0, 1, 10, -9, -4, 5, -1, -3], -- SOS124
  squareFactor .mixed (7) [1, -4, 0, 1, -4, 1, 0, -9, 0, 10, -3, -3, -3, -5], -- SOS125
  squareFactor .mixed (6) [2, -9, 0, 5, -8, 1, 0, -10, 4, -6, -3, -2, 8, -7], -- SOS154
  squareFactor .mixed (4) [-1, -4, 4, -1, -4, 1, 0, 10, -1, 1, -1, 2, -6, -4], -- SOS170
  squareFactor .mixed (3) [-1, -9, 4, -1, -10, 0, 0, 3, -1, 0, 1, -1, 5, -8], -- SOS190
  squareFactor .mixed (2) [-4, -6, 7, -5, -10, 0, 0, 7, -5, 8, -1, 2, 4, -10], -- SOS203
  squareFactor .mixed (1) [1, -2, 2, 2, -3, 0, 0, -2, 0, 10, -3, -4, 1, -2], -- SOS217
  squareFactor .mixed (0) [0, 1, 2, 1, 1, 0, 0, -10, 4, -8, 4, -6, 4, 6], -- SOS220
  squareFactor .mixed (2) [0, -1, 6, -1, -2, 0, 0, 10, -4, 1, 0, 3, -4, -5], -- SOS224
  squareFactor .mixed (3) [3, 2, 2, 2, 0, 0, -1, -8, -9, 10, 6, 1, -2, -5], -- SOS228
  squareFactor .mixed (1) [-1, 3, 0, -2, 3, 0, 0, 8, 3, -10, -2, -1, -1, 1], -- SOS266
  squareFactor .mixed (1) [-1, -1, -2, -1, -1, 0, 0, 10, -3, -4, -2, -1, 2, -2], -- SOS271
  squareFactor .mixed (2) [2, -6, -10, 3, -4, 0, 0, -6, -1, -10, 3, 2, 3, 0], -- SOS290
  squareFactor .mixed (4) [0, 2, 6, 0, 3, 1, 0, 10, 2, 9, -9, -1, -6, -5], -- SOS294
  squareFactor .mixed (3) [4, -6, 6, 5, -9, 0, 0, -4, 10, 8, -1, 1, -5, -7], -- SOS303
  squareFactor .mixed (4) [5, 1, -1, 6, -2, 1, 0, -10, -1, -2, -6, -7, 8, 1], -- SOS304
  squareFactor .mixed (3) [1, 0, 3, 2, -3, 0, 0, 6, -10, 6, -1, 2, 3, -10], -- SOS314
  squareFactor .mixed (3) [2, -2, 4, 2, -1, 0, 0, 0, 0, -10, 1, 1, 3, -4], -- SOS318
  squareFactor .mixed (1) [3, 1, -10, 6, -7, 0, 0, -5, 9, -4, -3, 0, 9, -5], -- SOS325
  squareFactor .mixed (1) [1, -2, -1, 1, -2, 0, 0, -8, -3, 10, -6, 5, -6, 3], -- SOS330
  squareFactor .mixed (0) [0, 1, 10, -1, 8, 0, 1, -9, 5, -10, -4, 0, 2, 3], -- SOS334
  squareFactor .mixed (5) [-2, -2, -10, -2, -2, 1, -1, -10, -2, -3, -2, -1, -4, 5], -- SOS340
  squareFactor .mixed (1) [0, 3, -1, 1, 3, 0, 0, -10, 1, -3, 5, -9, 1, 7], -- SOS341
  squareFactor .mixed (5) [-4, 1, 5, -5, 1, 1, 0, 10, 1, -7, 2, -7, -5, 0], -- SOS344
  squareFactor .mixed (3) [8, 1, -10, 8, 4, 1, 0, -6, 6, -4, -4, 4, 2, -6], -- SOS356
  squareFactor .mixed (10) [0, -8, 2, 2, -5, 1, 0, -1, 7, -4, -2, -2, -6, -8], -- SOS361
  squareFactor .mixed (0) [0, 3, -2, 0, 3, 0, 0, -2, 7, -10, -1, -2, 2, 3], -- SOS363
  squareFactor .mixed (1) [0, 0, 0, -1, -1, 0, 0, 10, 7, -9, 7, -5, -1, -6], -- SOS368
  squareFactor .mixed (5) [-5, 6, 0, -1, 5, 1, 0, -3, -3, -4, 4, 7, -2, -10], -- SOS369
  squareFactor .mixed (1) [-1, 1, 0, -1, 1, 0, 0, 0, 0, -1, 4, -8, -8, 10], -- SOS370
  squareFactor .mixed (0) [4, 4, 3, 5, 4, 0, 0, -10, 8, -3, 1, -4, 2, 0], -- SOS380
  squareFactor .mixed (2) [-2, -8, -1, -5, -10, 0, 0, 7, 0, 0, -6, -7, 4, 2], -- SOS381
  squareFactor .mixed (10) [6, -1, 5, 6, -3, 2, 1, -5, 2, -2, -5, -2, -5, -8], -- SOS386
  squareFactor .mixed (7) [4, 0, 10, 3, -2, 1, 0, -3, -1, -3, 4, -1, -9, -4], -- SOS388
  squareFactor .mixed (2) [3, 2, -3, 5, 2, 0, -1, 6, -10, 6, -1, -2, -3, 0], -- SOS389
  squareFactor .mixed (1) [-4, -6, 3, -2, -6, 0, 0, -10, -6, -5, 2, 2, 1, 5], -- SOS390
  squareFactor .mixed (1) [-1, 3, 0, -2, 4, 0, 0, 0, 1, -4, 2, -9, -6, 10], -- SOS391
  squareFactor .mixed (3) [3, 3, 4, 4, 0, 0, 1, 4, 4, -3, 7, 9, -9, -10], -- SOS398
  squareFactor .mixed (1) [-1, -4, -2, -2, -2, 0, 0, -2, 10, -2, 0, 0, -2, 0], -- SOS407
  squareFactor .mixed (9) [5, -2, -10, 5, -4, 1, 0, -8, -6, 1, 1, 1, -2, -7], -- SOS412
  squareFactor .mixed (2) [-5, -10, 3, -5, -8, 0, 0, -5, 3, 3, 1, 0, -4, 1], -- SOS413
  squareFactor .mixed (2) [-2, -6, 2, -2, -2, 0, 0, -5, 10, -4, 2, 2, -4, -1], -- SOS414
  squareFactor .mixed (10) [2, 10, -10, 2, 8, 1, -1, 0, -5, 0, 4, -2, -9, -10], -- SOS427
  squareFactor .mixed (3) [-3, -6, 4, 0, -6, 0, 0, 0, -3, 7, -6, 0, -10, 7], -- SOS429
  squareFactor .mixed (6) [3, -4, 2, 3, -4, 1, 0, -8, -3, -10, -10, -2, 8, 1], -- SOS432
  squareFactor .mixed (4) [-7, -6, -3, -6, -10, 1, 0, -1, -10, -5, 0, 0, 6, -2], -- SOS439
  squareFactor .mixed (0) [4, 5, 1, 4, 1, 0, -1, 4, 6, -10, -2, -3, 2, 1], -- SOS443
  squareFactor .mixed (2) [2, 3, 2, 6, -2, 0, 0, 2, 3, -10, -1, -4, 4, -1], -- SOS455
  squareFactor .mixed (3) [0, -7, -1, 3, -5, 0, 0, 1, 10, 3, -4, -1, -1, -5], -- SOS457
  squareFactor .mixed (7) [-3, -10, 5, 3, -6, 1, 0, 2, -8, -6, 2, 5, -2, -7], -- SOS459
  squareFactor .mixed (4) [-2, 3, 1, -2, 3, 0, 0, -9, 6, -5, 3, -2, -10, 6], -- SOS46
  squareFactor .mixed (3) [-9, -6, 3, -10, 0, 0, 1, 10, -7, -6, -3, 0, -8, 7], -- SOS464
  squareFactor .mixed (0) [2, 3, 2, 2, 5, 0, 0, -4, 3, -10, -5, -5, 7, 3], -- SOS471
  squareFactor .mixed (0) [2, 3, 1, 1, 5, 0, 0, -4, 3, -10, -4, -5, 8, 2], -- SOS474
  squareFactor .mixed (7) [5, -7, -3, 1, -10, 1, 0, -1, 5, 6, -8, -10, 1, -2], -- SOS475
  squareFactor .mixed (3) [3, -3, -1, 4, -2, 0, 0, -10, 3, 6, 6, -2, -3, -4], -- SOS476
  squareFactor .mixed (4) [6, -2, -4, 7, 0, 1, -1, -10, 3, 2, -2, 1, 3, -7], -- SOS477
  squareFactor .mixed (0) [6, -2, 3, 6, -3, 0, 0, -2, 10, -9, 1, 0, 3, -3], -- SOS479
  squareFactor .mixed (0) [1, 2, 4, 1, 1, 0, 0, -3, -9, 2, 5, -3, 10, -8], -- SOS481
  squareFactor .mixed (4) [-3, -10, 2, 3, -3, 1, 1, 2, 2, -5, 1, 0, -5, -1], -- SOS485
  squareFactor .mixed (4) [-1, 0, 3, -2, -3, 1, 0, 5, 6, -6, 1, 3, 0, -10], -- SOS488
  squareFactor .mixed (3) [-1, -4, -1, 7, -1, 1, 0, -6, 10, -3, 0, -2, -1, -3], -- SOS490
  squareFactor .mixed (0) [2, 8, -6, 5, -1, 0, -3, 8, 5, -9, 6, 6, 1, -10], -- SOS494
  squareFactor .mixed (2) [5, 8, 6, 7, -2, 0, 0, -10, -2, -2, -2, 1, 9, -8], -- SOS495
  squareFactor .mixed (1) [0, -8, -4, 1, -4, 0, 0, 10, 8, -7, -4, 0, -3, 2], -- SOS498
  squareFactor .mixed (2) [-1, -5, -2, 0, -7, 0, 0, 7, 5, 4, -4, -3, -10, 6], -- SOS500
  squareFactor .mixed (2) [6, 6, 1, 8, -6, 0, -1, -10, -2, 2, 0, 1, 6, -6], -- SOS503
  squareFactor .mixed (4) [-3, 5, -3, -5, 3, 1, 0, -10, 1, -8, -1, 1, -3, 3], -- SOS507
  squareFactor .mixed (9) [0, -1, -6, 0, 4, 1, -1, -8, -2, 7, -7, -10, -4, 3], -- SOS508
  squareFactor .mixed (4) [3, -2, -7, 4, -3, 1, 0, -10, 3, 1, 4, 2, -4, -3], -- SOS513
  squareFactor .mixed (0) [0, 0, 2, 0, -1, 0, 0, 4, 7, -5, -4, -4, 10, -4], -- SOS514
  squareFactor .mixed (3) [2, 7, 3, 2, -5, 0, 0, 1, 1, 9, 1, 0, -1, -10], -- SOS517
  squareFactor .mixed (2) [-3, -1, 5, -2, 2, 0, 1, -2, 10, -6, -2, -1, -2, -1], -- SOS522
  squareFactor .mixed (4) [-7, -4, -1, -1, -8, 1, -2, 6, 4, -10, -1, 3, 4, -8], -- SOS524
  squareFactor .mixed (2) [2, -1, 0, 3, -4, 0, 0, 4, -5, 10, 2, -4, -9, 3], -- SOS525
  squareFactor .mixed (1) [1, 4, 2, 0, 6, 0, 0, 10, -7, -4, -5, 3, 4, -7], -- SOS527
  squareFactor .mixed (4) [-3, 3, -2, -2, 0, 1, 0, -10, 3, -3, -2, -1, -1, 0], -- SOS531
  squareFactor .mixed (0) [1, -2, -1, 1, 1, 0, 0, 0, 1, -10, 1, 1, -4, 10], -- SOS539
  squareFactor .mixed (7) [4, 4, -4, 7, -2, 1, 0, -10, 7, 2, 0, -1, -4, -7], -- SOS541
  squareFactor .mixed (3) [2, 5, -7, 4, 8, 0, 0, 8, -3, -4, -9, -10, 1, 8], -- SOS542
  squareFactor .mixed (2) [0, 4, -8, 4, 10, 0, 0, 2, 9, 0, -9, -8, 8, -7], -- SOS545
  squareFactor .mixed (2) [0, 7, 0, -1, 6, 0, 0, 10, -4, 2, 0, -2, -8, 0], -- SOS550
  squareFactor .mixed (2) [2, -3, -7, 4, -5, 0, 0, -8, 10, -6, 3, 2, 2, -4], -- SOS551
  squareFactor .mixed (2) [1, -3, 0, 1, -3, 0, 0, 0, 7, -8, -1, -3, 10, -8], -- SOS554
  squareFactor .mixed (0) [1, 0, -5, -3, -2, 0, 1, -1, -5, 10, 1, -1, 2, -3], -- SOS558
  squareFactor .mixed (5) [6, 10, 9, 8, -2, 1, -2, -10, 2, -2, -3, 0, -10, 3], -- SOS561
  squareFactor .mixed (1) [-1, -1, 1, -1, 1, 0, 0, 6, -1, -6, -1, -2, 10, -10], -- SOS564
  squareFactor .mixed (1) [1, -6, -4, 5, -10, 0, 0, 1, -7, -4, 10, 9, 3, -9], -- SOS565
  squareFactor .mixed (3) [1, -1, -3, -1, -10, 0, 0, 2, -7, 6, 3, 2, 2, -7], -- SOS566
  squareFactor .mixed (1) [-5, 1, 2, -2, 0, 0, 0, -5, -5, -10, 4, 3, 4, 0], -- SOS568
  squareFactor .mixed (3) [-6, 3, 0, -10, -5, 0, 1, -4, -1, -1, -4, -4, -4, 8], -- SOS571
  squareFactor .mixed (4) [1, 1, 4, 1, 0, 1, 0, -10, 3, 3, -1, -2, 6, -8], -- SOS573
  squareFactor .mixed (10) [-2, -7, 3, -2, -9, 2, 0, 2, 0, -8, 6, -6, -5, -3], -- SOS575
  squareFactor .mixed (6) [1, -2, -5, 0, -10, 1, 0, -3, -2, -2, 3, 2, -1, -6], -- SOS576
  squareFactor .mixed (2) [1, 10, -1, -2, 5, 0, 0, -10, 3, -7, -5, 5, 3, -3], -- SOS577
  squareFactor .mixed (3) [-2, 5, -1, -5, -6, 0, 0, 9, -10, 2, -6, -6, 1, 3], -- SOS580
  squareFactor .mixed (4) [2, 3, -5, 0, -10, 1, 0, 2, -9, 2, 1, 0, 4, -6], -- SOS585
  squareFactor .mixed (1) [-1, 6, -1, -5, 4, 0, 0, -1, -2, 6, 2, 2, 3, -10], -- SOS593
  squareFactor .mixed (3) [4, 7, -9, 2, -7, 1, -1, -9, 3, -10, -4, 5, 3, 1], -- SOS594
  squareFactor .mixed (5) [2, -6, 3, -6, 3, 0, 1, 5, -6, -10, -1, -3, -5, 6], -- SOS595
  squareFactor .mixed (3) [4, -5, 3, 4, -3, 1, 1, 7, -6, 4, -1, 1, -10, 0], -- SOS598
  squareFactor .mixed (0) [2, -7, 3, 7, 9, 0, 1, 8, 1, -10, -1, -6, -3, 7], -- SOS599
  squareFactor .mixed (1) [-2, 1, -6, 6, -4, 0, -1, -10, 6, -9, -1, 3, 0, 4], -- SOS601
  squareFactor .mixed (2) [0, -3, 2, 0, -10, 0, 0, -4, 1, -1, -3, 0, 1, 3], -- SOS605
  squareFactor .mixed (0) [6, -2, 2, 8, -5, 1, 0, -5, 3, -6, -1, 5, 10, -7], -- SOS608
  squareFactor .mixed (3) [3, -2, 4, 2, 3, 0, 0, -10, 3, -3, 7, -1, 1, -7], -- SOS609
  squareFactor .mixed (4) [0, -2, 1, -4, -2, 0, 0, 10, -8, 1, 1, 1, -6, -3], -- SOS612
  squareFactor .mixed (3) [1, 0, -2, 2, -1, 0, 0, -10, 1, -9, 1, 8, 0, -3], -- SOS613
  squareFactor .mixed (2) [-9, -1, 3, 1, -9, 0, 0, 10, 3, -7, -5, -5, 5, -1], -- SOS614
  squareFactor .mixed (8) [4, 3, 6, -8, -10, 1, 1, 1, -9, 2, -2, 2, 0, -9], -- SOS617
  squareFactor .mixed (5) [-6, 1, -5, -9, -4, 0, -1, 10, -8, -2, -2, -5, 0, 0], -- SOS618
  squareFactor .mixed (1) [0, 0, -1, 2, 1, 0, 0, -8, 10, -6, -1, -1, 0, 2], -- SOS621
  squareFactor .mixed (1) [0, 5, 4, 5, 4, 0, -1, -9, 4, -10, 6, 5, -2, -3], -- SOS624
  squareFactor .mixed (1) [2, -3, 0, 0, -3, 1, 0, -9, 0, 3, -6, 10, 0, -3], -- SOS625
  squareFactor .mixed (6) [5, -6, 2, 7, -5, 1, 0, 3, -7, 2, -3, 2, -10, -2], -- SOS627
  squareFactor .mixed (1) [1, -2, -1, 1, -3, 0, 1, -7, 10, -2, -2, -2, 3, -1], -- SOS637
  squareFactor .mixed (1) [-1, 6, 1, -1, 3, 0, 0, -3, -6, 0, -7, -1, 10, -9], -- SOS638
  squareFactor .mixed (3) [-3, -2, 7, -2, 6, 0, 2, -8, 5, -10, 3, 0, -3, 0], -- SOS640
  squareFactor .mixed (4) [-1, 0, 2, -1, 0, 1, 0, -1, 1, -4, 4, 2, -10, 2], -- SOS86
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 1 8 false 1, -- T_CHR-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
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
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0160 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0160.txt"

/-- The 652 terms printed at X0160 give the contradiction. -/
theorem X0160_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0160, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0160 termsX0160 (by decide +kernel) z hz h

def factorsX0162 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 5 1 9 true 3, -- C_FHS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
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
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 4 9 5 1 (24/5), -- Q_ESFH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0162 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0162.txt"

/-- The 213 terms printed at X0162 give the contradiction. -/
theorem X0162_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0162, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0162 termsX0162 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
