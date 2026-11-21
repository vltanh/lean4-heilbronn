module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0112 : List Expr := [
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
  quadFactor .central 5 1 7 6 (24/5), -- Q_FHQP_1
  squareFactor .central (1) [1, 0, -1, 6, -10, -2, -4, -1, 1, 3, 1, 0, 0, 2], -- SOS100
  squareFactor .central (9) [7, -1, 4, -8, 3, 0, -10, 6, -3, -6, 8, 0, -5, 2], -- SOS114
  squareFactor .central (4) [1, 1, -1, 10, -3, 0, -5, -1, 2, -8, 3, -3, -6, 3], -- SOS115
  squareFactor .central (1) [0, 1, -1, 1, 0, -1, -8, 0, -1, -9, -6, 5, 1, 10], -- SOS116
  squareFactor .central (3) [1, 2, 0, -4, -10, -1, -4, 1, 3, 0, 0, 1, 4, 1], -- SOS118
  squareFactor .central (3) [-1, -1, 2, 5, -6, 3, -2, -1, 1, -3, 10, -5, -3, 0], -- SOS119
  squareFactor .central (3) [2, 2, 1, -10, 1, -1, 1, 2, 0, 7, 10, -5, 0, -7], -- SOS120
  squareFactor .central (2) [2, 1, 1, -10, -6, 0, 1, 4, 1, -3, -2, 2, 1, 4], -- SOS125
  squareFactor .central (1) [0, 1, 2, -5, 3, 3, -5, 2, 0, 0, -8, 10, 2, 0], -- SOS126
  squareFactor .central (7) [-1, -5, 4, -6, 4, -1, -10, 2, 0, -2, 3, 10, -9, 2], -- SOS128
  squareFactor .central (8) [1, 2, -1, 1, -1, -2, -6, 2, -1, -7, 10, -1, 1, -8], -- SOS131
  squareFactor .central (1) [-4, -4, 2, 10, 2, 3, -5, -5, -1, -4, 2, -1, 0, -2], -- SOS132
  squareFactor .central (8) [-9, 2, 1, 7, -10, 3, -5, -7, 7, -7, -4, 8, 6, -7], -- SOS133
  squareFactor .central (6) [1, 1, 2, -6, -2, 2, -3, 3, 0, -10, 4, -1, 3, 1], -- SOS135
  squareFactor .central (7) [8, -2, 3, -8, 4, 1, -6, 8, -1, -10, 3, 3, -5, 5], -- SOS137
  squareFactor .central (2) [-1, -3, 4, 8, -3, 6, -2, 0, 3, -10, -7, 7, 1, 0], -- SOS138
  squareFactor .central (8) [8, -2, 4, -7, 3, -1, -10, 5, -1, -4, 10, 2, -4, -1], -- SOS141
  squareFactor .central (4) [2, 3, 1, -6, 4, -1, -10, 5, -3, -5, 8, 1, 1, -1], -- SOS143
  squareFactor .central (5) [3, -1, 3, -8, 10, 0, -9, 6, -4, -4, 6, -2, -1, -1], -- SOS145
  squareFactor .central (6) [0, -2, 0, 0, -5, 1, -5, -2, 3, -6, -9, 10, -1, 2], -- SOS147
  squareFactor .central (5) [-2, -2, 0, -10, -4, 0, 5, -2, -1, 7, 6, -3, -5, -4], -- SOS18
  squareFactor .central (2) [0, -1, 0, 5, -10, 1, 2, 0, -1, 9, -4, 8, -5, -4], -- SOS20
  squareFactor .central (3) [-2, -2, 2, -7, -3, 1, 10, 0, 0, 7, -9, 9, -2, -6], -- SOS26
  squareFactor .central (3) [-1, 0, 0, -10, -1, 1, 6, 0, -1, 4, -1, 5, -2, -7], -- SOS34
  squareFactor .central (2) [-3, 0, 2, 0, -10, 0, 7, -2, -1, 7, -1, 0, -4, -1], -- SOS37
  squareFactor .central (2) [-2, -1, 2, 2, -9, 2, 7, 0, 0, 10, 6, -5, -7, -1], -- SOS39
  squareFactor .central (2) [-5, -4, 2, -4, -2, 1, 10, -3, -5, 7, 4, -1, -7, -4], -- SOS49
  squareFactor .central (0) [2, 2, 1, -6, 8, -2, -5, 2, 2, -5, 5, -7, -4, 10], -- SOS50
  squareFactor .central (1) [-3, -3, -1, -5, 0, 2, 3, -2, 0, 10, -1, 2, -2, -4], -- SOS51
  squareFactor .central (1) [-4, -4, 2, -5, 3, 1, 8, -4, -4, 9, 5, -3, -10, -2], -- SOS56
  squareFactor .central (3) [-3, -3, 3, 2, -9, 0, 10, -1, -3, 1, 4, -5, -3, -1], -- SOS60
  squareFactor .central (3) [-3, -4, 3, 2, -10, 0, 10, -1, -3, 2, 3, -3, -4, -2], -- SOS61
  squareFactor .central (0) [5, 6, 0, 0, 5, -2, -10, 3, 1, -9, 3, -4, 2, 8], -- SOS64
  squareFactor .central (1) [3, 2, 0, 8, -7, 0, -2, 2, 0, -7, -4, 4, 10, -6], -- SOS65
  squareFactor .central (5) [0, 0, 2, -5, 4, -1, -7, 2, -1, 2, 10, -7, -4, -1], -- SOS67
  squareFactor .central (0) [2, 2, -1, 8, -7, 1, -4, 1, 2, -4, -7, 6, 10, -5], -- SOS70
  squareFactor .central (5) [0, 1, -1, 0, -4, 1, 2, -2, 0, -8, -5, 10, -1, -2], -- SOS73
  squareFactor .central (2) [1, 3, -1, -4, 5, 0, 5, -3, 2, -10, -3, 5, -9, 7], -- SOS74
  squareFactor .central (1) [5, 5, -2, 3, -2, -1, -10, 5, 5, -9, -1, 0, 9, 2], -- SOS78
  squareFactor .central (7) [-1, 0, 1, -8, 2, -3, -9, 2, -3, 8, 10, -4, -3, -6], -- SOS79
  squareFactor .central (0) [4, 5, 0, -1, 4, -1, -9, 4, 5, -9, 0, -2, 1, 10], -- SOS80
  squareFactor .central (4) [1, 4, -1, -6, -9, 2, -3, 1, 3, 3, -6, 10, -3, 2], -- SOS81
  squareFactor .central (3) [-1, 1, -2, -8, 7, -2, -10, 0, 0, 2, 4, -4, -5, 8], -- SOS82
  squareFactor .central (4) [2, 4, 2, -9, 9, 1, -2, 0, 3, -9, 5, -2, -10, 10], -- SOS84
  squareFactor .central (4) [4, -1, 5, -9, -8, 0, 1, 3, 0, -1, 10, -6, 3, -2], -- SOS85
  squareFactor .central (4) [1, 0, -2, 4, -5, -2, 0, 0, 0, -10, -3, 3, 5, -3], -- SOS87
  squareFactor .central (5) [-1, 4, -1, -10, 4, 0, -8, -2, 1, -5, -4, 8, -2, 7], -- SOS89
  squareFactor .central (1) [0, -1, -2, -1, 4, -3, -6, 2, -1, 4, 7, -10, -6, 5], -- SOS90
  squareFactor .central (3) [1, -2, -2, 7, -7, -2, 0, 0, -1, -8, -6, 6, 10, -10], -- SOS92
  squareFactor .central (1) [1, 1, 1, -8, 8, 0, -4, -1, 1, 2, 5, -3, -10, 8], -- SOS95
  squareFactor .central (3) [0, 3, 0, -5, 3, -1, 3, -1, 2, -9, 2, -4, -7, 10], -- SOS97
  squareFactor .central (1) [3, 1, 0, 7, -7, 2, -6, 2, 1, -1, -3, 2, 10, -7], -- SOS98
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 8 false 1, -- T_CHR-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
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

private def termsX0112 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0112.txt"

/-- The 645 terms printed at X0112 give the contradiction. -/
theorem X0112_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0112, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0112 termsX0112 (by decide +kernel) z hz h

def factorsX0115 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 4 5 7 true 3, -- C_EFQ_1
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
  quadFactor .central 0 6 5 1 8, -- Q_APFH_2
  quadFactor .central 2 6 5 1 8, -- Q_BPFH_2
  quadFactor .central 2 6 9 7 (24/5), -- Q_BPSQ_1
  quadFactor .central 4 9 5 7 (24/5), -- Q_ESFQ_1
  quadFactor .central 5 1 7 6 (24/5), -- Q_FHQP_1
  quadFactor .central 5 7 6 9 (24/5), -- Q_FQPS_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 true 1, -- T_AEP+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 8 false 1, -- T_CHR-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0115 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0115.txt"

/-- The 358 terms printed at X0115 give the contradiction. -/
theorem X0115_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0115, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0115 termsX0115 (by decide +kernel) z hz h

def factorsX0117 : List Expr := [
  triangleFactor .central 0 2 4 true 3, -- C_ABE_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 4 1 true 3, -- C_AEH_1
  triangleFactor .central 2 4 9 true 3, -- C_BES_1
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
  triangleFactor .central 5 6 7 false 3, -- C_FPQ_1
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 6 9 7 (24/5), -- Q_APSQ_1
  quadFactor .central 2 4 9 7 8, -- Q_BESQ_2
  quadFactor .central 2 6 5 1 8, -- Q_BPFH_2
  quadFactor .central 2 6 8 1 (24/5), -- Q_BPRH_1
  quadFactor .central 2 6 9 7 (24/5), -- Q_BPSQ_1
  quadFactor .central 4 5 1 7 (24/5), -- Q_EFHQ_1
  quadFactor .central 5 1 7 6 (24/5), -- Q_FHQP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 8 false 1, -- T_CHR-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 6 true 1, -- T_EFP+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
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

private def termsX0117 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0117.txt"

/-- The 399 terms printed at X0117 give the contradiction. -/
theorem X0117_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0117, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0117 termsX0117 (by decide +kernel) z hz h

def factorsX0119 : List Expr := [
  triangleFactor .central 4 7 9 false 3, -- C_EQS_1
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
  quadFactor .central 0 2 3 4 (24/5), -- Q_ABCE_1
  quadFactor .central 4 9 5 7 (24/5), -- Q_ESFQ_1
  squareFactor .central (4) [1, -1, 0, -10, -2, 2, -7, 0, 3, -7, -3, 8, 1, 5], -- SOS101
  squareFactor .central (7) [1, -2, 1, -5, -4, 2, -2, 1, 1, 1, 10, -9, -4, 1], -- SOS104
  squareFactor .central (2) [1, -1, 0, 7, 0, -1, -1, 2, 1, -3, 10, -8, 3, -6], -- SOS105
  squareFactor .central (6) [-1, -3, 1, -3, -10, -2, 6, 1, -1, -4, 3, 1, -6, 1], -- SOS106
  squareFactor .central (3) [0, -3, 0, -10, -4, 1, 1, -1, 1, 4, -1, 3, -5, 3], -- SOS109
  squareFactor .central (0) [0, 0, 0, 2, 1, 0, 1, 0, 0, 10, 3, -7, -6, 1], -- SOS113
  squareFactor .central (6) [2, -2, 1, 0, -4, 2, -1, 2, -1, 4, 10, -6, -5, -4], -- SOS114
  squareFactor .central (1) [-1, -3, 0, -10, 0, 0, -4, 1, 0, 4, -1, 5, -3, 3], -- SOS118
  squareFactor .central (7) [-2, -2, 1, -10, -9, 2, -6, -1, 3, 2, 7, 3, -4, 2], -- SOS119
  squareFactor .central (7) [-3, 1, 1, -9, -7, -1, -10, 0, 0, -9, 8, 6, 4, 0], -- SOS121
  squareFactor .central (1) [-1, 0, 0, -10, -2, 3, -2, 1, -1, 5, -2, -1, 0, 4], -- SOS123
  squareFactor .central (4) [-1, -4, 0, -6, -3, 3, 4, 0, -3, 10, 3, -5, -9, 0], -- SOS125
  squareFactor .central (8) [1, -3, 1, -10, -10, 3, -3, 1, 0, 2, 9, 2, -5, -1], -- SOS127
  squareFactor .central (2) [-1, -3, 0, -5, -1, 2, 2, 0, -1, 10, 2, -4, -8, 1], -- SOS129
  squareFactor .central (2) [0, -1, 0, 1, -1, 0, 0, 2, -1, 8, 4, -10, -2, -1], -- SOS131
  squareFactor .central (2) [0, -3, 0, -4, -4, 1, 10, 1, 0, -4, 2, 0, -7, 3], -- SOS134
  squareFactor .central (6) [-2, -2, 1, 6, -4, 3, -9, 0, 5, -2, 10, 7, -5, -6], -- SOS137
  squareFactor .central (5) [1, 1, 1, 2, -5, 0, -10, 1, 2, -2, -2, 4, 2, 0], -- SOS139
  squareFactor .central (0) [2, 1, 0, 3, 1, 3, -7, -2, 0, 8, 9, -10, 0, -1], -- SOS140
  squareFactor .central (8) [5, -5, 1, 1, -1, -2, 10, 3, 0, -4, -8, -2, -8, -3], -- SOS141
  squareFactor .central (9) [5, -8, 1, 1, -1, -2, 10, 4, 2, -4, -7, -4, -9, -3], -- SOS143
  squareFactor .central (1) [-1, 1, 0, -10, -8, 1, -1, 0, 3, 1, 1, 1, 0, 3], -- SOS144
  squareFactor .central (7) [2, -8, 1, 4, -10, 0, -8, 1, -7, -10, 5, 7, 4, -2], -- SOS145
  squareFactor .central (3) [0, 0, 0, 2, -5, 2, 0, 0, 3, -3, -1, -5, -5, 10], -- SOS146
  squareFactor .central (4) [0, -3, 0, 3, -6, 1, -10, 0, 0, 2, 2, 0, 2, -1], -- SOS149
  squareFactor .central (4) [4, 3, 0, -7, 8, -2, -10, -1, -2, -2, 7, -7, -5, 8], -- SOS156
  squareFactor .central (5) [0, 0, 1, 4, -7, -2, 5, -1, 5, 2, 5, -6, -10, 0], -- SOS157
  squareFactor .central (1) [-2, 1, 0, -1, -7, 1, -7, -1, -3, 1, -1, 7, -6, 10], -- SOS158
  squareFactor .central (2) [0, 3, 0, -10, 3, -2, -1, -2, 1, 0, 1, 0, 1, 0], -- SOS159
  squareFactor .central (3) [6, 3, 0, 8, -10, 3, -10, -1, -6, 1, 3, 0, 9, -5], -- SOS162
  squareFactor .central (1) [2, 0, 0, 8, -7, 1, 3, -2, 7, 3, 7, -10, 2, -1], -- SOS164
  squareFactor .central (1) [-1, -2, 0, 4, -8, 4, 1, -2, -3, 10, -1, 3, -1, -7], -- SOS165
  squareFactor .central (2) [1, 3, 0, -2, 1, 0, -6, 1, 1, -3, 8, 0, -10, 10], -- SOS168
  squareFactor .central (2) [0, 0, 0, 2, 2, 0, -4, 4, -4, 2, -10, 6, 3, -4], -- SOS169
  squareFactor .central (2) [1, 0, 0, 5, 0, 1, 0, 0, -1, 5, -10, 4, 6, -10], -- SOS171
  squareFactor .central (2) [0, 0, 0, 3, -4, 4, 3, 0, -3, -10, 2, 5, 3, -4], -- SOS172
  squareFactor .central (0) [2, 2, 0, -6, 7, -5, -1, 3, 2, -10, 0, -2, -3, 9], -- SOS175
  squareFactor .central (5) [0, -2, 1, -5, 3, -5, 4, -1, 1, -3, 3, -5, -10, 5], -- SOS184
  squareFactor .central (6) [-1, 0, 1, -5, -8, 4, -5, 0, -1, 0, 10, -7, -3, 5], -- SOS185
  squareFactor .central (4) [2, 2, 0, -8, -1, -3, 1, -3, -6, 1, -9, 10, -3, -3], -- SOS188
  squareFactor .central (1) [1, 2, 0, -2, -1, -3, 0, -1, -2, 10, -5, -4, -4, 2], -- SOS190
  squareFactor .central (2) [4, 1, 1, 6, -2, -3, 2, 1, 0, -10, 2, -3, 4, -1], -- SOS195
  squareFactor .central (5) [5, -2, 0, 0, 2, -4, -5, -1, -1, 10, 2, -5, -8, -1], -- SOS198
  squareFactor .central (3) [-1, -2, 0, -4, -8, 2, 5, -1, 2, -10, 4, -2, -2, 6], -- SOS200
  squareFactor .central (1) [-3, 3, -1, -10, 2, 2, -2, -3, 0, -3, -3, 3, 1, 5], -- SOS202
  squareFactor .central (2) [0, 1, 1, -4, -1, 2, 0, 1, 1, -10, -1, 6, 2, 0], -- SOS205
  squareFactor .central (8) [-9, -10, -3, -9, -2, -8, 10, -2, -8, 0, 5, -7, -10, 1], -- SOS209
  squareFactor .central (3) [-1, -3, 0, -9, -2, -2, 2, -1, 2, 0, -3, -7, -4, 10], -- SOS210
  squareFactor .central (1) [-2, -1, -1, -6, -5, -1, 5, -2, 2, 1, -2, 10, -2, -3], -- SOS212
  squareFactor .central (9) [-6, 4, -2, 1, -10, -1, 4, -3, 8, 2, 10, -6, -3, -8], -- SOS216
  squareFactor .central (1) [-1, -4, -3, -1, -5, 1, 4, -1, -5, 9, 7, 4, -3, -10], -- SOS224
  squareFactor .central (1) [0, -2, 0, -10, 8, -2, 4, 0, -1, -9, -4, -3, 3, 1], -- SOS227
  squareFactor .central (7) [5, 6, 1, -3, -10, 5, -4, 0, -9, -5, 0, 4, 8, -7], -- SOS228
  squareFactor .central (0) [1, -3, -1, -7, 10, 1, -4, 3, -2, -4, -2, 2, -4, 5], -- SOS229
  squareFactor .central (3) [-1, -1, 1, 3, 7, -2, 7, -1, -2, -1, -4, -10, 0, -4], -- SOS230
  squareFactor .central (4) [-2, -3, 0, 2, -5, -4, 9, 0, 0, -3, -4, -10, 0, 3], -- SOS232
  squareFactor .central (1) [-2, 1, -1, -1, 0, -3, 3, 1, -3, 8, 10, 0, -7, -6], -- SOS235
  squareFactor .central (6) [7, -8, 4, -4, 5, -9, -10, 5, -1, 3, 4, 1, -2, -5], -- SOS237
  squareFactor .central (3) [-1, 4, 1, 3, 3, -2, -6, 2, 2, -2, -5, -10, 2, 7], -- SOS239
  squareFactor .central (4) [4, 2, -1, -3, -3, 0, 2, 2, -2, 10, 1, 1, -7, -7], -- SOS241
  squareFactor .central (1) [-3, 0, 0, -3, 8, -4, 10, -2, -3, -5, -2, 2, -6, -3], -- SOS242
  squareFactor .central (9) [3, 4, 7, 6, -4, 4, -5, 2, -7, -9, 1, 0, 7, -10], -- SOS243
  squareFactor .central (0) [3, -6, 0, 3, 4, -2, 2, 6, -2, -5, -1, -10, -4, 9], -- SOS246
  squareFactor .central (8) [0, 9, 6, 5, 0, 6, -8, -5, -1, -5, -10, -3, 6, -4], -- SOS249
  squareFactor .central (4) [-5, -2, 0, -1, -10, 2, 1, 3, 0, 0, 4, -5, -2, 5], -- SOS250
  squareFactor .central (6) [-4, -1, 2, -10, 1, 4, -6, 0, 1, -8, -4, -7, 7, 7], -- SOS251
  squareFactor .central (1) [-2, -1, 0, -7, 4, 4, -10, -1, -2, 0, 3, -2, 7, 2], -- SOS252
  squareFactor .central (4) [1, 7, -1, -10, 2, -7, -1, 3, 0, 1, -5, 6, 4, -6], -- SOS253
  squareFactor .central (1) [1, 3, 1, 10, -5, -2, -2, 1, -5, -4, -3, 0, 3, 1], -- SOS257
  squareFactor .central (3) [-1, 5, -2, -10, 3, -7, -2, 2, 3, 2, -5, 3, 3, -3], -- SOS258
  squareFactor .central (10) [1, 1, 8, -3, 3, 4, -7, 3, 5, -8, -4, -7, -3, 5], -- SOS259
  squareFactor .central (2) [2, -3, 2, -10, -8, 5, 1, -4, -4, 0, 5, -1, 3, -1], -- SOS262
  squareFactor .central (2) [2, 3, 1, -8, -4, 1, -1, -1, -3, -10, -2, 5, 7, 1], -- SOS271
  squareFactor .central (5) [-8, -3, -5, -6, 3, -5, 0, 1, 10, 8, -4, -8, -10, 8], -- SOS272
  squareFactor .central (1) [4, 4, 1, 2, -3, 1, 2, 2, -4, -2, 3, 4, 5, -10], -- SOS273
  squareFactor .central (1) [1, 0, 0, -1, 3, -1, -5, 0, -2, -8, 7, -9, 10, -1], -- SOS280
  squareFactor .central (3) [5, -4, -1, -10, -3, 3, 6, -5, 4, 10, -9, 4, -5, -2], -- SOS281
  squareFactor .central (6) [-3, -2, -2, -3, -5, -1, 5, -3, 0, 0, -2, 3, 3, -10], -- SOS282
  squareFactor .central (6) [-1, -1, -5, -2, -4, 3, 10, 5, 5, 8, 1, -5, -9, -6], -- SOS285
  squareFactor .central (10) [-3, -1, 1, -3, -5, 6, -8, -1, 2, -1, 5, 3, -8, 2], -- SOS286
  squareFactor .central (2) [1, 1, -1, 1, -6, -2, 4, 0, -4, 6, -10, 2, -1, 0], -- SOS290
  squareFactor .central (4) [2, 2, -1, -5, -10, 5, 1, 1, 2, 2, 7, 2, 0, -5], -- SOS291
  squareFactor .central (0) [2, 0, 0, -10, -7, -2, 3, 1, -3, -5, -2, -5, 10, 4], -- SOS294
  squareFactor .central (7) [3, 3, 5, -6, 0, 4, 0, -2, 2, -3, -10, 0, -2, 2], -- SOS298
  squareFactor .central (3) [10, 1, 7, -2, 6, 1, -6, 7, 4, -8, 0, -4, -6, 10], -- SOS299
  squareFactor .central (3) [0, -4, 3, 10, 1, -1, -2, 3, 0, -4, -6, -2, 8, -6], -- SOS300
  squareFactor .central (2) [-1, 0, 0, -3, -1, 0, -3, -1, -1, 5, 2, -10, 1, 3], -- SOS301
  squareFactor .central (3) [-2, 1, -6, 9, -1, 4, -8, 0, 3, -10, 9, -2, 10, -8], -- SOS302
  squareFactor .central (5) [-2, -5, 6, -2, -1, -5, -1, 6, -1, 4, -10, -10, 6, 0], -- SOS304
  squareFactor .central (5) [-1, 5, -6, -10, 0, 5, -8, -5, 6, 5, 1, 1, 1, -2], -- SOS305
  squareFactor .central (0) [1, 2, 0, 1, -3, 2, -3, 2, -3, 2, -2, -10, 4, 6], -- SOS308
  squareFactor .central (0) [3, 4, -1, -2, -8, -1, 10, 1, -4, -4, -7, 3, 3, 1], -- SOS310
  squareFactor .central (1) [-1, -6, 0, 10, -5, 0, 2, -1, 3, 8, -9, -2, -7, 1], -- SOS311
  squareFactor .central (6) [-6, 0, -3, -6, -4, 2, -4, -5, 3, 10, -1, -6, -3, 1], -- SOS312
  squareFactor .central (6) [-9, -9, -5, -1, -6, -6, -8, 0, 7, 10, 1, 7, -5, -5], -- SOS314
  squareFactor .central (3) [-2, -7, 10, 6, 9, -9, 1, -4, 1, 6, -4, -8, -2, -7], -- SOS316
  squareFactor .central (2) [-1, -2, 0, -6, -10, 0, 6, 0, -1, 7, 0, 2, -5, 0], -- SOS32
  squareFactor .central (4) [4, 0, 1, -6, 8, 2, 9, -4, 1, -5, -7, 1, 0, -10], -- SOS321
  squareFactor .central (4) [2, 8, -4, -10, 1, 6, -7, -4, 4, 1, 2, 0, 3, -1], -- SOS322
  squareFactor .central (10) [-10, 0, 2, 2, -7, 5, 0, -3, 5, -5, 3, -3, 3, -9], -- SOS323
  squareFactor .central (6) [5, 1, 0, -2, -10, -5, 2, 8, -2, -3, 5, -2, -4, 4], -- SOS325
  squareFactor .central (3) [5, -4, 3, -1, 4, 2, -7, -1, 3, -10, 3, 2, -2, 4], -- SOS326
  squareFactor .central (1) [-2, 3, -7, 5, -2, 2, -2, 0, 4, -8, 10, 0, 7, -6], -- SOS327
  squareFactor .central (3) [0, -2, -1, 3, -9, 0, 7, 0, 0, -3, 10, -10, -4, 4], -- SOS328
  squareFactor .central (3) [2, -3, 1, -1, 3, -3, -6, -3, 0, -10, 3, -3, 2, 4], -- SOS330
  squareFactor .central (3) [2, 0, -8, -7, 0, 2, 3, 6, -3, 6, 8, -2, -10, -1], -- SOS337
  squareFactor .central (2) [1, -3, 9, -4, 8, -1, 0, -8, 8, -10, -9, 9, -1, 0], -- SOS338
  squareFactor .central (2) [0, 2, 5, 2, 4, -10, 9, -1, -1, 8, -1, -7, -6, -5], -- SOS340
  squareFactor .central (1) [-7, -1, -2, -10, -5, -3, 5, -2, 2, 3, -5, 3, -2, 2], -- SOS341
  squareFactor .central (2) [2, 1, -2, 10, 3, 3, -2, -3, 2, 0, -3, -2, 1, -5], -- SOS342
  squareFactor .central (2) [-3, 1, -4, 2, 0, -5, -5, 5, -3, 3, 10, -5, -3, 0], -- SOS343
  squareFactor .central (2) [4, 0, 5, 2, 3, 1, -10, 3, 1, -9, 4, 0, 4, 1], -- SOS345
  squareFactor .central (7) [-3, -4, 2, -10, 0, -7, 1, 2, -3, 1, 0, -5, -8, 6], -- SOS347
  squareFactor .central (4) [-6, -2, -1, -1, -8, -3, 10, -1, -3, -3, -2, -1, -5, 5], -- SOS348
  squareFactor .central (1) [1, 0, 4, 0, 2, 1, -2, 1, -4, -2, 8, -10, -2, 4], -- SOS349
  squareFactor .central (3) [0, -1, 0, -8, -10, 1, 10, 2, 3, 7, 6, -3, -8, 2], -- SOS39
  squareFactor .central (1) [-1, -2, 0, -10, -4, 0, 0, 0, 1, 3, 4, -8, -1, 6], -- SOS74
  squareFactor .central (0) [3, 4, 0, 4, 5, -1, -10, 2, -1, -9, -4, 2, 3, 5], -- SOS78
  squareFactor .central (3) [1, -1, 0, -1, -3, 1, -4, 1, 5, -6, 10, -9, -2, 9], -- SOS81
  squareFactor .central (9) [1, 1, 1, 3, -9, 0, -9, 0, -9, -2, 4, 0, 8, -10], -- SOS84
  squareFactor .central (6) [1, -4, 0, 2, -10, 1, -6, 1, -8, 7, 1, -5, 7, -6], -- SOS85
  squareFactor .central (2) [1, 0, 0, 4, 2, 0, -10, 2, 1, -1, 1, -3, 0, 3], -- SOS86
  squareFactor .central (1) [2, 1, 0, 3, 3, -1, -6, 2, 1, -10, -2, -7, 4, 9], -- SOS89
  squareFactor .central (0) [3, 0, 0, 6, 0, 1, -10, 2, -2, -8, 2, 0, -1, 10], -- SOS90
  squareFactor .central (3) [1, 1, 0, 5, -6, 0, 6, 1, -1, 7, 8, -10, -4, -4], -- SOS91
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 4 6 false 1, -- T_BEP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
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

private def termsX0119 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0119.txt"

/-- The 649 terms printed at X0119 give the contradiction. -/
theorem X0119_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0119, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0119 termsX0119 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
