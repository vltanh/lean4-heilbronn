module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0258 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 24, -- L24
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 8, -- L8
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 5 1 6 9 (24/5), -- Q_FHPS_1
  triangleFactor .narrow 0 5 6 false 1, -- T_AFP-
  triangleFactor .narrow 0 6 9 true 1, -- T_APS+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 12 - coordinate .narrow 4 - k s] -- top_x_S

private def termsX0258 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0258.txt"

/-- The 16 terms printed at X0258 give the contradiction. -/
theorem X0258_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0258, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0258 termsX0258 (by decide +kernel) z hz h

def factorsX0260 : List Expr := [
  triangleFactor .narrow 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .narrow 2 3 5 true 3, -- C_BCF_1
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  separationFactor .narrow 1 9 13 false, -- DY_QS
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 17, -- L17
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 19, -- L19
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 8, -- L8
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 5 6 true 1, -- T_BFP+
  triangleFactor .narrow 2 5 7 false 1, -- T_BFQ-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0260 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0260.txt"

/-- The 104 terms printed at X0260 give the contradiction. -/
theorem X0260_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0260, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0260 termsX0260 (by decide +kernel) z hz h

def factorsX0261 : List Expr := [
  triangleFactor .narrow 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 13, -- L13
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 19, -- L19
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 24, -- L24
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 5 1 6 9 (24/5), -- Q_FHPS_1
  1 - (coordinate .narrow 5 - coordinate .narrow 3) * (coordinate .narrow 2 - coordinate .narrow 4) - k ((24/5)*s), -- Qup
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 9 false 1, -- T_BQS-
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 5 1 6 true 1, -- T_FHP+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0261 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0261.txt"

/-- The 256 terms printed at X0261 give the contradiction. -/
theorem X0261_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0261, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0261 termsX0261 (by decide +kernel) z hz h

def factorsX0262 : List Expr := [
  triangleFactor .narrow 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .narrow 2 1 9 false (149/20), -- C_BHS_2
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 0 8 12 false, -- DX_QS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 17, -- L17
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 19, -- L19
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 24, -- L24
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 4 9 1 (1000/91), -- Q_AESH_3
  quadFactor .narrow 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .narrow 2 4 9 1 8, -- Q_BESH_2
  quadFactor .narrow 3 4 9 1 (24/5), -- Q_CESH_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 6 7 false 1, -- T_APQ-
  triangleFactor .narrow 0 7 9 false 1, -- T_AQS-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 4 6 7 true 1, -- T_EPQ+
  triangleFactor .narrow 4 7 9 false 1, -- T_EQS-
  triangleFactor .narrow 1 6 7 true 1, -- T_HPQ+
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 13 - coordinate .narrow 3 - k s] -- top_y_S

private def termsX0262 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0262.txt"

/-- The 68 terms printed at X0262 give the contradiction. -/
theorem X0262_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0262, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0262 termsX0262 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
