module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0216 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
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
  quadFactor .mixed 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .mixed 4 1 6 8 (24/5), -- Q_EHPR_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 1 8 false 1, -- T_CHR-
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .mixed 4 7 8 true 1, -- T_EQR+
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
  triangleFactor .mixed 6 7 8 false 1, -- T_PQR-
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

private def termsX0216 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0216.txt"

/-- The 264 terms printed at X0216 give the contradiction. -/
theorem X0216_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0216, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0216 termsX0216 (by decide +kernel) z hz h

def factorsX0219 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 4 9 true 3, -- C_CES_1
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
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
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 3 4 9 5 (24/5), -- Q_CESF_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 3 4 true 1, -- T_ACE+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0219 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0219.txt"

/-- The 116 terms printed at X0219 give the contradiction. -/
theorem X0219_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0219, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0219 termsX0219 (by decide +kernel) z hz h

def factorsX0222 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 5 1 9 true 3, -- C_FHS_1
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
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
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 4 9 5 1 (24/5), -- Q_ESFH_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k s, -- top_py_S
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0222 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0222.txt"

/-- The 112 terms printed at X0222 give the contradiction. -/
theorem X0222_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0222, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0222 termsX0222 (by decide +kernel) z hz h

def factorsX0232 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 24, -- L24
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 8, -- L8
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 6 true 1, -- T_ABP+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 5 6 false 1, -- T_AFP-
  triangleFactor .narrow 0 6 9 true 1, -- T_APS+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s] -- top_y_S

private def termsX0232 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0232.txt"

/-- The 24 terms printed at X0232 give the contradiction. -/
theorem X0232_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0232, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0232 termsX0232 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
