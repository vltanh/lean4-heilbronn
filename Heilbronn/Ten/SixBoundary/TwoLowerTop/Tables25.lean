module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0235 : List Expr := [
  triangleFactor .narrow 2 3 9 true (149/20), -- C_BCS_2
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 8, -- L8
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 5 1 9 true 1] -- T_FHS+

private def termsX0235 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0235.txt"

/-- The 13 terms printed at X0235 give the contradiction. -/
theorem X0235_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0235, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0235 termsX0235 (by decide +kernel) z hz h

def factorsX0237 : List Expr := [
  triangleFactor .narrow 0 2 8 true 3, -- C_ABR_1
  triangleFactor .narrow 0 3 4 true (149/20), -- C_ACE_2
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 3 4 1 true 3, -- C_CEH_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 10 false, -- DX_PR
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
  boxFactor .narrow 17, -- L17
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 19, -- L19
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 20, -- L20
  boxFactor .narrow 21, -- L21
  boxFactor .narrow 22, -- L22
  boxFactor .narrow 23, -- L23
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
  quadFactor .narrow 0 2 3 8 (24/5), -- Q_ABCR_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 4 8 false 1, -- T_AER-
  triangleFactor .narrow 0 5 9 false 1, -- T_AFS-
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 7 8 true 1, -- T_AQR+
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 4 7 true 1, -- T_BEQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 8 false 1, -- T_BQR-
  triangleFactor .narrow 2 7 9 false 1, -- T_BQS-
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 4 5 1 true 1, -- T_EFH+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 4 6 8 true 1, -- T_EPR+
  triangleFactor .narrow 4 7 8 true 1, -- T_EQR+
  triangleFactor .narrow 4 8 9 false 1, -- T_ERS-
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  (1 - coordinate .narrow 3) * (coordinate .narrow 12 - coordinate .narrow 4) - k s, -- top_px_S
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k s, -- top_py_S
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0237 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0237.txt"

/-- The 211 terms printed at X0237 give the contradiction. -/
theorem X0237_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0237, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0237 termsX0237 (by decide +kernel) z hz h

def factorsX0238 : List Expr := [
  triangleFactor .narrow 2 4 6 true (149/20), -- C_BEP_2
  triangleFactor .narrow 4 7 9 false 3, -- C_EQS_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  (1 - coordinate .narrow 3) * (coordinate .narrow 12 - coordinate .narrow 4) - k s, -- top_px_S
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k s, -- top_py_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s] -- top_y_S

private def termsX0238 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0238.txt"

/-- The 17 terms printed at X0238 give the contradiction. -/
theorem X0238_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0238, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0238 termsX0238 (by decide +kernel) z hz h

def factorsX0239 : List Expr := [
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 10 false, -- DX_PR
  separationFactor .narrow 0 8 10 false, -- DX_QR
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 13, -- L13
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 17, -- L17
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 19, -- L19
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 20, -- L20
  boxFactor .narrow 21, -- L21
  boxFactor .narrow 22, -- L22
  boxFactor .narrow 23, -- L23
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 26, -- L26
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 2 3 8 6 (24/5), -- Q_BCRP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 7 8 false 1, -- T_AQR-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 1 8 false 1, -- T_BHR-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 1 8 false 1, -- T_CHR-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 8 false 1, -- T_CQR-
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 6 7 8 true 1, -- T_PQR+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s)] -- up_R

private def termsX0239 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0239.txt"

/-- The 138 terms printed at X0239 give the contradiction. -/
theorem X0239_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0239, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0239 termsX0239 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
