module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0250 : List Expr := [
  triangleFactor .narrow 0 4 1 true 3, -- C_AEH_1
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 3 4 1 true 3, -- C_CEH_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 10 false, -- DX_PR
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  separationFactor .narrow 1 9 11 false, -- DY_QR
  separationFactor .narrow 1 9 13 false, -- DY_QS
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
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 4 9 true 1, -- T_BES+
  triangleFactor .narrow 2 5 7 false 1, -- T_BFQ-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 1 8 false 1, -- T_CHR-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 9 false 1, -- T_CQS-
  triangleFactor .narrow 4 5 1 true 1, -- T_EFH+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 4 6 8 true 1, -- T_EPR+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  triangleFactor .narrow 5 6 8 true 1, -- T_FPR+
  triangleFactor .narrow 5 6 9 true 1, -- T_FPS+
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 7 8 9 false 1, -- T_QRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k s, -- top_py_S
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0250 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0250.txt"

/-- The 302 terms printed at X0250 give the contradiction. -/
theorem X0250_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0250, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0250 termsX0250 (by decide +kernel) z hz h

def factorsX0251 : List Expr := [
  triangleFactor .narrow 2 4 6 true (149/20), -- C_BEP_2
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 25, -- L25
  boxFactor .narrow 27, -- L27
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  (1 - coordinate .narrow 4) * (coordinate .narrow 13 - coordinate .narrow 3) - k s, -- top_py_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s] -- top_y_S

private def termsX0251 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0251.txt"

/-- The 26 terms printed at X0251 give the contradiction. -/
theorem X0251_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0251, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0251 termsX0251 (by decide +kernel) z hz h

def factorsX0254 : List Expr := [
  triangleFactor .narrow 0 4 1 true 3, -- C_AEH_1
  triangleFactor .narrow 2 3 5 true 3, -- C_BCF_1
  triangleFactor .narrow 4 6 9 false 3, -- C_EPS_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 10 false, -- DX_PR
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  separationFactor .narrow 1 9 11 false, -- DY_QR
  separationFactor .narrow 1 9 13 false, -- DY_QS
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
  coordinate .narrow 1 * (coordinate .narrow 5 - coordinate .narrow 7) - k (2*s), -- Py
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 2 3 4 9 (24/5), -- Q_BCES_1
  quadFactor .narrow 2 3 8 6 (24/5), -- Q_BCRP_1
  quadFactor .narrow 2 3 9 6 8, -- Q_BCSP_2
  quadFactor .narrow 5 1 7 9 (24/5), -- Q_FHQS_1
  1 - (coordinate .narrow 5 - coordinate .narrow 3) * (coordinate .narrow 2 - coordinate .narrow 4) - k ((24/5)*s), -- Qup
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 2 8 true 1, -- T_ABR+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 6 9 false 1, -- T_APS-
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 3 9 true 1, -- T_BCS+
  triangleFactor .narrow 2 5 7 false 1, -- T_BFQ-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 3 4 7 true 1, -- T_CEQ+
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 1 8 false 1, -- T_CHR-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 4 8 9 false 1, -- T_ERS-
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 6 8 9 true 1, -- T_PRS+
  triangleFactor .narrow 7 8 9 false 1, -- T_QRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  (1 - coordinate .narrow 3) * (coordinate .narrow 12 - coordinate .narrow 4) - k s, -- top_px_S
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0254 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0254.txt"

/-- The 312 terms printed at X0254 give the contradiction. -/
theorem X0254_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0254, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0254 termsX0254 (by decide +kernel) z hz h

def factorsX0255 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 2 6 9 false (149/20), -- C_BPS_2
  separationFactor .narrow 0 6 12 false, -- DX_PS
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 13, -- L13
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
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
  coordinate .narrow 1 * (coordinate .narrow 5 - coordinate .narrow 7) - k (2*s), -- Py
  quadFactor .narrow 2 4 5 6 8, -- Q_BEFP_2
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 4 9 true 1, -- T_BES+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  triangleFactor .narrow 5 6 9 true 1, -- T_FPS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 13 - coordinate .narrow 3 - k s] -- top_y_S

private def termsX0255 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0255.txt"

/-- The 58 terms printed at X0255 give the contradiction. -/
theorem X0255_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0255, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0255 termsX0255 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
