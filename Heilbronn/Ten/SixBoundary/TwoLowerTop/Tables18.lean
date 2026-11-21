module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_TOP_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0175 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .mixed 3 4 6 true (149/20), -- C_CEP_2
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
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
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 2 4 9 true 1, -- T_BES+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  (1 - coordinate .mixed 3) * (coordinate .mixed 12 - coordinate .mixed 4) - k s, -- top_px_S
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0175 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0175.txt"

/-- The 163 terms printed at X0175 give the contradiction. -/
theorem X0175_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0175, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0175 termsX0175 (by decide +kernel) z hz h

def factorsX0177 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .mixed 2 3 9 true (149/20), -- C_BCS_2
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 5 - coordinate .mixed 0] -- ha

private def termsX0177 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0177.txt"

/-- The 11 terms printed at X0177 give the contradiction. -/
theorem X0177_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0177, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0177 termsX0177 (by decide +kernel) z hz h

def factorsX0179 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .mixed 2 3 9 true (149/20), -- C_BCS_2
  triangleFactor .mixed 2 4 5 true (149/20), -- C_BEF_2
  triangleFactor .mixed 2 4 9 true (149/20), -- C_BES_2
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 0 9 5 1 (24/5), -- Q_ASFH_1
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s] -- top_y_S

private def termsX0179 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0179.txt"

/-- The 26 terms printed at X0179 give the contradiction. -/
theorem X0179_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0179, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0179 termsX0179 (by decide +kernel) z hz h

def factorsX0181 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 6 9 false (149/20), -- C_CPS_2
  triangleFactor .mixed 4 7 9 false 3, -- C_EQS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 6 12 false, -- DX_PS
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
  quadFactor .mixed 0 2 4 9 8, -- Q_ABES_2
  quadFactor .mixed 2 4 9 7 (24/5), -- Q_BESQ_1
  quadFactor .mixed 3 4 9 7 (24/5), -- Q_CESQ_1
  quadFactor .mixed 4 9 5 7 (24/5), -- Q_ESFQ_1
  quadFactor .mixed 4 9 6 7 (24/5), -- Q_ESPQ_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 8 true 1, -- T_AER+
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .mixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .mixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .mixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
  triangleFactor .mixed 6 8 9 true 1, -- T_PRS+
  triangleFactor .mixed 7 8 9 true 1, -- T_QRS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0181 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerTop/X0181.txt"

/-- The 403 terms printed at X0181 give the contradiction. -/
theorem X0181_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0181, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0181 termsX0181 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerTop
