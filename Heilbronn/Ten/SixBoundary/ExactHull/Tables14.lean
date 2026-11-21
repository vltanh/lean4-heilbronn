module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0216 : List Expr := [
  triangleFactor .central 2 3 4 true (149/20), -- C_BCE_2
  triangleFactor .central 4 5 1 true 3, -- C_EFH_1
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 9, -- L9
  coordinate .central 5 - coordinate .central 3] -- he

private def termsN0216 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0216.txt"

/-- The 4 terms printed at N0216 give the contradiction. -/
theorem N0216_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0216, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0216 termsN0216 (by decide +kernel) z hz h

def factorsN0219 : List Expr := [
  triangleFactor .central 2 3 9 true (149/20), -- C_BCS_2
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 2, -- L2
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 5, -- L5
  boxFactor .central 9, -- L9
  coordinate .central 4 - coordinate .central 1] -- fb

private def termsN0219 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0219.txt"

/-- The 9 terms printed at N0219 give the contradiction. -/
theorem N0219_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0219, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0219 termsN0219 (by decide +kernel) z hz h

def factorsN0221 : List Expr := [
  triangleFactor .central 0 2 9 true 3, -- C_ABS_1
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 3 9 true (149/20), -- C_ACS_2
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 4 5 8, -- Q_ABEF_2
  quadFactor .central 0 2 6 9 (24/5), -- Q_ABPS_1
  quadFactor .central 0 2 9 5 (24/5), -- Q_ABSF_1
  quadFactor .central 2 3 4 5 8, -- Q_BCEF_2
  quadFactor .central 2 9 8 1 (24/5), -- Q_BSRH_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 9 true 1, -- T_AQS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 7 true 1, -- T_BEQ+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0221 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0221.txt"

/-- The 146 terms printed at N0221 give the contradiction. -/
theorem N0221_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0221, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0221 termsN0221 (by decide +kernel) z hz h

def factorsN0225 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 5 1 7 true 3, -- C_FHQ_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 8 12 false, -- DX_QS
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 11 false, -- DY_PR
  separationFactor .central 1 7 13 false, -- DY_PS
  separationFactor .central 1 9 11 false, -- DY_QR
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 8 (24/5), -- Q_ABPR_1
  quadFactor .central 0 9 5 1 8, -- Q_ASFH_2
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 4 5 8 6 (24/5), -- Q_EFRP_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 8 true 1, -- T_BQR+
  triangleFactor .central 2 7 9 false 1, -- T_BQS-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 8 true 1, -- T_HPR+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0225 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0225.txt"

/-- The 386 terms printed at N0225 give the contradiction. -/
theorem N0225_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0225, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0225 termsN0225 (by decide +kernel) z hz h

def factorsN0228 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 8 9 false 3, -- C_ARS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 4 6 7 false 3, -- C_EPQ_1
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 3 9 7 (24/5), -- Q_ACSQ_1
  quadFactor .central 0 9 8 1 (24/5), -- Q_ASRH_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 5 true 1, -- T_ABF+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 4 5 true 1, -- T_AEF+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 1 6 false 1, -- T_AHP-
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 7 true 1, -- T_BEQ+
  triangleFactor .central 2 5 7 true 1, -- T_BFQ+
  triangleFactor .central 2 5 8 true 1, -- T_BFR+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0228 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0228.txt"

/-- The 243 terms printed at N0228 give the contradiction. -/
theorem N0228_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0228, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0228 termsN0228 (by decide +kernel) z hz h

def factorsN0229 : List Expr := [
  triangleFactor .central 4 6 7 false (149/20), -- C_EPQ_2
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 16, -- L16
  boxFactor .central 19, -- L19
  boxFactor .central 7, -- L7
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0229 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0229.txt"

/-- The 7 terms printed at N0229 give the contradiction. -/
theorem N0229_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0229, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0229 termsN0229 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
