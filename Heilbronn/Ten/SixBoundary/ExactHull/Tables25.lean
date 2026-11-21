module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0365 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 4 7 true 3, -- C_AEQ_1
  triangleFactor .central 0 4 8 true (149/20), -- C_AER_2
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 0 7 9 false 3, -- C_AQS_1
  triangleFactor .central 2 4 8 true (149/20), -- C_BER_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 2 7 9 false 3, -- C_BQS_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 4 6 8 false 3, -- C_EPR_1
  triangleFactor .central 5 1 6 true 3, -- C_FHP_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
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
  quadFactor .central 0 2 3 8 (24/5), -- Q_ABCR_1
  quadFactor .central 0 2 4 8 8, -- Q_ABER_2
  quadFactor .central 0 2 9 7 (24/5), -- Q_ABSQ_1
  quadFactor .central 0 3 8 1 8, -- Q_ACRH_2
  quadFactor .central 0 6 8 1 (24/5), -- Q_APRH_1
  quadFactor .central 2 3 9 1 8, -- Q_BCSH_2
  quadFactor .central 4 5 1 6 8, -- Q_EFHP_2
  quadFactor .central 4 5 7 6 (24/5), -- Q_EFQP_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 true 1, -- T_AEP+
  triangleFactor .central 0 4 9 true 1, -- T_AES+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 8 true 1, -- T_HPR+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0365 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0365.txt"

/-- The 268 terms printed at N0365 give the contradiction. -/
theorem N0365_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0365, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0365 termsN0365 (by decide +kernel) z hz h

def factorsN0368 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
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
  quadFactor .central 0 2 4 5 8, -- Q_ABEF_2
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 2 4 8 true 1, -- T_BER+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 1 true 1, -- T_CFH+
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0368 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0368.txt"

/-- The 92 terms printed at N0368 give the contradiction. -/
theorem N0368_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0368, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0368 termsN0368 (by decide +kernel) z hz h

def factorsN0371 : List Expr := [
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  boxFactor .central 0, -- L0
  boxFactor .central 11, -- L11
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 23, -- L23
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  triangleFactor .central 0 1 8 false 1, -- T_AHR-
  coordinate .central 3 - coordinate .central 0] -- ea

private def termsN0371 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0371.txt"

/-- The 9 terms printed at N0371 give the contradiction. -/
theorem N0371_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0371, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0371 termsN0371 (by decide +kernel) z hz h

def factorsN0373 : List Expr := [
  triangleFactor .central 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 4 5 1 true (149/20), -- C_EFH_2
  boxFactor .central 0, -- L0
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 9, -- L9
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 4 1 7 true 1, -- T_EHQ+
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0373 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0373.txt"

/-- The 24 terms printed at N0373 give the contradiction. -/
theorem N0373_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0373, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0373 termsN0373 (by decide +kernel) z hz h

def factorsN0374 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 1 7 (24/5), -- Q_CEHQ_1
  1 - (coordinate .central 5 - coordinate .central 3) * (coordinate .central 2 - coordinate .central 4) - k (8*s), -- Qup
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 4 6 7 true 1, -- T_EPQ+
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0374 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0374.txt"

/-- The 107 terms printed at N0374 give the contradiction. -/
theorem N0374_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0374, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0374 termsN0374 (by decide +kernel) z hz h

def factorsN0375 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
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
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 5 6 true 1, -- T_AFP+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 4 6 7 true 1, -- T_EPQ+
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 5 6 7 true 1, -- T_FPQ+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0375 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0375.txt"

/-- The 34 terms printed at N0375 give the contradiction. -/
theorem N0375_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0375, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0375 termsN0375 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
