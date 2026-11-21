module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0284 : List Expr := [
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 4 5 1 true (149/20), -- C_EFH_2
  triangleFactor .central 4 5 8 true 3, -- C_EFR_1
  triangleFactor .central 5 1 6 true (149/20), -- C_FHP_2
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 6 8 1 (24/5), -- Q_APRH_1
  quadFactor .central 0 6 9 1 (24/5), -- Q_APSH_1
  quadFactor .central 5 1 7 6 8, -- Q_FHQP_2
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 1 8 false 1, -- T_EHR-
  triangleFactor .central 4 1 9 false 1, -- T_EHS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 false 1, -- T_FPS-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0284 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0284.txt"

/-- The 269 terms printed at N0284 give the contradiction. -/
theorem N0284_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0284, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0284 termsN0284 (by decide +kernel) z hz h

def factorsN0285 : List Expr := [
  triangleFactor .central 0 2 9 true 3, -- C_ABS_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 4 5 1 true (149/20), -- C_EFH_2
  triangleFactor .central 4 5 8 true 3, -- C_EFR_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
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
  quadFactor .central 0 2 4 9 (24/5), -- Q_ABES_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 6 false 1, -- T_AFP-
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 1 8 false 1, -- T_EHR-
  triangleFactor .central 4 1 9 false 1, -- T_EHS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0285 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0285.txt"

/-- The 119 terms printed at N0285 give the contradiction. -/
theorem N0285_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0285, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0285 termsN0285 (by decide +kernel) z hz h

def factorsN0287 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 0 7 9 false 3, -- C_AQS_1
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 4 5 1 true (149/20), -- C_EFH_2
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
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 9 7 (24/5), -- Q_ABSQ_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 4 6 true 1, -- T_AEP+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 1 9 false 1, -- T_EHS-
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0287 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0287.txt"

/-- The 94 terms printed at N0287 give the contradiction. -/
theorem N0287_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0287, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0287 termsN0287 (by decide +kernel) z hz h

def factorsN0289 : List Expr := [
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 2 4 1 true (149/20), -- C_BEH_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .central 4 5 1 true (149/20), -- C_EFH_2
  triangleFactor .central 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .central 4 5 8 true 3, -- C_EFR_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 3, -- L3
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 4 5 (1000/91), -- Q_ABEF_3
  quadFactor .central 0 2 4 8 (24/5), -- Q_ABER_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 8 1 8, -- Q_ABRH_2
  triangleFactor .central 0 4 8 true 1, -- T_AER+
  triangleFactor .central 0 5 6 false 1, -- T_AFP-
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0289 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0289.txt"

/-- The 51 terms printed at N0289 give the contradiction. -/
theorem N0289_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0289, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0289 termsN0289 (by decide +kernel) z hz h

def factorsN0291 : List Expr := [
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 4 5 1 true (149/20), -- C_EFH_2
  triangleFactor .central 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .central 4 5 8 true 3, -- C_EFR_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 3, -- L3
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 2 4 true 1, -- T_ABE+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 4 6 true 1, -- T_BEP+
  triangleFactor .central 2 4 9 true 1, -- T_BES+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 2 8 9 false 1, -- T_BRS-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 4 5 6 true 1, -- T_EFP+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0291 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0291.txt"

/-- The 63 terms printed at N0291 give the contradiction. -/
theorem N0291_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0291, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0291 termsN0291 (by decide +kernel) z hz h

def factorsN0303 : List Expr := [
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 3 4 6 true 3, -- C_CEP_1
  triangleFactor .central 3 4 7 true (149/20), -- C_CEQ_2
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 1 7 8 true 3, -- C_HQR_1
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
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 3 8 1 7 8, -- Q_CRHQ_2
  spreadFactor .central 3 8 1 7 6 9 true true, -- S_CRHQ_PS_1+
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 5 true 1, -- T_ABF+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0303 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0303.txt"

/-- The 208 terms printed at N0303 give the contradiction. -/
theorem N0303_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0303, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0303 termsN0303 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
