module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0556 : List Expr := [
  triangleFactor .narrow 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 3 4 1 true (149/20), -- C_CEH_2
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 10 false, -- DX_PR
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 0 10 12 true, -- DX_RS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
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
  quadFactor .narrow 4 5 6 8 (24/5), -- Q_EFPR_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 2 8 true 1, -- T_ABR+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 9 false 1, -- T_APS-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 1 9 false 1, -- T_CHS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 4 1 9 true 1, -- T_EHS+
  triangleFactor .narrow 4 6 8 true 1, -- T_EPR+
  triangleFactor .narrow 4 6 9 false 1, -- T_EPS-
  triangleFactor .narrow 4 8 9 false 1, -- T_ERS-
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 6 9 true 1, -- T_FPS+
  triangleFactor .narrow 5 7 9 false 1, -- T_FQS-
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  triangleFactor .narrow 6 7 9 true 1, -- T_PQS+
  triangleFactor .narrow 6 8 9 true 1, -- T_PRS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0556 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0556.txt"

/-- The 212 terms printed at N0556 give the contradiction. -/
theorem N0556_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0556, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0556 termsN0556 (by decide +kernel) z hz h

def factorsN0557 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .weakMixed 2 1 9 false 3, -- C_BHS_1
  triangleFactor .weakMixed 2 6 9 false 3, -- C_BPS_1
  triangleFactor .weakMixed 3 4 9 true 3, -- C_CES_1
  triangleFactor .weakMixed 4 5 7 true 3, -- C_EFQ_1
  triangleFactor .weakMixed 4 1 6 true 3, -- C_EHP_1
  triangleFactor .weakMixed 5 7 8 true 3, -- C_FQR_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  coordinate .weakMixed 1 * (coordinate .weakMixed 5 - coordinate .weakMixed 7) - k (2*s), -- Py
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .weakMixed 0 2 8 9 (24/5), -- Q_ABRS_1
  quadFactor .weakMixed 0 2 9 6 (24/5), -- Q_ABSP_1
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 4 1 6 8, -- Q_CEHP_2
  quadFactor .weakMixed 4 5 1 6 (24/5), -- Q_EFHP_1
  quadFactor .weakMixed 4 5 6 8 (24/5), -- Q_EFPR_1
  spreadFactor .weakMixed 0 2 9 1 6 7 false true, -- S_ABSH_PQ_0+
  spreadFactor .weakMixed 0 2 9 1 6 7 true true, -- S_ABSH_PQ_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 9 true 1, -- T_ABS+
  triangleFactor .weakMixed 0 5 7 false 1, -- T_AFQ-
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 3 9 true 1, -- T_BCS+
  triangleFactor .weakMixed 2 4 7 true 1, -- T_BEQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 6 8 false 1, -- T_BPR-
  triangleFactor .weakMixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 7 9 false 1, -- T_EQS-
  triangleFactor .weakMixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .weakMixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .weakMixed 5 7 9 true 1, -- T_FQS+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 1 7 9 true 1, -- T_HQS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  triangleFactor .weakMixed 7 8 9 true 1, -- T_QRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0557 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0557.txt"

/-- The 248 terms printed at N0557 give the contradiction. -/
theorem N0557_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0557, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0557 termsN0557 (by decide +kernel) z hz h

def factorsN0558 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .weakMixed 2 1 8 false (149/20), -- C_BHR_2
  triangleFactor .weakMixed 4 5 6 true 3, -- C_EFP_1
  triangleFactor .weakMixed 4 1 6 true 3, -- C_EHP_1
  triangleFactor .weakMixed 5 6 8 true 3, -- C_FPR_1
  triangleFactor .weakMixed 1 6 8 true 3, -- C_HPR_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 2 4 9 6 (24/5), -- Q_BESP_1
  quadFactor .weakMixed 2 9 1 6 (24/5), -- Q_BSHP_1
  quadFactor .weakMixed 4 5 6 8 (24/5), -- Q_EFPR_1
  quadFactor .weakMixed 4 1 6 8 (24/5), -- Q_EHPR_1
  spreadFactor .weakMixed 0 2 9 1 6 7 false true, -- S_ABSH_PQ_0+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 4 6 true 1, -- T_BEP+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 5 6 9 true 1, -- T_FPS+
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0558 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0558.txt"

/-- The 120 terms printed at N0558 give the contradiction. -/
theorem N0558_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0558, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0558 termsN0558 (by decide +kernel) z hz h

def factorsN0561 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .weakMixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .weakMixed 0 1 9 false 3, -- C_AHS_1
  triangleFactor .weakMixed 3 4 1 true (149/20), -- C_CEH_2
  triangleFactor .weakMixed 3 5 1 true 3, -- C_CFH_1
  triangleFactor .weakMixed 1 6 8 true 3, -- C_HPR_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 24, -- L24
  boxFactor .weakMixed 25, -- L25
  boxFactor .weakMixed 26, -- L26
  boxFactor .weakMixed 27, -- L27
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 9 1 (24/5), -- Q_ABSH_1
  quadFactor .weakMixed 5 1 6 8 (24/5), -- Q_FHPR_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 4 5 true 1, -- T_AEF+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 5 9 true 1, -- T_AFS+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 6 9 false 1, -- T_APS-
  triangleFactor .weakMixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .weakMixed 2 4 9 true 1, -- T_BES+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 5 6 9 false 1, -- T_FPS-
  triangleFactor .weakMixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 true 1, -- T_PRS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0561 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0561.txt"

/-- The 168 terms printed at N0561 give the contradiction. -/
theorem N0561_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0561, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0561 termsN0561 (by decide +kernel) z hz h

def factorsN0568 : List Expr := [
  triangleFactor .weakMixed 2 3 4 true (149/20)] -- C_BCE_2

private def termsN0568 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0568.txt"

/-- The 1 terms printed at N0568 give the contradiction. -/
theorem N0568_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0568, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0568 termsN0568 (by decide +kernel) z hz h

def factorsN0569 : List Expr := [
  triangleFactor .weakMixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .weakMixed 4 6 7 true (149/20), -- C_EPQ_2
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0569 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0569.txt"

/-- The 13 terms printed at N0569 give the contradiction. -/
theorem N0569_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0569, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0569 termsN0569 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
