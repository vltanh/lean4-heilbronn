module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0661 : List Expr := [
  triangleFactor .narrow 0 1 8 false 3, -- C_AHR_1
  triangleFactor .narrow 2 8 9 false 3, -- C_BRS_1
  triangleFactor .narrow 4 5 6 true 3, -- C_EFP_1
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
  quadFactor .narrow 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .narrow 2 3 8 1 (24/5), -- Q_BCRH_1
  quadFactor .narrow 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .narrow 2 3 9 8 (24/5), -- Q_BCSR_1
  quadFactor .narrow 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .narrow 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .narrow 4 5 1 9 (24/5), -- Q_EFHS_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 7 false 1, -- T_APQ-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 7 9 false 1, -- T_AQS-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 9 true 1, -- T_BCS+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 false 1, -- T_BQS-
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 1 8 false 1, -- T_CHR-
  triangleFactor .narrow 3 1 9 false 1, -- T_CHS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 9 false 1, -- T_CQS-
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 5 6 8 true 1, -- T_FPR+
  triangleFactor .narrow 5 7 8 false 1, -- T_FQR-
  triangleFactor .narrow 5 7 9 true 1, -- T_FQS+
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  triangleFactor .narrow 6 7 8 true 1, -- T_PQR+
  triangleFactor .narrow 6 7 9 true 1, -- T_PQS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0661 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0661.txt"

/-- The 148 terms printed at N0661 give the contradiction. -/
theorem N0661_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0661, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0661 termsN0661 (by decide +kernel) z hz h

def factorsN0664 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 3 4 8 true 3, -- C_CER_1
  triangleFactor .weakMixed 5 6 9 true 3, -- C_FPS_1
  triangleFactor .weakMixed 5 7 9 true 3, -- C_FQS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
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
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .weakMixed 0 2 8 6 (24/5), -- Q_ABRP_1
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 4 6 7 (24/5), -- Q_CEPQ_1
  quadFactor .weakMixed 4 5 1 9 (24/5), -- Q_EFHS_1
  quadFactor .weakMixed 4 5 6 7 (24/5), -- Q_EFPQ_1
  spreadFactor .weakMixed 0 2 8 1 6 7 false true, -- S_ABRH_PQ_0+
  spreadFactor .weakMixed 0 2 8 1 6 7 true true, -- S_ABRH_PQ_1+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 5 7 false 1, -- T_AFQ-
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 1 9 true 1, -- T_EHS+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 7 true 1, -- T_FHQ+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0664 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0664.txt"

/-- The 279 terms printed at N0664 give the contradiction. -/
theorem N0664_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0664, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0664 termsN0664 (by decide +kernel) z hz h

def factorsN0665 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 2 4 6 true 3, -- C_BEP_1
  triangleFactor .weakMixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .weakMixed 4 5 6 true 3, -- C_EFP_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 3 4 5 8 (24/5), -- Q_CEFR_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 5 7 true 1, -- T_BFQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7] -- low_P

private def termsN0665 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0665.txt"

/-- The 56 terms printed at N0665 give the contradiction. -/
theorem N0665_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0665, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0665 termsN0665 (by decide +kernel) z hz h

def factorsN0666 : List Expr := [
  triangleFactor .weakMixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .weakMixed 3 4 8 true 3, -- C_CER_1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7] -- L7

private def termsN0666 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0666.txt"

/-- The 7 terms printed at N0666 give the contradiction. -/
theorem N0666_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0666, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0666 termsN0666 (by decide +kernel) z hz h

def factorsN0668 : List Expr := [
  triangleFactor .weakMixed 3 4 8 true 3, -- C_CER_1
  triangleFactor .weakMixed 4 5 6 true (149/20), -- C_EFP_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  triangleFactor .weakMixed 0 4 5 true 1, -- T_AEF+
  triangleFactor .weakMixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s)] -- up_R

private def termsN0668 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0668.txt"

/-- The 25 terms printed at N0668 give the contradiction. -/
theorem N0668_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0668, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0668 termsN0668 (by decide +kernel) z hz h

def factorsN0672 : List Expr := [
  triangleFactor .narrow 2 3 4 true (149/20)] -- C_BCE_2

private def termsN0672 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0672.txt"

/-- The 1 terms printed at N0672 give the contradiction. -/
theorem N0672_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0672, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0672 termsN0672 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
