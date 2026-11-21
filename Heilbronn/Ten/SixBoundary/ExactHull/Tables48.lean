module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0673 : List Expr := [
  triangleFactor .narrow 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .narrow 4 5 7 true 3, -- C_EFQ_1
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 13, -- L13
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 17, -- L17
  boxFactor .narrow 18, -- L18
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
  quadFactor .narrow 2 3 4 5 8, -- Q_BCEF_2
  quadFactor .narrow 4 5 1 9 (24/5), -- Q_EFHS_1
  coordinate .narrow 5 * coordinate .narrow 2 - coordinate .narrow 0 * coordinate .narrow 1 - k (8*s), -- Qlow
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 4 5 true 1, -- T_AEF+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 5 1 true 1, -- T_BFH+
  triangleFactor .narrow 2 5 7 false 1, -- T_BFQ-
  triangleFactor .narrow 2 5 9 false 1, -- T_BFS-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 3 4 5 true 1, -- T_CEF+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 9 false 1, -- T_CQS-
  triangleFactor .narrow 4 5 9 true 1, -- T_EFS+
  triangleFactor .narrow 4 6 9 true 1, -- T_EPS+
  triangleFactor .narrow 4 7 9 false 1, -- T_EQS-
  triangleFactor .narrow 5 7 9 true 1, -- T_FQS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0673 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0673.txt"

/-- The 130 terms printed at N0673 give the contradiction. -/
theorem N0673_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0673, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0673 termsN0673 (by decide +kernel) z hz h

def factorsN0674 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 2 3 9 true 3, -- C_BCS_1
  triangleFactor .narrow 5 1 7 true (149/20), -- C_FHQ_2
  triangleFactor .narrow 5 7 8 false 3, -- C_FQR_1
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
  quadFactor .narrow 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .narrow 0 3 4 8 8, -- Q_ACER_2
  quadFactor .narrow 3 5 1 7 8, -- Q_CFHQ_2
  quadFactor .narrow 4 5 1 9 (24/5), -- Q_EFHS_1
  quadFactor .narrow 5 1 6 7 8, -- Q_FHPQ_2
  1 - (coordinate .narrow 5 - coordinate .narrow 3) * (coordinate .narrow 2 - coordinate .narrow 4) - k (8*s), -- Qup
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 4 true 1, -- T_ABE+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 4 5 true 1, -- T_AEF+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 8 9 false 1, -- T_ARS-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 8 false 1, -- T_BHR-
  triangleFactor .narrow 2 6 8 false 1, -- T_BPR-
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 2 8 9 false 1, -- T_BRS-
  triangleFactor .narrow 3 5 9 true 1, -- T_CFS+
  triangleFactor .narrow 3 1 9 false 1, -- T_CHS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 8 false 1, -- T_CQR-
  triangleFactor .narrow 3 7 9 false 1, -- T_CQS-
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 4 5 8 true 1, -- T_EFR+
  triangleFactor .narrow 4 1 9 true 1, -- T_EHS+
  triangleFactor .narrow 4 6 9 true 1, -- T_EPS+
  triangleFactor .narrow 4 7 9 false 1, -- T_EQS-
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 6 8 false 1, -- T_FPR-
  triangleFactor .narrow 5 7 9 false 1, -- T_FQS-
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 1 7 8 true 1, -- T_HQR+
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  triangleFactor .narrow 6 7 9 true 1, -- T_PQS+
  triangleFactor .narrow 7 8 9 false 1, -- T_QRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0674 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0674.txt"

/-- The 300 terms printed at N0674 give the contradiction. -/
theorem N0674_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0674, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0674 termsN0674 (by decide +kernel) z hz h

def factorsN0675 : List Expr := [
  triangleFactor .narrow 0 4 1 true 3, -- C_AEH_1
  triangleFactor .narrow 2 3 8 true 3, -- C_BCR_1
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
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 9 (24/5), -- Q_ABCS_1
  quadFactor .narrow 2 3 8 6 (24/5), -- Q_BCRP_1
  quadFactor .narrow 4 5 1 9 (24/5), -- Q_EFHS_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 4 7 false 1, -- T_AEQ-
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 7 8 true 1, -- T_AQR+
  triangleFactor .narrow 0 7 9 true 1, -- T_AQS+
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 6 8 false 1, -- T_BPR-
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 false 1, -- T_BQS-
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 1 7 true 1, -- T_CHQ+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 4 7 9 true 1, -- T_EQS+
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  triangleFactor .narrow 6 7 8 true 1, -- T_PQR+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0675 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0675.txt"

/-- The 164 terms printed at N0675 give the contradiction. -/
theorem N0675_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0675, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0675 termsN0675 (by decide +kernel) z hz h

def factorsN0676 : List Expr := [
  triangleFactor .narrow 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .narrow 2 4 6 true (149/20), -- C_BEP_2
  triangleFactor .narrow 4 5 7 true 3, -- C_EFQ_1
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 9, -- L9
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 5 1 true 1, -- T_BFH+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 1 6 7 true 1, -- T_HPQ+
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1] -- fb

private def termsN0676 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0676.txt"

/-- The 25 terms printed at N0676 give the contradiction. -/
theorem N0676_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0676, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0676 termsN0676 (by decide +kernel) z hz h

def factorsN0678 : List Expr := [
  triangleFactor .narrow 0 1 8 false 3, -- C_AHR_1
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
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 3 8 6 (24/5), -- Q_ACRP_1
  quadFactor .narrow 0 3 9 6 (24/5), -- Q_ACSP_1
  quadFactor .narrow 2 3 9 6 (24/5), -- Q_BCSP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 3 6 true 1, -- T_ACP+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 7 false 1, -- T_APQ-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 7 9 false 1, -- T_AQS-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 9 true 1, -- T_BCS+
  triangleFactor .narrow 2 4 5 true 1, -- T_BEF+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 1 8 false 1, -- T_CHR-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 5 7 9 true 1, -- T_FQS+
  triangleFactor .narrow 1 6 8 true 1, -- T_HPR+
  triangleFactor .narrow 7 8 9 false 1, -- T_QRS-
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0678 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0678.txt"

/-- The 112 terms printed at N0678 give the contradiction. -/
theorem N0678_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0678, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0678 termsN0678 (by decide +kernel) z hz h

def factorsN0681 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 2 6 8 false 3, -- C_BPR_1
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
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 8 6 (24/5), -- Q_ABRP_1
  quadFactor .weakMixed 2 5 8 6 (24/5), -- Q_BFRP_1
  quadFactor .weakMixed 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .weakMixed 3 4 6 7 (24/5), -- Q_CEPQ_1
  spreadFactor .weakMixed 0 2 8 1 6 7 false true, -- S_ABRH_PQ_0+
  spreadFactor .weakMixed 0 2 8 1 6 7 true true, -- S_ABRH_PQ_1+
  spreadFactor .weakMixed 0 2 8 1 6 7 true false, -- S_ABRH_PQ_1-
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 5 8 true 1, -- T_AFR+
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 5 7 true 1, -- T_BFQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 8 false 1, -- T_FPR-
  triangleFactor .weakMixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .weakMixed 1 6 8 true 1, -- T_HPR+
  triangleFactor .weakMixed 1 7 8 true 1, -- T_HQR+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s)] -- up_R

private def termsN0681 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0681.txt"

/-- The 162 terms printed at N0681 give the contradiction. -/
theorem N0681_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0681, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0681 termsN0681 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
