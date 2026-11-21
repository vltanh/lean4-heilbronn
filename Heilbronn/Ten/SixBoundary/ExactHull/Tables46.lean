module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0653 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 2 3 5 true 3, -- C_BCF_1
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 3 4 8 true 3, -- C_CER_1
  triangleFactor .weakMixed 5 1 9 true 3, -- C_FHS_1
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
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 4 5 1 8, -- Q_AEFH_2
  quadFactor .weakMixed 0 8 5 1 (24/5), -- Q_ARFH_1
  quadFactor .weakMixed 2 3 4 5 (1000/91), -- Q_BCEF_3
  quadFactor .weakMixed 2 3 4 8 8, -- Q_BCER_2
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 4 6 7 (24/5), -- Q_CEPQ_1
  quadFactor .weakMixed 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 5 9 false 1, -- T_AFS-
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 6 8 false 1, -- T_APR-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 5 7 false 1, -- T_BFQ-
  triangleFactor .weakMixed 2 5 8 false 1, -- T_BFR-
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .weakMixed 2 8 9 false 1, -- T_BRS-
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 6 9 true 1, -- T_EPS+
  triangleFactor .weakMixed 5 1 6 true 1, -- T_FHP+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 7 9 true 1, -- T_PQS+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0653 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0653.txt"

/-- The 282 terms printed at N0653 give the contradiction. -/
theorem N0653_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0653, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0653 termsN0653 (by decide +kernel) z hz h

def factorsN0655 : List Expr := [
  triangleFactor .narrow 2 3 4 true (149/20)] -- C_BCE_2

private def termsN0655 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0655.txt"

/-- The 1 terms printed at N0655 give the contradiction. -/
theorem N0655_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0655, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0655 termsN0655 (by decide +kernel) z hz h

def factorsN0656 : List Expr := [
  triangleFactor .narrow 0 1 8 false 3, -- C_AHR_1
  triangleFactor .narrow 2 3 5 true 3, -- C_BCF_1
  triangleFactor .narrow 2 3 9 true 3, -- C_BCS_1
  triangleFactor .narrow 5 1 9 true 3, -- C_FHS_1
  triangleFactor .narrow 5 6 9 true 3, -- C_FPS_1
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
  quadFactor .narrow 0 2 3 9 (24/5), -- Q_ABCS_1
  quadFactor .narrow 2 3 4 5 8, -- Q_BCEF_2
  quadFactor .narrow 2 7 5 6 (24/5), -- Q_BQFP_1
  quadFactor .narrow 2 9 5 6 (24/5), -- Q_BSFP_1
  quadFactor .narrow 4 5 1 9 (24/5), -- Q_EFHS_1
  quadFactor .narrow 4 5 6 9 (24/5), -- Q_EFPS_1
  quadFactor .narrow 4 5 8 7 (24/5), -- Q_EFRQ_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 8 9 false 1, -- T_ARS-
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 5 7 false 1, -- T_BFQ-
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 6 8 false 1, -- T_BPR-
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 true 1, -- T_BQS+
  triangleFactor .narrow 3 4 7 true 1, -- T_CEQ+
  triangleFactor .narrow 3 1 9 false 1, -- T_CHS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 8 false 1, -- T_CQR-
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 4 6 9 true 1, -- T_EPS+
  triangleFactor .narrow 4 7 9 false 1, -- T_EQS-
  triangleFactor .narrow 5 6 8 true 1, -- T_FPR+
  triangleFactor .narrow 5 7 8 false 1, -- T_FQR-
  triangleFactor .narrow 5 7 9 true 1, -- T_FQS+
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0656 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0656.txt"

/-- The 187 terms printed at N0656 give the contradiction. -/
theorem N0656_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0656, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0656 termsN0656 (by decide +kernel) z hz h

def factorsN0657 : List Expr := [
  triangleFactor .narrow 5 6 7 true (149/20), -- C_FPQ_2
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 17, -- L17
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9] -- low_Q

private def termsN0657 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0657.txt"

/-- The 11 terms printed at N0657 give the contradiction. -/
theorem N0657_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0657, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0657 termsN0657 (by decide +kernel) z hz h

def factorsN0658 : List Expr := [
  triangleFactor .narrow 0 2 9 true 3, -- C_ABS_1
  triangleFactor .narrow 0 1 8 false 3, -- C_AHR_1
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 2 3 8 true 3, -- C_BCR_1
  triangleFactor .narrow 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .narrow 4 5 6 true 3, -- C_EFP_1
  triangleFactor .narrow 5 1 9 true 3, -- C_FHS_1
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
  quadFactor .narrow 0 7 5 1 8, -- Q_AQFH_2
  quadFactor .narrow 2 3 4 8 8, -- Q_BCER_2
  quadFactor .narrow 2 3 9 8 (24/5), -- Q_BCSR_1
  quadFactor .narrow 3 4 5 8 (24/5), -- Q_CEFR_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 7 false 1, -- T_APQ-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 0 7 9 true 1, -- T_AQS+
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 8 true 1, -- T_BQR+
  triangleFactor .narrow 2 7 9 false 1, -- T_BQS-
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 9 false 1, -- T_CQS-
  triangleFactor .narrow 4 5 1 true 1, -- T_EFH+
  triangleFactor .narrow 4 5 8 true 1, -- T_EFR+
  triangleFactor .narrow 4 6 7 true 1, -- T_EPQ+
  triangleFactor .narrow 4 6 8 false 1, -- T_EPR-
  triangleFactor .narrow 4 6 9 true 1, -- T_EPS+
  triangleFactor .narrow 4 7 9 true 1, -- T_EQS+
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 6 8 true 1, -- T_FPR+
  triangleFactor .narrow 5 7 8 false 1, -- T_FQR-
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  triangleFactor .narrow 7 8 9 false 1, -- T_QRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0658 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0658.txt"

/-- The 264 terms printed at N0658 give the contradiction. -/
theorem N0658_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0658, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0658 termsN0658 (by decide +kernel) z hz h

def factorsN0659 : List Expr := [
  triangleFactor .narrow 2 4 6 true (149/20), -- C_BEP_2
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 9, -- L9
  quadFactor .narrow 2 4 5 6 (1000/91), -- Q_BEFP_3
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  coordinate .narrow 4 - coordinate .narrow 1] -- fb

private def termsN0659 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0659.txt"

/-- The 9 terms printed at N0659 give the contradiction. -/
theorem N0659_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0659, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0659 termsN0659 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
