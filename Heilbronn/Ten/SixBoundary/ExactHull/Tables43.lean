module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0612 : List Expr := [
  triangleFactor .weakMixed 5 1 7 true (149/20), -- C_FHQ_2
  triangleFactor .weakMixed 6 7 8 true 3, -- C_PQR_1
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
  quadFactor .weakMixed 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .weakMixed 0 7 8 1 8, -- Q_AQRH_2
  quadFactor .weakMixed 2 7 8 6 (24/5), -- Q_BQRP_1
  quadFactor .weakMixed 3 8 6 7 (24/5), -- Q_CRPQ_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 5 true 1, -- T_ABF+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 2 8 true 1, -- T_ABR+
  triangleFactor .weakMixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 7 9 true 1, -- T_AQS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 4 6 true 1, -- T_BEP+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 7 8 true 1, -- T_BQR+
  triangleFactor .weakMixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 7 8 false 1, -- T_FQR-
  triangleFactor .weakMixed 5 7 9 false 1, -- T_FQS-
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 1 6 8 true 1, -- T_HPR+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 false 1, -- T_PRS-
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

private def termsN0612 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0612.txt"

/-- The 324 terms printed at N0612 give the contradiction. -/
theorem N0612_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0612, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0612 termsN0612 (by decide +kernel) z hz h

def factorsN0618 : List Expr := [
  triangleFactor .weakMixed 0 3 6 true 3, -- C_ACP_1
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 3 8 (1000/91), -- Q_ABCR_3
  quadFactor .weakMixed 2 3 8 1 8, -- Q_BCRH_2
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0] -- ha

private def termsN0618 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0618.txt"

/-- The 29 terms printed at N0618 give the contradiction. -/
theorem N0618_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0618, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0618 termsN0618 (by decide +kernel) z hz h

def factorsN0619 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 3 4 1 true (149/20), -- C_CEH_2
  triangleFactor .weakMixed 3 5 1 true (149/20), -- C_CFH_2
  triangleFactor .weakMixed 3 1 8 false 3, -- C_CHR_1
  triangleFactor .weakMixed 4 6 9 true 3, -- C_EPS_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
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
  quadFactor .weakMixed 2 3 4 6 (1000/91), -- Q_BCEP_3
  quadFactor .weakMixed 2 3 8 6 8, -- Q_BCRP_2
  quadFactor .weakMixed 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .weakMixed 5 1 6 9 (24/5), -- Q_FHPS_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 5 8 true 1, -- T_CFR+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 5 9 true 1, -- T_EFS+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .weakMixed 1 8 9 false 1, -- T_HRS-
  triangleFactor .weakMixed 6 8 9 false 1, -- T_PRS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0619 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0619.txt"

/-- The 204 terms printed at N0619 give the contradiction. -/
theorem N0619_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0619, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0619 termsN0619 (by decide +kernel) z hz h

def factorsN0623 : List Expr := [
  triangleFactor .narrow 2 3 8 true (149/20)] -- C_BCR_2

private def termsN0623 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0623.txt"

/-- The 1 terms printed at N0623 give the contradiction. -/
theorem N0623_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0623, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0623 termsN0623 (by decide +kernel) z hz h

def factorsN0625 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .narrow 4 5 6 true 3, -- C_EFP_1
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 2 3 4 6 8, -- Q_BCEP_2
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 2 4 1 true 1, -- T_BEH+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 4 5 true 1, -- T_CEF+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3] -- he

private def termsN0625 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0625.txt"

/-- The 25 terms printed at N0625 give the contradiction. -/
theorem N0625_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0625, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0625 termsN0625 (by decide +kernel) z hz h

def factorsN0626 : List Expr := [
  triangleFactor .narrow 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .narrow 3 5 7 true (149/20), -- C_CFQ_2
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 16, -- L16
  boxFactor .narrow 18, -- L18
  boxFactor .narrow 19, -- L19
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 9, -- L9
  quadFactor .narrow 0 2 7 1 (24/5), -- Q_ABQH_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1] -- Ratio_hi

private def termsN0626 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0626.txt"

/-- The 7 terms printed at N0626 give the contradiction. -/
theorem N0626_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0626, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0626 termsN0626 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
