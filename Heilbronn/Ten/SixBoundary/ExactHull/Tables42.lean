module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0600 : List Expr := [
  triangleFactor .weakMixed 3 4 7 true (149/20), -- C_CEQ_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 1 6 7 true 1] -- T_HPQ+

private def termsN0600 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0600.txt"

/-- The 9 terms printed at N0600 give the contradiction. -/
theorem N0600_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0600, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0600 termsN0600 (by decide +kernel) z hz h

def factorsN0604 : List Expr := [
  triangleFactor .weakMixed 2 3 8 true (149/20)] -- C_BCR_2

private def termsN0604 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0604.txt"

/-- The 1 terms printed at N0604 give the contradiction. -/
theorem N0604_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0604, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0604 termsN0604 (by decide +kernel) z hz h

def factorsN0605 : List Expr := [
  triangleFactor .weakMixed 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 4 5 9 true 3, -- C_EFS_1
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
  quadFactor .weakMixed 0 2 9 1 8, -- Q_ABSH_2
  quadFactor .weakMixed 0 2 9 6 (24/5), -- Q_ABSP_1
  quadFactor .weakMixed 2 3 4 6 8, -- Q_BCEP_2
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 8 1 7 (24/5), -- Q_CRHQ_1
  quadFactor .weakMixed 4 5 1 9 (24/5), -- Q_EFHS_1
  1 - (coordinate .weakMixed 5 - coordinate .weakMixed 3) * (coordinate .weakMixed 2 - coordinate .weakMixed 4) - k (8*s), -- Qup
  spreadFactor .weakMixed 0 2 8 1 6 7 false true, -- S_ABRH_PQ_0+
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 7 true 1, -- T_ABQ+
  triangleFactor .weakMixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .weakMixed 0 5 7 false 1, -- T_AFQ-
  triangleFactor .weakMixed 0 5 8 false 1, -- T_AFR-
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 7 8 true 1, -- T_AQR+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 4 7 true 1, -- T_BEQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 2 7 8 false 1, -- T_BQR-
  triangleFactor .weakMixed 2 7 9 false 1, -- T_BQS-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 3 7 9 false 1, -- T_CQS-
  triangleFactor .weakMixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 6 9 true 1, -- T_EPS+
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .weakMixed 5 6 7 true 1, -- T_FPQ+
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  triangleFactor .weakMixed 5 7 8 true 1, -- T_FQR+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .weakMixed 1 6 8 true 1, -- T_HPR+
  triangleFactor .weakMixed 6 7 9 true 1, -- T_PQS+
  triangleFactor .weakMixed 7 8 9 false 1, -- T_QRS-
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9, -- low_Q
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s), -- up_R
  coordinate .weakMixed 12 + coordinate .weakMixed 13 - k (Box.rho .weakMixed + s)] -- up_S

private def termsN0605 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0605.txt"

/-- The 334 terms printed at N0605 give the contradiction. -/
theorem N0605_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0605, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0605 termsN0605 (by decide +kernel) z hz h

def factorsN0606 : List Expr := [
  triangleFactor .weakMixed 0 3 6 true 3, -- C_ACP_1
  triangleFactor .weakMixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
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
  quadFactor .weakMixed 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .weakMixed 2 3 4 6 8, -- Q_BCEP_2
  quadFactor .weakMixed 2 3 8 6 8, -- Q_BCRP_2
  quadFactor .weakMixed 2 4 5 6 8, -- Q_BEFP_2
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .weakMixed 3 4 6 7 (24/5), -- Q_CEPQ_1
  quadFactor .weakMixed 3 4 8 7 (24/5), -- Q_CERQ_1
  quadFactor .weakMixed 3 8 6 7 (24/5), -- Q_CRPQ_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 4 7 true 1, -- T_AEQ+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .weakMixed 0 7 8 false 1, -- T_AQR-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .weakMixed 6 7 8 true 1, -- T_PQR+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0606 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0606.txt"

/-- The 113 terms printed at N0606 give the contradiction. -/
theorem N0606_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0606, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0606 termsN0606 (by decide +kernel) z hz h

def factorsN0607 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .weakMixed 4 5 7 true (149/20), -- C_EFQ_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 7 1 (24/5), -- Q_ABQH_1
  quadFactor .weakMixed 0 4 5 1 (1000/91), -- Q_AEFH_3
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0607 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0607.txt"

/-- The 23 terms printed at N0607 give the contradiction. -/
theorem N0607_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0607, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0607 termsN0607 (by decide +kernel) z hz h

def factorsN0609 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 5 1 6 true (149/20), -- C_FHP_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 5, -- L5
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  coordinate .weakMixed 2 - coordinate .weakMixed 4] -- cf

private def termsN0609 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0609.txt"

/-- The 9 terms printed at N0609 give the contradiction. -/
theorem N0609_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0609, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0609 termsN0609 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
