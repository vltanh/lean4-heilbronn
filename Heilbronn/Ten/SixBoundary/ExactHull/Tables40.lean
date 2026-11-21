module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0570 : List Expr := [
  triangleFactor .weakMixed 4 6 7 true (149/20), -- C_EPQ_2
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0570 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0570.txt"

/-- The 12 terms printed at N0570 give the contradiction. -/
theorem N0570_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0570, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0570 termsN0570 (by decide +kernel) z hz h

def factorsN0571 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 2 6 8 false (149/20), -- C_BPR_2
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 21, -- L21
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 4 1 7 8 (24/5), -- Q_EHQR_1
  quadFactor .weakMixed 4 6 7 8 (24/5), -- Q_EPQR_1
  triangleFactor .weakMixed 0 4 8 false 1, -- T_AER-
  triangleFactor .weakMixed 0 1 7 false 1, -- T_AHQ-
  triangleFactor .weakMixed 2 4 6 true 1, -- T_BEP+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 4 6 8 true 1, -- T_EPR+
  triangleFactor .weakMixed 4 7 8 true 1, -- T_EQR+
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s)] -- up_R

private def termsN0571 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0571.txt"

/-- The 25 terms printed at N0571 give the contradiction. -/
theorem N0571_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0571, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0571 termsN0571 (by decide +kernel) z hz h

def factorsN0577 : List Expr := [
  triangleFactor .weakMixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .weakMixed 3 4 7 true (149/20), -- C_CEQ_2
  boxFactor .weakMixed 19, -- L19
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  triangleFactor .weakMixed 0 3 7 true 1, -- T_ACQ+
  triangleFactor .weakMixed 3 1 7 true 1, -- T_CHQ+
  coordinate .weakMixed 5 - coordinate .weakMixed 0] -- ha

private def termsN0577 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0577.txt"

/-- The 6 terms printed at N0577 give the contradiction. -/
theorem N0577_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0577, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0577 termsN0577 (by decide +kernel) z hz h

def factorsN0580 : List Expr := [
  triangleFactor .weakMixed 0 3 6 true 3, -- C_ACP_1
  triangleFactor .weakMixed 0 3 8 true (149/20), -- C_ACR_2
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  coordinate .weakMixed 1 * (coordinate .weakMixed 5 - coordinate .weakMixed 7) - k (2*s), -- Py
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 6 8 1 (24/5), -- Q_APRH_1
  quadFactor .weakMixed 2 3 8 1 8, -- Q_BCRH_2
  quadFactor .weakMixed 5 1 6 8 (24/5), -- Q_FHPR_1
  triangleFactor .weakMixed 0 2 8 true 1, -- T_ABR+
  triangleFactor .weakMixed 0 5 8 false 1, -- T_AFR-
  triangleFactor .weakMixed 0 1 8 false 1, -- T_AHR-
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0, -- ha
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s)] -- up_R

private def termsN0580 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0580.txt"

/-- The 56 terms printed at N0580 give the contradiction. -/
theorem N0580_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0580, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0580 termsN0580 (by decide +kernel) z hz h

def factorsN0581 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 5 1 6 true (149/20), -- C_FHP_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  triangleFactor .weakMixed 2 1 6 true 1] -- T_BHP+

private def termsN0581 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0581.txt"

/-- The 9 terms printed at N0581 give the contradiction. -/
theorem N0581_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0581, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0581 termsN0581 (by decide +kernel) z hz h

def factorsN0582 : List Expr := [
  triangleFactor .weakMixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 4 5 9 true 3, -- C_EFS_1
  boxFactor .weakMixed 0, -- L0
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
  quadFactor .weakMixed 2 4 5 6 (24/5), -- Q_BEFP_1
  quadFactor .weakMixed 5 1 6 8 (24/5), -- Q_FHPR_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 5 true 1, -- T_ABF+
  triangleFactor .weakMixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .weakMixed 0 4 8 true 1, -- T_AER+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 0 1 8 false 1, -- T_AHR-
  triangleFactor .weakMixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .weakMixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .weakMixed 2 4 8 true 1, -- T_BER+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 4 8 true 1, -- T_CER+
  triangleFactor .weakMixed 3 4 9 true 1, -- T_CES+
  triangleFactor .weakMixed 3 1 9 false 1, -- T_CHS-
  triangleFactor .weakMixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .weakMixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .weakMixed 4 6 9 false 1, -- T_EPS-
  triangleFactor .weakMixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .weakMixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .weakMixed 5 8 9 false 1, -- T_FRS-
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

private def termsN0582 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0582.txt"

/-- The 181 terms printed at N0582 give the contradiction. -/
theorem N0582_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0582, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0582 termsN0582 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
