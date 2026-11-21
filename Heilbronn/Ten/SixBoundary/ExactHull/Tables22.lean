module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0332 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 7 8 false (149/20), -- C_CQR_2
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 9, -- L9
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0332 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0332.txt"

/-- The 42 terms printed at N0332 give the contradiction. -/
theorem N0332_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0332, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0332 termsN0332 (by decide +kernel) z hz h

def factorsN0333 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 7 8 false (149/20), -- C_CQR_2
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 2 5 1 true 1, -- T_BFH+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0333 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0333.txt"

/-- The 60 terms printed at N0333 give the contradiction. -/
theorem N0333_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0333, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0333 termsN0333 (by decide +kernel) z hz h

def factorsN0337 : List Expr := [
  triangleFactor .central 0 1 9 false (149/20), -- C_AHS_2
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 3 4 7 true (149/20), -- C_CEQ_2
  triangleFactor .central 3 5 7 true (149/20), -- C_CFQ_2
  triangleFactor .central 3 7 8 false (149/20), -- C_CQR_2
  triangleFactor .central 4 7 9 true 3, -- C_EQS_1
  triangleFactor .central 5 7 9 true 3, -- C_FQS_1
  triangleFactor .central 1 7 9 true 3, -- C_HQS_1
  triangleFactor .central 7 8 9 false 3, -- C_QRS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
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
  quadFactor .central 5 1 7 9 8, -- Q_FHQS_2
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 7 9 false 1, -- T_AQS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0337 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0337.txt"

/-- The 105 terms printed at N0337 give the contradiction. -/
theorem N0337_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0337, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0337 termsN0337 (by decide +kernel) z hz h

def factorsN0340 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 5 1 6 true (149/20), -- C_FHP_2
  triangleFactor .central 5 1 7 true (149/20), -- C_FHQ_2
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
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 3 5 8 7 (24/5), -- Q_CFRQ_1
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 3 8 1 7 8, -- Q_CRHQ_2
  quadFactor .central 3 9 1 7 (24/5), -- Q_CSHQ_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 1 6 false 1, -- T_AHP-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 7 9 false 1, -- T_FQS-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0340 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0340.txt"

/-- The 119 terms printed at N0340 give the contradiction. -/
theorem N0340_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0340, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0340 termsN0340 (by decide +kernel) z hz h

def factorsN0341 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 7 8 false (149/20), -- C_CQR_2
  triangleFactor .central 5 1 6 true (149/20), -- C_FHP_2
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
  boxFactor .central 26, -- L26
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 1 6 false 1, -- T_BHP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 5 7 true 1, -- T_CFQ+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 6 9 false 1, -- T_FPS-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0341 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0341.txt"

/-- The 102 terms printed at N0341 give the contradiction. -/
theorem N0341_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0341, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0341 termsN0341 (by decide +kernel) z hz h

def factorsN0342 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 7 8 false (149/20), -- C_CQR_2
  triangleFactor .central 3 7 9 false 3, -- C_CQS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 16, -- L16
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 3 5 1 7 (1000/91), -- Q_CFHQ_3
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 1 true 1, -- T_BCH+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 3 5 9 true 1, -- T_CFS+
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0342 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0342.txt"

/-- The 78 terms printed at N0342 give the contradiction. -/
theorem N0342_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0342, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0342 termsN0342 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
