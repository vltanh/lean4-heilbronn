module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0184 : List Expr := [
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  boxFactor .central 23, -- L23
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  coordinate .central 5 - coordinate .central 0] -- ha

private def termsN0184 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0184.txt"

/-- The 5 terms printed at N0184 give the contradiction. -/
theorem N0184_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0184, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0184 termsN0184 (by decide +kernel) z hz h

def factorsN0185 : List Expr := [
  triangleFactor .central 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  boxFactor .central 11, -- L11
  boxFactor .central 20, -- L20
  boxFactor .central 23, -- L23
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7] -- L7

private def termsN0185 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0185.txt"

/-- The 6 terms printed at N0185 give the contradiction. -/
theorem N0185_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0185, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0185 termsN0185 (by decide +kernel) z hz h

def factorsN0189 : List Expr := [
  triangleFactor .central 2 3 9 true 3, -- C_BCS_1
  triangleFactor .central 3 4 6 true 3, -- C_CEP_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 1 7 9 false, -- DY_PQ
  separationFactor .central 1 7 11 false, -- DY_PR
  separationFactor .central 1 7 13 false, -- DY_PS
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
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 9 false 1, -- T_AES-
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 2 5 8 false 1, -- T_BFR-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 1 9 true 1, -- T_EHS+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 6 9 true 1, -- T_EPS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0189 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0189.txt"

/-- The 300 terms printed at N0189 give the contradiction. -/
theorem N0189_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0189, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0189 termsN0189 (by decide +kernel) z hz h

def factorsN0190 : List Expr := [
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 2, -- L2
  boxFactor .central 25, -- L25
  boxFactor .central 27, -- L27
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 9, -- L9
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0190 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0190.txt"

/-- The 21 terms printed at N0190 give the contradiction. -/
theorem N0190_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0190, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0190 termsN0190 (by decide +kernel) z hz h

def factorsN0191 : List Expr := [
  triangleFactor .central 0 2 9 true 3, -- C_ABS_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 0 3 9 true 3, -- C_ACS_1
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 2 5 9 false (149/20), -- C_BFS_2
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 8 9 false 3, -- C_BRS_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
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
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 9 4 5 (24/5), -- Q_ASEF_1
  quadFactor .central 2 3 8 1 8, -- Q_BCRH_2
  quadFactor .central 2 6 8 1 (24/5), -- Q_BPRH_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 9 false 1, -- T_AES-
  triangleFactor .central 0 5 9 false 1, -- T_AFS-
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 1 9 true 1, -- T_EHS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0191 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0191.txt"

/-- The 132 terms printed at N0191 give the contradiction. -/
theorem N0191_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0191, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0191 termsN0191 (by decide +kernel) z hz h

def factorsN0193 : List Expr := [
  triangleFactor .central 0 8 9 false 3, -- C_ARS_1
  triangleFactor .central 2 5 9 false (149/20), -- C_BFS_2
  triangleFactor .central 2 8 9 false 3, -- C_BRS_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  triangleFactor .central 5 6 9 true 3, -- C_FPS_1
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
  quadFactor .central 0 2 9 8 (24/5), -- Q_ABSR_1
  quadFactor .central 0 6 8 1 (24/5), -- Q_APRH_1
  quadFactor .central 2 9 5 1 (1000/91), -- Q_BSFH_3
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  quadFactor .central 4 5 1 9 (24/5), -- Q_EFHS_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 false 1, -- T_APS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 false 1, -- T_BPS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 7 true 1, -- T_CHQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0193 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0193.txt"

/-- The 262 terms printed at N0193 give the contradiction. -/
theorem N0193_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0193, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0193 termsN0193 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
