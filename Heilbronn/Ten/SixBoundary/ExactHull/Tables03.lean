module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0038 : List Expr := [
  triangleFactor .central 3 1 8 false 3, -- C_CHR_1
  triangleFactor .central 5 1 6 true (149/20), -- C_FHP_2
  triangleFactor .central 1 6 8 true 3, -- C_HPR_1
  triangleFactor .central 1 7 8 true 3, -- C_HQR_1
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
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 2 3 8 1 (1000/91), -- Q_BCRH_3
  quadFactor .central 2 6 8 1 8, -- Q_BPRH_2
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 1 7 6 8 (24/5), -- Q_HQPR_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 1 8 true 1, -- T_EHR+
  triangleFactor .central 4 1 9 true 1, -- T_EHS+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0038 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0038.txt"

/-- The 349 terms printed at N0038 give the contradiction. -/
theorem N0038_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0038, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0038 termsN0038 (by decide +kernel) z hz h

def factorsN0039 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 2 3 7 true 3, -- C_BCQ_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 8 false (4427/500), -- C_BHR_3
  triangleFactor .central 1 6 8 true 3, -- C_HPR_1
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
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 8 1 (1000/91), -- Q_ABRH_3
  quadFactor .central 0 6 8 1 8, -- Q_APRH_2
  quadFactor .central 2 3 8 1 (1000/91), -- Q_BCRH_3
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 1 7 6 8 (24/5), -- Q_HQPR_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 4 8 false 1, -- T_AER-
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 7 true 1, -- T_BCQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 5 6 true 1, -- T_CFP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0039 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0039.txt"

/-- The 154 terms printed at N0039 give the contradiction. -/
theorem N0039_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0039, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0039 termsN0039 (by decide +kernel) z hz h

def factorsN0042 : List Expr := [
  triangleFactor .central 0 1 8 false (4427/500)] -- C_AHR_3

private def termsN0042 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0042.txt"

/-- The 1 terms printed at N0042 give the contradiction. -/
theorem N0042_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0042, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0042 termsN0042 (by decide +kernel) z hz h

def factorsN0051 : List Expr := [
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 8 10 false, -- DX_QR
  separationFactor .central 0 8 12 false, -- DX_QS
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
  quadFactor .central 0 3 9 7 (24/5), -- Q_ACSQ_1
  quadFactor .central 2 6 8 7 (24/5), -- Q_BPRQ_1
  quadFactor .central 3 4 5 6 8, -- Q_CEFP_2
  quadFactor .central 3 4 9 6 (24/5), -- Q_CESP_1
  quadFactor .central 3 8 7 6 (24/5), -- Q_CRQP_1
  quadFactor .central 4 5 6 8 (24/5), -- Q_EFPR_1
  quadFactor .central 4 7 6 8 (24/5), -- Q_EQPR_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 2 4 8 false 1, -- T_BER-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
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

private def termsN0051 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0051.txt"

/-- The 321 terms printed at N0051 give the contradiction. -/
theorem N0051_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0051, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0051 termsN0051 (by decide +kernel) z hz h

def factorsN0052 : List Expr := [
  triangleFactor .central 0 3 4 true (149/20), -- C_ACE_2
  triangleFactor .central 3 7 8 false 3, -- C_CQR_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 8 10 false, -- DX_QR
  separationFactor .central 0 8 12 false, -- DX_QS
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
  quadFactor .central 3 4 5 6 (24/5), -- Q_CEFP_1
  quadFactor .central 3 4 5 9 (24/5), -- Q_CEFS_1
  quadFactor .central 3 4 9 6 (24/5), -- Q_CESP_1
  quadFactor .central 3 8 1 7 (24/5), -- Q_CRHQ_1
  quadFactor .central 3 8 7 6 (24/5), -- Q_CRQP_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 1 7 false 1, -- T_AHQ-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 8 false 1, -- T_CPR-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 7 9 false 1, -- T_CQS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 7 9 true 1, -- T_EQS+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 6 9 false 1, -- T_FPS-
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0052 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0052.txt"

/-- The 312 terms printed at N0052 give the contradiction. -/
theorem N0052_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0052, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0052 termsN0052 (by decide +kernel) z hz h

def factorsN0053 : List Expr := [
  triangleFactor .central 4 6 7 false (149/20), -- C_EPQ_2
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 17, -- L17
  boxFactor .central 19, -- L19
  boxFactor .central 7, -- L7
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1] -- T_HPQ-

private def termsN0053 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0053.txt"

/-- The 6 terms printed at N0053 give the contradiction. -/
theorem N0053_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0053, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0053 termsN0053 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
