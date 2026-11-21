module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0304 : List Expr := [
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 4 5 6 true 3, -- C_EFP_1
  triangleFactor .central 4 1 6 true (149/20), -- C_EHP_2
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
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 3 4 5 7 8, -- Q_CEFQ_2
  quadFactor .central 4 5 7 6 (24/5), -- Q_EFQP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 5 6 8 true 1, -- T_FPR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsN0304 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0304.txt"

/-- The 115 terms printed at N0304 give the contradiction. -/
theorem N0304_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0304, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0304 termsN0304 (by decide +kernel) z hz h

def factorsN0305 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 7 9 false 3, -- C_CQS_1
  triangleFactor .central 4 1 6 true (149/20), -- C_EHP_2
  triangleFactor .central 5 1 6 true (149/20), -- C_FHP_2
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
  quadFactor .central 0 6 8 1 8, -- Q_APRH_2
  quadFactor .central 2 3 8 1 (1000/91), -- Q_BCRH_3
  quadFactor .central 3 4 1 7 (1000/91), -- Q_CEHQ_3
  quadFactor .central 3 8 1 6 (24/5), -- Q_CRHP_1
  quadFactor .central 3 8 1 7 8, -- Q_CRHQ_2
  quadFactor .central 3 8 9 7 (24/5), -- Q_CRSQ_1
  quadFactor .central 3 9 1 7 (24/5), -- Q_CSHQ_1
  quadFactor .central 1 7 6 8 (24/5), -- Q_HQPR_1
  spreadFactor .central 3 8 1 7 6 9 false true, -- S_CRHQ_PS_0+
  spreadFactor .central 3 8 1 7 6 9 true true, -- S_CRHQ_PS_1+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 6 true 1, -- T_EFP+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 6 8 false 1, -- T_FPR-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  triangleFactor .central 6 8 9 true 1, -- T_PRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0305 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0305.txt"

/-- The 218 terms printed at N0305 give the contradiction. -/
theorem N0305_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0305, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0305 termsN0305 (by decide +kernel) z hz h

def factorsN0306 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 8 true 3, -- C_ACR_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 2 1 8 false (4427/500), -- C_BHR_3
  triangleFactor .central 2 7 8 false 3, -- C_BQR_1
  triangleFactor .central 3 4 7 true (149/20), -- C_CEQ_2
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 1 8 false 3, -- C_CHR_1
  triangleFactor .central 1 6 8 true 3, -- C_HPR_1
  triangleFactor .central 1 7 8 true 3, -- C_HQR_1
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
  quadFactor .central 1 7 6 8 (24/5), -- Q_HQPR_1
  triangleFactor .central 0 2 4 true 1, -- T_ABE+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 4 6 false 1, -- T_AEP-
  triangleFactor .central 0 4 8 false 1, -- T_AER-
  triangleFactor .central 0 5 6 false 1, -- T_AFP-
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 8 true 1, -- T_APR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 3 6 true 1, -- T_BCP+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 8 false 1, -- T_BPR-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 1 7 true 1, -- T_EHQ+
  triangleFactor .central 4 6 8 true 1, -- T_EPR+
  triangleFactor .central 4 7 8 true 1, -- T_EQR+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsN0306 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0306.txt"

/-- The 182 terms printed at N0306 give the contradiction. -/
theorem N0306_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0306, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0306 termsN0306 (by decide +kernel) z hz h

def factorsN0309 : List Expr := [
  triangleFactor .central 0 1 8 false (4427/500)] -- C_AHR_3

private def termsN0309 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0309.txt"

/-- The 1 terms printed at N0309 give the contradiction. -/
theorem N0309_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0309, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0309 termsN0309 (by decide +kernel) z hz h

def factorsN0317 : List Expr := [
  triangleFactor .central 2 1 9 false (149/20), -- C_BHS_2
  triangleFactor .central 3 4 7 true (149/20), -- C_CEQ_2
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 3 7 8 false (149/20), -- C_CQR_2
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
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
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 2 3 7 true 1, -- T_BCQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 7 true 1, -- T_EFQ+
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 7 9 true 1, -- T_PQS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0317 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0317.txt"

/-- The 126 terms printed at N0317 give the contradiction. -/
theorem N0317_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0317, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0317 termsN0317 (by decide +kernel) z hz h

def factorsN0322 : List Expr := [
  triangleFactor .central 3 5 7 true 3, -- C_CFQ_1
  triangleFactor .central 4 5 6 true (149/20), -- C_EFP_2
  triangleFactor .central 4 5 7 true (149/20), -- C_EFQ_2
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
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  spreadFactor .central 3 8 1 7 6 9 true true, -- S_CRHQ_PS_1+
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 3 7 true 1, -- T_ACQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 5 6 false 1, -- T_BFP-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 7 8 9 true 1, -- T_QRS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0322 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0322.txt"

/-- The 68 terms printed at N0322 give the contradiction. -/
theorem N0322_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0322, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0322 termsN0322 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
