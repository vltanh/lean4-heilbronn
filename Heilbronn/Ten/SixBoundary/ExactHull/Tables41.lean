module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0588 : List Expr := [
  triangleFactor .weakMixed 4 6 7 true (149/20), -- C_EPQ_2
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 16, -- L16
  boxFactor .weakMixed 17, -- L17
  boxFactor .weakMixed 18, -- L18
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 4 6 true 1, -- T_CEP+
  triangleFactor .weakMixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0588 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0588.txt"

/-- The 13 terms printed at N0588 give the contradiction. -/
theorem N0588_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0588, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0588 termsN0588 (by decide +kernel) z hz h

def factorsN0590 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 4 5 6 true 3, -- C_EFP_1
  triangleFactor .narrow 4 5 9 true 3, -- C_EFS_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 0 6 10 false, -- DX_PR
  separationFactor .narrow 0 6 12 false, -- DX_PS
  separationFactor .narrow 1 7 9 true, -- DY_PQ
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
  quadFactor .narrow 2 3 4 6 8, -- Q_BCEP_2
  quadFactor .narrow 2 3 9 6 (24/5), -- Q_BCSP_1
  quadFactor .narrow 4 5 6 7 8, -- Q_EFPQ_2
  quadFactor .narrow 4 5 6 9 (24/5), -- Q_EFPS_1
  1 - (coordinate .narrow 5 - coordinate .narrow 3) * (coordinate .narrow 2 - coordinate .narrow 4) - k (8*s), -- Qup
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 4 8 true 1, -- T_BER+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 6 9 false 1, -- T_BPS-
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 1 9 false 1, -- T_CHS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 4 5 1 true 1, -- T_EFH+
  triangleFactor .narrow 4 5 8 true 1, -- T_EFR+
  triangleFactor .narrow 4 6 8 false 1, -- T_EPR-
  triangleFactor .narrow 4 6 9 true 1, -- T_EPS+
  triangleFactor .narrow 4 7 8 false 1, -- T_EQR-
  triangleFactor .narrow 4 7 9 false 1, -- T_EQS-
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 6 8 true 1, -- T_FPR+
  triangleFactor .narrow 5 8 9 false 1, -- T_FRS-
  triangleFactor .narrow 6 7 9 true 1, -- T_PQS+
  triangleFactor .narrow 6 8 9 false 1, -- T_PRS-
  triangleFactor .narrow 7 8 9 true 1, -- T_QRS+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0590 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0590.txt"

/-- The 306 terms printed at N0590 give the contradiction. -/
theorem N0590_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0590, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0590 termsN0590 (by decide +kernel) z hz h

def factorsN0591 : List Expr := [
  triangleFactor .weakMixed 0 4 1 true 3, -- C_AEH_1
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 4 5 6 true (149/20), -- C_EFP_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 10, -- L10
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 2 1 true 1, -- T_ABH+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 0] -- ha

private def termsN0591 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0591.txt"

/-- The 65 terms printed at N0591 give the contradiction. -/
theorem N0591_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0591, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0591 termsN0591 (by decide +kernel) z hz h

def factorsN0594 : List Expr := [
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 20, -- L20
  boxFactor .weakMixed 22, -- L22
  boxFactor .weakMixed 23, -- L23
  boxFactor .weakMixed 5, -- L5
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .weakMixed 0 2 3 8 (1000/91), -- Q_ABCR_3
  quadFactor .weakMixed 2 3 8 6 8, -- Q_BCRP_2
  triangleFactor .weakMixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .weakMixed 0 6 8 true 1, -- T_APR+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 8 false 1, -- T_BPR-
  triangleFactor .weakMixed 5 6 8 true 1, -- T_FPR+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 10 + coordinate .weakMixed 11 - k (Box.rho .weakMixed + s)] -- up_R

private def termsN0594 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0594.txt"

/-- The 25 terms printed at N0594 give the contradiction. -/
theorem N0594_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0594, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0594 termsN0594 (by decide +kernel) z hz h

def factorsN0597 : List Expr := [
  triangleFactor .weakMixed 2 3 8 true (149/20)] -- C_BCR_2

private def termsN0597 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0597.txt"

/-- The 1 terms printed at N0597 give the contradiction. -/
theorem N0597_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0597, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0597 termsN0597 (by decide +kernel) z hz h

def factorsN0599 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 2 4 6 true (149/20), -- C_BEP_2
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
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 6, -- L6
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  coordinate .weakMixed 1 * (coordinate .weakMixed 5 - coordinate .weakMixed 7) - k (2*s), -- Py
  quadFactor .weakMixed 2 4 5 6 8, -- Q_BEFP_2
  quadFactor .weakMixed 3 4 5 7 8, -- Q_CEFQ_2
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 5 7 false 1, -- T_AFQ-
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 1 7 false 1, -- T_BHQ-
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  triangleFactor .weakMixed 4 5 1 true 1, -- T_EFH+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  coordinate .weakMixed 5 - coordinate .weakMixed 3, -- he
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7, -- low_P
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 8 - coordinate .weakMixed 9] -- low_Q

private def termsN0599 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0599.txt"

/-- The 95 terms printed at N0599 give the contradiction. -/
theorem N0599_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0599, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0599 termsN0599 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
