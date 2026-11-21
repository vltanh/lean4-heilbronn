module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0628 : List Expr := [
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  triangleFactor .weakMixed 4 5 6 true (149/20), -- C_EFP_2
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 13, -- L13
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 15, -- L15
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  triangleFactor .weakMixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .weakMixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .weakMixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .weakMixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .weakMixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .weakMixed 2 6 7 false 1, -- T_BPQ-
  triangleFactor .weakMixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .weakMixed 3 6 7 true 1, -- T_CPQ+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7] -- low_P

private def termsN0628 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0628.txt"

/-- The 65 terms printed at N0628 give the contradiction. -/
theorem N0628_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0628, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0628 termsN0628 (by decide +kernel) z hz h

def factorsN0631 : List Expr := [
  triangleFactor .narrow 2 3 8 true (149/20)] -- C_BCR_2

private def termsN0631 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0631.txt"

/-- The 1 terms printed at N0631 give the contradiction. -/
theorem N0631_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0631, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0631 termsN0631 (by decide +kernel) z hz h

def factorsN0632 : List Expr := [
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
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 2 3 8 1 8, -- Q_BCRH_2
  quadFactor .narrow 2 3 8 7 (24/5), -- Q_BCRQ_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  spreadFactor .narrow 0 2 8 1 6 7 false true, -- S_ABRH_PQ_0+
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 7 false 1, -- T_APQ-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 5 7 true 1, -- T_BFQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 7 8 false 1, -- T_BQR-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 6 8 false 1, -- T_FPR-
  triangleFactor .narrow 5 7 8 false 1, -- T_FQR-
  triangleFactor .narrow 1 6 7 true 1, -- T_HPQ+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s)] -- up_R

private def termsN0632 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0632.txt"

/-- The 118 terms printed at N0632 give the contradiction. -/
theorem N0632_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0632, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0632 termsN0632 (by decide +kernel) z hz h

def factorsN0634 : List Expr := [
  triangleFactor .narrow 0 4 1 true 3, -- C_AEH_1
  triangleFactor .narrow 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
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
  quadFactor .narrow 4 5 1 6 8, -- Q_EFHP_2
  quadFactor .narrow 4 5 8 6 (24/5), -- Q_EFRP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 2 9 true 1, -- T_ABS+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 3 8 true 1, -- T_ACR+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 4 9 true 1, -- T_BES+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 3 4 5 true 1, -- T_CEF+
  triangleFactor .narrow 3 4 6 true 1, -- T_CEP+
  triangleFactor .narrow 3 4 7 true 1, -- T_CEQ+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 5 8 true 1, -- T_CFR+
  triangleFactor .narrow 3 1 9 false 1, -- T_CHS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 7 9 false 1, -- T_CQS-
  triangleFactor .narrow 3 8 9 true 1, -- T_CRS+
  triangleFactor .narrow 4 6 9 false 1, -- T_EPS-
  triangleFactor .narrow 4 7 9 false 1, -- T_EQS-
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 6 8 false 1, -- T_FPR-
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 7 8 9 false 1, -- T_QRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 8 - coordinate .narrow 9, -- low_Q
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0634 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0634.txt"

/-- The 302 terms printed at N0634 give the contradiction. -/
theorem N0634_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0634, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0634 termsN0634 (by decide +kernel) z hz h

def factorsN0636 : List Expr := [
  triangleFactor .narrow 3 4 5 true (149/20), -- C_CEF_2
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  triangleFactor .narrow 4 5 1 true 1, -- T_EFH+
  coordinate .narrow 5 * coordinate .narrow 2 - k (Box.rho .narrow), -- Vlow
  coordinate .narrow 2 - coordinate .narrow 4] -- cf

private def termsN0636 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0636.txt"

/-- The 6 terms printed at N0636 give the contradiction. -/
theorem N0636_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0636, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0636 termsN0636 (by decide +kernel) z hz h

def factorsN0639 : List Expr := [
  triangleFactor .weakMixed 0 3 6 true 3, -- C_ACP_1
  triangleFactor .weakMixed 2 3 6 true 3, -- C_BCP_1
  boxFactor .weakMixed 0, -- L0
  boxFactor .weakMixed 1, -- L1
  boxFactor .weakMixed 11, -- L11
  boxFactor .weakMixed 12, -- L12
  boxFactor .weakMixed 14, -- L14
  boxFactor .weakMixed 2, -- L2
  boxFactor .weakMixed 3, -- L3
  boxFactor .weakMixed 4, -- L4
  boxFactor .weakMixed 5, -- L5
  boxFactor .weakMixed 7, -- L7
  boxFactor .weakMixed 8, -- L8
  boxFactor .weakMixed 9, -- L9
  coordinate .weakMixed 1 - coordinate .weakMixed 6 - k (2*s), -- Px
  quadFactor .weakMixed 0 2 3 6 (24/5), -- Q_ABCP_1
  triangleFactor .weakMixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .weakMixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .weakMixed 0 5 6 false 1, -- T_AFP-
  triangleFactor .weakMixed 2 1 6 true 1, -- T_BHP+
  coordinate .weakMixed 2 - coordinate .weakMixed 4, -- cf
  coordinate .weakMixed 3 - coordinate .weakMixed 0, -- ea
  coordinate .weakMixed 4 - coordinate .weakMixed 1, -- fb
  k ((1-s) / Box.rho .weakMixed) - coordinate .weakMixed 6 - coordinate .weakMixed 7] -- low_P

private def termsN0639 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0639.txt"

/-- The 33 terms printed at N0639 give the contradiction. -/
theorem N0639_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0639, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0639 termsN0639 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
