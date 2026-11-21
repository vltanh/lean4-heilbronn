module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0683 : List Expr := [
  triangleFactor .narrow 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .narrow 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 3 4 8 true 3, -- C_CER_1
  triangleFactor .narrow 5 1 9 true 3, -- C_FHS_1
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
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 0 4 5 8 (24/5), -- Q_AEFR_1
  quadFactor .narrow 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .narrow 4 5 1 6 8, -- Q_EFHP_2
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 4 9 true 1, -- T_AES+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 6 8 false 1, -- T_APR-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 4 9 true 1, -- T_BES+
  triangleFactor .narrow 2 5 8 true 1, -- T_BFR+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 3 4 5 true 1, -- T_CEF+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 8 9 false 1, -- T_CRS-
  triangleFactor .narrow 4 5 9 true 1, -- T_EFS+
  triangleFactor .narrow 4 6 9 false 1, -- T_EPS-
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 6 9 true 1, -- T_FPS+
  triangleFactor .narrow 5 8 9 true 1, -- T_FRS+
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  triangleFactor .narrow 6 8 9 false 1, -- T_PRS-
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsN0683 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0683.txt"

/-- The 215 terms printed at N0683 give the contradiction. -/
theorem N0683_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0683, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0683 termsN0683 (by decide +kernel) z hz h

def factorsN0685 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 4 5 1 true (149/20), -- C_EFH_2
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 3, -- L3
  boxFactor .narrow 4, -- L4
  boxFactor .narrow 5, -- L5
  boxFactor .narrow 6, -- L6
  boxFactor .narrow 7, -- L7
  boxFactor .narrow 8, -- L8
  boxFactor .narrow 9, -- L9
  coordinate .narrow 1 - coordinate .narrow 6 - k (2*s), -- Px
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 2 3 4 6 (24/5), -- Q_BCEP_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 4 5 true 1, -- T_CEF+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3] -- he

private def termsN0685 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0685.txt"

/-- The 47 terms printed at N0685 give the contradiction. -/
theorem N0685_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0685, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0685 termsN0685 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
