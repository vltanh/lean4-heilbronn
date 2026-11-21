module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0043 : List Expr := [
  boxFactor .central 10, -- L10
  triangleFactor .central 5 1 9 false 1, -- T_FHS-
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 12) - k s, -- left_px_S
  coordinate .central 4 - coordinate .central 12 - k s] -- left_x_S

private def termsX0043 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0043.txt"

/-- The manuscript's 3 terms at X0043 give the contradiction. -/
theorem X0043_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0043, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0043 termsX0043 (by decide +kernel) z hz h

def factorsX0042 : List Expr := [
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 12, -- L12
  boxFactor .central 14, -- L14
  boxFactor .central 15, -- L15
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 24, -- L24
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  triangleFactor .central 0 5 6 true 1, -- T_AFP+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 5 1 9 false 1, -- T_FHS-
  triangleFactor .central 5 6 7 true 1, -- T_FPQ+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 9 true 1, -- T_HPS+
  triangleFactor .central 1 7 9 true 1, -- T_HQS+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 4 - coordinate .central 1, -- fb
  (1 - coordinate .central 5) * (coordinate .central 4 - coordinate .central 12) - k s, -- left_px_S
  coordinate .central 4 - coordinate .central 12 - k s, -- left_x_S
  coordinate .central 13 - coordinate .central 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9] -- low_Q

private def termsX0042 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0042.txt"

/-- The manuscript's 44 terms at X0042 give the contradiction. -/
theorem X0042_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0042, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0042 termsX0042 (by decide +kernel) z hz h

def factorsX0044 : List Expr := [
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 5 7 true 1, -- T_AFQ+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 5 1 7 true 1, -- T_FHQ+
  triangleFactor .mixed 5 6 7 false 1, -- T_FPQ-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9] -- low_Q

private def termsX0044 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0044.txt"

/-- The manuscript's 25 terms at X0044 give the contradiction. -/
theorem X0044_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0044, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0044 termsX0044 (by decide +kernel) z hz h

def factorsX0045 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 0 2 7 1 (24/5), -- Q_ABQH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 4 7 true 1, -- T_AEQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 1 true 1, -- T_CEH+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 1 7 true 1, -- T_EHQ+
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0045 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0045.txt"

/-- The manuscript's 144 terms at X0045 give the contradiction. -/
theorem X0045_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0045, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0045 termsX0045 (by decide +kernel) z hz h

def factorsX0056 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 1 9 false 3, -- C_CHS_1
  triangleFactor .mixed 3 6 9 false (149/20), -- C_CPS_2
  triangleFactor .mixed 3 7 9 false 3, -- C_CQS_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 6 true 1, -- T_BCP+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 1 7 true 1, -- T_EHQ+
  triangleFactor .mixed 1 7 9 true 1, -- T_HQS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0056 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0056.txt"

/-- The manuscript's 92 terms at X0056 give the contradiction. -/
theorem X0056_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0056, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0056 termsX0056 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
