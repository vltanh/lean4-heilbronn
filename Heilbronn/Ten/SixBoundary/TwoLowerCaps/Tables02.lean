module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0045 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 8 10 false, -- DX_QR
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 3 5 1 6 (24/5), -- Q_CFHP_1
  coordinate .mixed 3 * (1 - coordinate .mixed 1) - k (4*s), -- Right_support
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 5 7 true 1, -- T_AFQ+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 3 4 8 false 1, -- T_CER-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 5 6 7 false 1, -- T_FPQ-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 11) - k s, -- right_py_R
  coordinate .mixed 10 - coordinate .mixed 2 - k s, -- right_x_R
  (1 - coordinate .mixed 3) * (coordinate .mixed 12 - coordinate .mixed 4) - k s, -- top_px_S
  coordinate .mixed 12 - coordinate .mixed 4 - k s] -- top_x_S

private def termsX0045 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0045.txt"

/-- The 42 terms printed at X0045 give the contradiction. -/
theorem X0045_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0045, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0045 termsX0045 (by decide +kernel) z hz h

def factorsX0046 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 8 10 false, -- DX_QR
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 4 7 true 1, -- T_AEQ+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 8 true 1, -- T_BCR+
  triangleFactor .mixed 3 4 8 false 1, -- T_CER-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 1 7 true 1, -- T_EHQ+
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 1 7 8 true 1, -- T_HQR+
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 11) - k s, -- right_py_R
  coordinate .mixed 10 - coordinate .mixed 2 - k s, -- right_x_R
  coordinate .mixed 3 - coordinate .mixed 11 - k s] -- right_y_R

private def termsX0046 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0046.txt"

/-- The 69 terms printed at X0046 give the contradiction. -/
theorem X0046_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0046, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0046 termsX0046 (by decide +kernel) z hz h

def factorsX0047 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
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
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 2 3 8 true 1, -- T_BCR+
  triangleFactor .mixed 3 4 8 false 1, -- T_CER-
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 11) - k s, -- right_py_R
  coordinate .mixed 10 - coordinate .mixed 2 - k s, -- right_x_R
  coordinate .mixed 3 - coordinate .mixed 11 - k s, -- right_y_R
  (1 - coordinate .mixed 3) * (coordinate .mixed 12 - coordinate .mixed 4) - k s, -- top_px_S
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0047 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0047.txt"

/-- The 58 terms printed at X0047 give the contradiction. -/
theorem X0047_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0047, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0047 termsX0047 (by decide +kernel) z hz h

def factorsX0048 : List Expr := [
  boxFactor .narrow 22, -- L22
  boxFactor .narrow 5, -- L5
  coordinate .narrow 3 * (coordinate .narrow 10 - coordinate .narrow 2) - k s, -- right_px_R
  (1 - coordinate .narrow 2) * (coordinate .narrow 3 - coordinate .narrow 11) - k s] -- right_py_R

private def termsX0048 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0048.txt"

/-- The 3 terms printed at X0048 give the contradiction. -/
theorem X0048_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0048, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0048 termsX0048 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
