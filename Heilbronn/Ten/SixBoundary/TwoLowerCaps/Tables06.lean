module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0062 : List Expr := [
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 24, -- L24
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 5 6 7 false 1, -- T_FPQ-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  coordinate .mixed 3 * (coordinate .mixed 10 - coordinate .mixed 2) - k s, -- right_px_R
  coordinate .mixed 10 - coordinate .mixed 2 - k s] -- right_x_R

private def termsX0062 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0062.txt"

/-- The 17 terms printed at X0062 give the contradiction. -/
theorem X0062_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0062, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0062 termsX0062 (by decide +kernel) z hz h

def factorsX0061 : List Expr := [
  triangleFactor .mixed 4 5 6 true 3, -- C_EFP_1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 3 4 8 false 1, -- T_CER-
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  coordinate .mixed 4 * (coordinate .mixed 13 - coordinate .mixed 5) - k s, -- left_py_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 11) - k s, -- right_py_R
  coordinate .mixed 10 - coordinate .mixed 2 - k s] -- right_x_R

private def termsX0061 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0061.txt"

/-- The 16 terms printed at X0061 give the contradiction. -/
theorem X0061_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0061, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0061 termsX0061 (by decide +kernel) z hz h

def factorsX0064 : List Expr := [
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 23, -- L23
  boxFactor .mixed 5, -- L5
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  coordinate .mixed 3 * (coordinate .mixed 10 - coordinate .mixed 2) - k s, -- right_px_R
  (1 - coordinate .mixed 2) * (coordinate .mixed 3 - coordinate .mixed 11) - k s, -- right_py_R
  coordinate .mixed 10 - coordinate .mixed 2 - k s] -- right_x_R

private def termsX0064 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0064.txt"

/-- The 8 terms printed at X0064 give the contradiction. -/
theorem X0064_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0064, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0064 termsX0064 (by decide +kernel) z hz h

def factorsX0063 : List Expr := [
  coordinate .narrow 5 * coordinate .narrow 2 - k (Box.rho .narrow), -- Vlow
  coordinate .narrow 13 - coordinate .narrow 5 - k s, -- left_y_S
  coordinate .narrow 10 - coordinate .narrow 2 - k s] -- right_x_R

private def termsX0063 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0063.txt"

/-- The 3 terms printed at X0063 give the contradiction. -/
theorem X0063_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0063, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0063 termsX0063 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
