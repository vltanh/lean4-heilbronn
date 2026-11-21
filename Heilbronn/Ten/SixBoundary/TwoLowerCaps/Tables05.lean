module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0056 : List Expr := [
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 13 - coordinate .central 5 - k s, -- left_y_S
  coordinate .central 10 - coordinate .central 2 - k s] -- right_x_R

private def termsX0056 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0056.txt"

/-- The 3 terms printed at X0056 give the contradiction. -/
theorem X0056_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0056, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0056 termsX0056 (by decide +kernel) z hz h

def factorsX0058 : List Expr := [
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 13 - coordinate .central 5 - k s, -- left_y_S
  coordinate .central 10 - coordinate .central 2 - k s] -- right_x_R

private def termsX0058 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0058.txt"

/-- The 3 terms printed at X0058 give the contradiction. -/
theorem X0058_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0058, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0058 termsX0058 (by decide +kernel) z hz h

def factorsX0059 : List Expr := [
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 13 - coordinate .central 5 - k s, -- left_y_S
  coordinate .central 10 - coordinate .central 2 - k s] -- right_x_R

private def termsX0059 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0059.txt"

/-- The 3 terms printed at X0059 give the contradiction. -/
theorem X0059_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0059, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0059 termsX0059 (by decide +kernel) z hz h

def factorsX0060 : List Expr := [
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 13 - coordinate .central 5 - k s, -- left_y_S
  coordinate .central 10 - coordinate .central 2 - k s] -- right_x_R

private def termsX0060 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0060.txt"

/-- The 3 terms printed at X0060 give the contradiction. -/
theorem X0060_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0060, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0060 termsX0060 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
