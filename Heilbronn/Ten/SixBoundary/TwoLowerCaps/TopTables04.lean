module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0020 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  separationFactor .central 0 6 8 true, -- DX_PQ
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
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 1 7 (24/5), -- Q_CEHQ_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 7 true 1, -- T_EPQ+
  triangleFactor .central 4 6 8 false 1, -- T_EPR-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  (1-coordinate .central 3)*(1-coordinate .central 4) - k (3*s), -- Top_pair
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  coordinate .central 10 - coordinate .central 4 - k s, -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 11 - coordinate .central 3 - k s, -- top_y_R
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0020 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0020.txt"

/-- The 263 terms printed at X0020 give the contradiction. -/
theorem X0020_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0020, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0020 termsX0020 (by decide +kernel) z hz h

def factorsX0021 : List Expr := [
  triangleFactor .central 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .central 0 5 1 true (149/20), -- C_AFH_2
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  (1-coordinate .central 3)*(1-coordinate .central 4) - k (3*s), -- Top_pair
  coordinate .central 5 - coordinate .central 0] -- ha

private def termsX0021 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0021.txt"

/-- The 4 terms printed at X0021 give the contradiction. -/
theorem X0021_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0021, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0021 termsX0021 (by decide +kernel) z hz h

def factorsX0022 : List Expr := [
  triangleFactor .mixed 0 5 1 true (149/20), -- C_AFH_2
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  (1-coordinate .mixed 3)*(1-coordinate .mixed 4) - k (3*s)] -- Top_pair

private def termsX0022 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0022.txt"

/-- The 4 terms printed at X0022 give the contradiction. -/
theorem X0022_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0022, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0022 termsX0022 (by decide +kernel) z hz h

def factorsX0024 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 1 7 false 3, -- C_AHQ_1
  triangleFactor .mixed 4 5 8 false 3, -- C_EFR_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 10 12 true, -- DX_RS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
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
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 3 4 8 5 (24/5), -- Q_CERF_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .mixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 false 1, -- T_EPQ-
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  coordinate .mixed 10 - coordinate .mixed 4 - k (3*s), -- top_x_R
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 11 - coordinate .mixed 3 - k (3*s), -- top_y_R
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0024 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0024.txt"

/-- The 279 terms printed at X0024 give the contradiction. -/
theorem X0024_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0024, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0024 termsX0024 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
