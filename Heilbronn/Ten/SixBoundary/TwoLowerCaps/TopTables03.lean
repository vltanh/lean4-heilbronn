module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0016 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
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
  triangleFactor .central 0 2 4 true 1, -- T_ABE+
  triangleFactor .central 0 2 8 true 1, -- T_ABR+
  triangleFactor .central 0 2 9 true 1, -- T_ABS+
  triangleFactor .central 0 3 9 true 1, -- T_ACS+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 8 9 true 1, -- T_BRS+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 9 false 1, -- T_CHS-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  (1 - coordinate .central 4) * (coordinate .central 11 - coordinate .central 3) - k (3*s), -- top_py_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 10 - coordinate .central 4 - k (3*s), -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 11 - coordinate .central 3 - k (3*s), -- top_y_R
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0016 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0016.txt"

/-- The 141 terms printed at X0016 give the contradiction. -/
theorem X0016_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0016, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0016 termsX0016 (by decide +kernel) z hz h

def factorsX0017 : List Expr := [
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 1 11 13 true, -- DY_RS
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
  quadFactor .central 3 4 1 7 (24/5), -- Q_CEHQ_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 8 9 false 1, -- T_BRS-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  (1-coordinate .central 3)*(1-coordinate .central 4) - k (3*s), -- Top_pair
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 - coordinate .central 4 - k (3*s), -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 11 - coordinate .central 3 - k (3*s), -- top_y_R
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0017 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0017.txt"

/-- The 239 terms printed at X0017 give the contradiction. -/
theorem X0017_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0017, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0017 termsX0017 (by decide +kernel) z hz h

def factorsX0018 : List Expr := [
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 4 5 8 false 3, -- C_EFR_1
  triangleFactor .central 4 1 8 false 3, -- C_EHR_1
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 4 8 5 1 (24/5), -- Q_ERFH_1
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 1 9 false 1, -- T_EHS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 3 - coordinate .central 0, -- ea
  (1 - coordinate .central 3) * (coordinate .central 10 - coordinate .central 4) - k (3*s), -- top_px_R
  (1 - coordinate .central 4) * (coordinate .central 11 - coordinate .central 3) - k (3*s), -- top_py_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 10 - coordinate .central 4 - k (3*s), -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 11 - coordinate .central 3 - k (3*s), -- top_y_R
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsX0018 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0018.txt"

/-- The 52 terms printed at X0018 give the contradiction. -/
theorem X0018_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0018, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0018 termsX0018 (by decide +kernel) z hz h

def factorsX0019 : List Expr := [
  triangleFactor .central 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 10, -- L10
  boxFactor .central 19, -- L19
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 23, -- L23
  boxFactor .central 24, -- L24
  boxFactor .central 25, -- L25
  boxFactor .central 26, -- L26
  boxFactor .central 27, -- L27
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 4 5 8 false 1, -- T_EFR-
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  (1 - coordinate .central 3) * (coordinate .central 10 - coordinate .central 4) - k s, -- top_px_R
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k (3*s), -- top_px_S
  (1 - coordinate .central 4) * (coordinate .central 11 - coordinate .central 3) - k s, -- top_py_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k (3*s), -- top_py_S
  coordinate .central 10 - coordinate .central 4 - k s, -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k (3*s), -- top_x_S
  coordinate .central 13 - coordinate .central 3 - k (3*s), -- top_y_S
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0019 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0019.txt"

/-- The 42 terms printed at X0019 give the contradiction. -/
theorem X0019_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0019, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0019 termsX0019 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
