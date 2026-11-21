module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0030 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 3 5 8 false 3, -- C_CFR_1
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
  boxFactor .mixed 15, -- L15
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
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 4 8 5 1 (24/5), -- Q_ERFH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 8 9 true 1, -- T_ARS+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 3 7 true 1, -- T_BCQ+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  (1-coordinate .mixed 3)*(1-coordinate .mixed 4) - k (3*s), -- Top_pair
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 4) * (coordinate .mixed 11 - coordinate .mixed 3) - k (3*s), -- top_py_R
  coordinate .mixed 10 - coordinate .mixed 4 - k (3*s), -- top_x_R
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 11 - coordinate .mixed 3 - k (3*s), -- top_y_R
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0030 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0030.txt"

/-- The 320 terms printed at X0030 give the contradiction. -/
theorem X0030_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0030, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0030 termsX0030 (by decide +kernel) z hz h

def factorsX0031 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 2 3 1 true 3, -- C_BCH_1
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 4 5 8 false 3, -- C_EFR_1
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
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 3 4 8 5 (24/5), -- Q_CERF_1
  quadFactor .mixed 4 8 5 1 (24/5), -- Q_ERFH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 3 6 true 1, -- T_ACP+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 8 9 false 1, -- T_ARS-
  triangleFactor .mixed 2 3 4 true 1, -- T_BCE+
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 8 9 true 1, -- T_BRS+
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 1 9 false 1, -- T_EHS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 true 1, -- T_FHS+
  triangleFactor .mixed 5 8 9 false 1, -- T_FRS-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  (1-coordinate .mixed 3)*(1-coordinate .mixed 4) - k (3*s), -- Top_pair
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 4) * (coordinate .mixed 11 - coordinate .mixed 3) - k (3*s), -- top_py_R
  coordinate .mixed 10 - coordinate .mixed 4 - k (3*s), -- top_x_R
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 11 - coordinate .mixed 3 - k (3*s), -- top_y_R
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0031 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0031.txt"

/-- The 233 terms printed at X0031 give the contradiction. -/
theorem X0031_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0031, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0031 termsX0031 (by decide +kernel) z hz h

def factorsX0032 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 3 6 8 false (149/20), -- C_CPR_2
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 1 11 13 true, -- DY_RS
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
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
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
  coordinate .mixed 1 * (coordinate .mixed 5 - coordinate .mixed 7) - k (2*s), -- Py
  quadFactor .mixed 2 3 4 6 (24/5), -- Q_BCEP_1
  quadFactor .mixed 3 4 9 6 (24/5), -- Q_CESP_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 2 6 true 1, -- T_ABP+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 2 3 5 true 1, -- T_BCF+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 8 9 false 1, -- T_BRS-
  triangleFactor .mixed 3 4 7 true 1, -- T_CEQ+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 6 8 9 false 1, -- T_PRS-
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7, -- low_P
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 8 - coordinate .mixed 9, -- low_Q
  (1 - coordinate .mixed 4) * (coordinate .mixed 11 - coordinate .mixed 3) - k (3*s), -- top_py_R
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k s, -- top_py_S
  coordinate .mixed 10 - coordinate .mixed 4 - k (3*s), -- top_x_R
  coordinate .mixed 12 - coordinate .mixed 4 - k s, -- top_x_S
  coordinate .mixed 11 - coordinate .mixed 3 - k (3*s), -- top_y_R
  coordinate .mixed 13 - coordinate .mixed 3 - k s, -- top_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s), -- up_R
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0032 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0032.txt"

/-- The 233 terms printed at X0032 give the contradiction. -/
theorem X0032_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0032, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0032 termsX0032 (by decide +kernel) z hz h

def factorsX0033 : List Expr := [
  triangleFactor .mixed 3 4 8 true 3, -- C_CER_1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  triangleFactor .mixed 3 8 9 false 1, -- T_CRS-
  triangleFactor .mixed 4 5 9 false 1, -- T_EFS-
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  (1 - coordinate .mixed 3) * (coordinate .mixed 10 - coordinate .mixed 4) - k (3*s), -- top_px_R
  coordinate .mixed 10 - coordinate .mixed 4 - k (3*s), -- top_x_R
  coordinate .mixed 11 - coordinate .mixed 3 - k (3*s), -- top_y_R
  coordinate .mixed 13 - coordinate .mixed 3 - k s] -- top_y_S

private def termsX0033 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0033.txt"

/-- The 25 terms printed at X0033 give the contradiction. -/
theorem X0033_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0033, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0033 termsX0033 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
