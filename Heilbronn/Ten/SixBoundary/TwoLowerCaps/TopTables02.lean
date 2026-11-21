module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0011 : List Expr := [
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 4 5 8 false 3, -- C_EFR_1
  triangleFactor .central 4 6 8 false 3, -- C_EPR_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 1 7 9 false, -- DY_PQ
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
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 3 4 8 5 (24/5), -- Q_CERF_1
  quadFactor .central 3 4 8 6 (24/5), -- Q_CERP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 3 4 6 true 1, -- T_CEP+
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 true 1, -- T_CRS+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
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
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0011 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0011.txt"

/-- The 364 terms printed at X0011 give the contradiction. -/
theorem X0011_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0011, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0011 termsX0011 (by decide +kernel) z hz h

def factorsX0012 : List Expr := [
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 4 5 8 false 3, -- C_EFR_1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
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
  quadFactor .central 4 8 5 1 (24/5), -- Q_ERFH_1
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  (1 - coordinate .central 3) * (coordinate .central 10 - coordinate .central 4) - k (3*s), -- top_px_R
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k s, -- top_px_S
  (1 - coordinate .central 4) * (coordinate .central 11 - coordinate .central 3) - k (3*s), -- top_py_R
  (1 - coordinate .central 4) * (coordinate .central 13 - coordinate .central 3) - k s, -- top_py_S
  coordinate .central 10 - coordinate .central 4 - k (3*s), -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k s, -- top_x_S
  coordinate .central 11 - coordinate .central 3 - k (3*s), -- top_y_R
  coordinate .central 13 - coordinate .central 3 - k s, -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0012 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0012.txt"

/-- The 72 terms printed at X0012 give the contradiction. -/
theorem X0012_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0012, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0012 termsX0012 (by decide +kernel) z hz h

def factorsX0013 : List Expr := [
  triangleFactor .central 3 5 9 false 3, -- C_CFS_1
  triangleFactor .central 4 5 9 false 3, -- C_EFS_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  boxFactor .central 0, -- L0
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
  triangleFactor .central 0 5 8 false 1, -- T_AFR-
  triangleFactor .central 0 8 9 false 1, -- T_ARS-
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 4 5 8 false 1, -- T_EFR-
  triangleFactor .central 4 8 9 false 1, -- T_ERS-
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 5 * coordinate .central 2 - k (Box.rho .central), -- Vlow
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3, -- he
  (1 - coordinate .central 3) * (coordinate .central 12 - coordinate .central 4) - k (3*s), -- top_px_S
  coordinate .central 10 - coordinate .central 4 - k s, -- top_x_R
  coordinate .central 12 - coordinate .central 4 - k (3*s), -- top_x_S
  coordinate .central 11 - coordinate .central 3 - k s, -- top_y_R
  coordinate .central 13 - coordinate .central 3 - k (3*s), -- top_y_S
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsX0013 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0013.txt"

/-- The 75 terms printed at X0013 give the contradiction. -/
theorem X0013_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0013, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0013 termsX0013 (by decide +kernel) z hz h

def factorsX0015 : List Expr := [
  triangleFactor .central 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .central 2 3 1 true (149/20), -- C_BCH_2
  triangleFactor .central 3 4 7 true 3, -- C_CEQ_1
  triangleFactor .central 3 1 7 true 3, -- C_CHQ_1
  triangleFactor .central 4 5 8 false 3, -- C_EFR_1
  separationFactor .central 0 6 8 true, -- DX_PQ
  separationFactor .central 0 10 12 true, -- DX_RS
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
  boxFactor .central 27, -- L27
  boxFactor .central 3, -- L3
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  quadFactor .central 4 8 5 1 (24/5), -- Q_ERFH_1
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 8 9 true 1, -- T_ARS+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 4 8 true 1, -- T_CER+
  triangleFactor .central 3 1 6 true 1, -- T_CHP+
  triangleFactor .central 3 6 7 true 1, -- T_CPQ+
  triangleFactor .central 4 5 9 false 1, -- T_EFS-
  triangleFactor .central 4 6 7 false 1, -- T_EPQ-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 1 9 true 1, -- T_FHS+
  triangleFactor .central 5 8 9 false 1, -- T_FRS-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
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
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s)] -- up_R

private def termsX0015 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0015.txt"

/-- The 261 terms printed at X0015 give the contradiction. -/
theorem X0015_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0015, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0015 termsX0015 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
