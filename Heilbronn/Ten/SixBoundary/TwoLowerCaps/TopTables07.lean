module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_CAPS_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert Cert.Expr TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0034 : List Expr := [
  triangleFactor .mixed 3 4 6 true 3, -- C_CEP_1
  triangleFactor .mixed 4 5 9 false 3, -- C_EFS_1
  triangleFactor .mixed 5 1 9 true 3, -- C_FHS_1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 15, -- L15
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
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 9 true 1, -- T_CES+
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 8 false 1, -- T_EFR-
  triangleFactor .mixed 5 8 9 true 1, -- T_FRS+
  triangleFactor .mixed 1 8 9 false 1, -- T_HRS-
  (1-coordinate .mixed 3)*(1-coordinate .mixed 4) - k (3*s), -- Top_pair
  coordinate .mixed 5 * coordinate .mixed 2 - k (Box.rho .mixed), -- Vlow
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  (1 - coordinate .mixed 4) * (coordinate .mixed 13 - coordinate .mixed 3) - k (3*s), -- top_py_S
  coordinate .mixed 10 - coordinate .mixed 4 - k s, -- top_x_R
  coordinate .mixed 12 - coordinate .mixed 4 - k (3*s), -- top_x_S
  coordinate .mixed 13 - coordinate .mixed 3 - k (3*s), -- top_y_S
  coordinate .mixed 12 + coordinate .mixed 13 - k (Box.rho .mixed + s)] -- up_S

private def termsX0034 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0034.txt"

/-- The 52 terms printed at X0034 give the contradiction. -/
theorem X0034_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0034, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0034 termsX0034 (by decide +kernel) z hz h

def factorsX0037 : List Expr := [
  triangleFactor .narrow 4 5 8 false 3, -- C_EFR_1
  separationFactor .narrow 0 10 12 true, -- DX_RS
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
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
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 3 4 8 5 (24/5), -- Q_CERF_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 4 1 true 1, -- T_AEH+
  triangleFactor .narrow 0 4 9 true 1, -- T_AES+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 8 9 true 1, -- T_ARS+
  triangleFactor .narrow 2 3 4 true 1, -- T_BCE+
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 5 9 false 1, -- T_CFS-
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 1 9 true 1, -- T_FHS+
  triangleFactor .narrow 5 8 9 false 1, -- T_FRS-
  triangleFactor .narrow 1 8 9 false 1, -- T_HRS-
  (1-coordinate .narrow 3)*(1-coordinate .narrow 4) - k (3*s), -- Top_pair
  coordinate .narrow 5 * coordinate .narrow 2 - k (Box.rho .narrow), -- Vlow
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  (1 - coordinate .narrow 3) * (coordinate .narrow 10 - coordinate .narrow 4) - k (3*s), -- top_px_R
  (1 - coordinate .narrow 4) * (coordinate .narrow 11 - coordinate .narrow 3) - k (3*s), -- top_py_R
  coordinate .narrow 10 - coordinate .narrow 4 - k (3*s), -- top_x_R
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 11 - coordinate .narrow 3 - k (3*s), -- top_y_R
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0037 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0037.txt"

/-- The 167 terms printed at X0037 give the contradiction. -/
theorem X0037_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0037, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0037 termsX0037 (by decide +kernel) z hz h

def factorsX0038 : List Expr := [
  triangleFactor .narrow 0 2 8 true 3, -- C_ABR_1
  triangleFactor .narrow 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  separationFactor .narrow 0 6 8 false, -- DX_PQ
  separationFactor .narrow 1 7 9 true, -- DY_PQ
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 13, -- L13
  boxFactor .narrow 14, -- L14
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 17, -- L17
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
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 3 4 8 5 (24/5), -- Q_CERF_1
  quadFactor .narrow 4 8 5 1 (24/5), -- Q_ERFH_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 2 7 true 1, -- T_ABQ+
  triangleFactor .narrow 0 3 7 true 1, -- T_ACQ+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 0 8 9 false 1, -- T_ARS-
  triangleFactor .narrow 2 3 7 true 1, -- T_BCQ+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 1 7 false 1, -- T_BHQ-
  triangleFactor .narrow 2 6 7 false 1, -- T_BPQ-
  triangleFactor .narrow 2 8 9 true 1, -- T_BRS+
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 5 9 false 1, -- T_CFS-
  triangleFactor .narrow 3 6 7 true 1, -- T_CPQ+
  triangleFactor .narrow 3 8 9 true 1, -- T_CRS+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  triangleFactor .narrow 5 8 9 false 1, -- T_FRS-
  (1-coordinate .narrow 3)*(1-coordinate .narrow 4) - k (3*s), -- Top_pair
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  k ((1-s) / Box.rho .narrow) - coordinate .narrow 6 - coordinate .narrow 7, -- low_P
  (1 - coordinate .narrow 3) * (coordinate .narrow 10 - coordinate .narrow 4) - k (3*s), -- top_px_R
  (1 - coordinate .narrow 4) * (coordinate .narrow 11 - coordinate .narrow 3) - k (3*s), -- top_py_R
  coordinate .narrow 10 - coordinate .narrow 4 - k (3*s), -- top_x_R
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 11 - coordinate .narrow 3 - k (3*s), -- top_y_R
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0038 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0038.txt"

/-- The 191 terms printed at X0038 give the contradiction. -/
theorem X0038_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0038, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0038 termsX0038 (by decide +kernel) z hz h

def factorsX0039 : List Expr := [
  triangleFactor .narrow 2 3 6 true 3, -- C_BCP_1
  triangleFactor .narrow 2 4 8 true 3, -- C_BER_1
  triangleFactor .narrow 4 5 8 false 3, -- C_EFR_1
  separationFactor .narrow 1 11 13 true, -- DY_RS
  boxFactor .narrow 0, -- L0
  boxFactor .narrow 1, -- L1
  boxFactor .narrow 10, -- L10
  boxFactor .narrow 11, -- L11
  boxFactor .narrow 12, -- L12
  boxFactor .narrow 13, -- L13
  boxFactor .narrow 15, -- L15
  boxFactor .narrow 2, -- L2
  boxFactor .narrow 20, -- L20
  boxFactor .narrow 21, -- L21
  boxFactor .narrow 22, -- L22
  boxFactor .narrow 23, -- L23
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
  quadFactor .narrow 0 2 3 6 (24/5), -- Q_ABCP_1
  quadFactor .narrow 3 4 8 5 (24/5), -- Q_CERF_1
  quadFactor .narrow 4 8 5 1 (24/5), -- Q_ERFH_1
  k (297/500) * coordinate .narrow 2 - coordinate .narrow 1, -- Ratio_hi
  coordinate .narrow 1 - k (313/1000) * coordinate .narrow 2, -- Ratio_lo
  triangleFactor .narrow 0 2 3 true 1, -- T_ABC+
  triangleFactor .narrow 0 1 6 false 1, -- T_AHP-
  triangleFactor .narrow 2 3 5 true 1, -- T_BCF+
  triangleFactor .narrow 2 1 6 true 1, -- T_BHP+
  triangleFactor .narrow 2 8 9 false 1, -- T_BRS-
  triangleFactor .narrow 3 4 8 true 1, -- T_CER+
  triangleFactor .narrow 3 4 9 true 1, -- T_CES+
  triangleFactor .narrow 3 5 9 false 1, -- T_CFS-
  triangleFactor .narrow 3 8 9 true 1, -- T_CRS+
  triangleFactor .narrow 4 5 9 false 1, -- T_EFS-
  triangleFactor .narrow 4 1 9 false 1, -- T_EHS-
  triangleFactor .narrow 4 8 9 true 1, -- T_ERS+
  triangleFactor .narrow 5 1 8 true 1, -- T_FHR+
  coordinate .narrow 2 - coordinate .narrow 4, -- cf
  coordinate .narrow 3 - coordinate .narrow 0, -- ea
  coordinate .narrow 4 - coordinate .narrow 1, -- fb
  coordinate .narrow 5 - coordinate .narrow 0, -- ha
  coordinate .narrow 5 - coordinate .narrow 3, -- he
  (1 - coordinate .narrow 3) * (coordinate .narrow 10 - coordinate .narrow 4) - k (3*s), -- top_px_R
  (1 - coordinate .narrow 4) * (coordinate .narrow 11 - coordinate .narrow 3) - k (3*s), -- top_py_R
  coordinate .narrow 10 - coordinate .narrow 4 - k (3*s), -- top_x_R
  coordinate .narrow 12 - coordinate .narrow 4 - k s, -- top_x_S
  coordinate .narrow 11 - coordinate .narrow 3 - k (3*s), -- top_y_R
  coordinate .narrow 13 - coordinate .narrow 3 - k s, -- top_y_S
  coordinate .narrow 10 + coordinate .narrow 11 - k (Box.rho .narrow + s), -- up_R
  coordinate .narrow 12 + coordinate .narrow 13 - k (Box.rho .narrow + s)] -- up_S

private def termsX0039 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerCaps/X0039.txt"

/-- The 157 terms printed at X0039 give the contradiction. -/
theorem X0039_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0039, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0039 termsX0039 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
