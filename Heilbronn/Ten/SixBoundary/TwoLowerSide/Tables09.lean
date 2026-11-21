module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0083 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 2 3 9 true 3, -- C_BCS_1
  triangleFactor .mixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 6 true 1, -- T_AEP+
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s] -- left_y_S

private def termsX0083 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0083.txt"

/-- The manuscript's 27 terms at X0083 give the contradiction. -/
theorem X0083_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0083, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0083 termsX0083 (by decide +kernel) z hz h

def factorsX0086 : List Expr := [
  triangleFactor .mixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .mixed 0 5 9 true (149/20), -- C_AFS_2
  separationFactor .mixed 0 6 10 false, -- DX_PR
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 25, -- L25
  boxFactor .mixed 26, -- L26
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 5 6 true 1, -- T_AFP+
  triangleFactor .mixed 0 5 8 true 1, -- T_AFR+
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 4 5 1 true 1, -- T_EFH+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 8 9 false 1, -- T_ERS-
  triangleFactor .mixed 5 6 8 false 1, -- T_FPR-
  triangleFactor .mixed 1 6 9 true 1, -- T_HPS+
  triangleFactor .mixed 1 8 9 true 1, -- T_HRS+
  triangleFactor .mixed 6 8 9 true 1, -- T_PRS+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7] -- low_P

private def termsX0086 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0086.txt"

/-- The manuscript's 67 terms at X0086 give the contradiction. -/
theorem X0086_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0086, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0086 termsX0086 (by decide +kernel) z hz h

def factorsX0087 : List Expr := [
  triangleFactor .mixed 0 2 9 true (149/20), -- C_ABS_2
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s] -- left_x_S

private def termsX0087 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0087.txt"

/-- The manuscript's 12 terms at X0087 give the contradiction. -/
theorem X0087_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0087, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0087 termsX0087 (by decide +kernel) z hz h

def factorsX0088 : List Expr := [
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 5, -- L5
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7] -- low_P

private def termsX0088 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0088.txt"

/-- The manuscript's 12 terms at X0088 give the contradiction. -/
theorem X0088_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0088, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0088 termsX0088 (by decide +kernel) z hz h

def factorsX0089 : List Expr := [
  triangleFactor .mixed 0 2 1 true 3, -- C_ABH_1
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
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
  quadFactor .mixed 0 2 9 1 (24/5), -- Q_ABSH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 4 1 true 1, -- T_AEH+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 8 9 true 1, -- T_CRS+
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 8 true 1, -- T_EHR+
  triangleFactor .mixed 5 1 8 true 1, -- T_FHR+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 0, -- ha
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s)] -- up_R

private def termsX0089 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0089.txt"

/-- The manuscript's 67 terms at X0089 give the contradiction. -/
theorem X0089_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0089, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0089 termsX0089 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
