module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsX0100 : List Expr := [
  triangleFactor .mixed 0 3 1 true (149/20), -- C_ACH_2
  triangleFactor .mixed 2 5 6 true (149/20), -- C_BFP_2
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  triangleFactor .mixed 5 6 7 true 3, -- C_FPQ_1
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 14, -- L14
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 19, -- L19
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  quadFactor .mixed 4 5 9 1 (24/5), -- Q_EFSH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 1 6 7 true 1, -- T_HPQ+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s] -- left_y_S

private def termsX0100 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0100.txt"

/-- The manuscript's 31 terms at X0100 give the contradiction. -/
theorem X0100_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0100, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0100 termsX0100 (by decide +kernel) z hz h

def factorsX0101 : List Expr := [
  triangleFactor .mixed 0 4 1 true (149/20), -- C_AEH_2
  triangleFactor .mixed 0 4 6 true 3, -- C_AEP_1
  triangleFactor .mixed 0 1 8 false (149/20), -- C_AHR_2
  triangleFactor .mixed 0 6 8 false 3, -- C_APR_1
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 8 false, -- DX_PQ
  separationFactor .mixed 0 6 10 false, -- DX_PR
  separationFactor .mixed 0 8 10 false, -- DX_QR
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 13, -- L13
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 16, -- L16
  boxFactor .mixed 17, -- L17
  boxFactor .mixed 18, -- L18
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 20, -- L20
  boxFactor .mixed 21, -- L21
  boxFactor .mixed 22, -- L22
  boxFactor .mixed 23, -- L23
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 3, -- L3
  boxFactor .mixed 4, -- L4
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 8, -- L8
  boxFactor .mixed 9, -- L9
  coordinate .mixed 1 - coordinate .mixed 6 - k (2*s), -- Px
  quadFactor .mixed 0 4 8 6 (24/5), -- Q_AERP_1
  quadFactor .mixed 0 7 9 1 (24/5), -- Q_AQSH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 6 7 false 1, -- T_APQ-
  triangleFactor .mixed 0 6 8 false 1, -- T_APR-
  triangleFactor .mixed 0 6 9 true 1, -- T_APS+
  triangleFactor .mixed 0 7 8 false 1, -- T_AQR-
  triangleFactor .mixed 2 4 8 true 1, -- T_BER+
  triangleFactor .mixed 2 1 6 true 1, -- T_BHP+
  triangleFactor .mixed 2 7 9 true 1, -- T_BQS+
  triangleFactor .mixed 3 4 8 true 1, -- T_CER+
  triangleFactor .mixed 3 1 7 true 1, -- T_CHQ+
  triangleFactor .mixed 3 6 7 false 1, -- T_CPQ-
  triangleFactor .mixed 3 7 8 false 1, -- T_CQR-
  triangleFactor .mixed 4 5 8 true 1, -- T_EFR+
  triangleFactor .mixed 4 1 8 false 1, -- T_EHR-
  triangleFactor .mixed 4 6 7 true 1, -- T_EPQ+
  triangleFactor .mixed 4 6 8 false 1, -- T_EPR-
  triangleFactor .mixed 4 7 8 false 1, -- T_EQR-
  triangleFactor .mixed 4 8 9 true 1, -- T_ERS+
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  triangleFactor .mixed 6 7 8 true 1, -- T_PQR+
  coordinate .mixed 2 - coordinate .mixed 4, -- cf
  coordinate .mixed 3 - coordinate .mixed 0, -- ea
  coordinate .mixed 4 - coordinate .mixed 1, -- fb
  coordinate .mixed 5 - coordinate .mixed 3, -- he
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  coordinate .mixed 10 + coordinate .mixed 11 - k (Box.rho .mixed + s)] -- up_R

private def termsX0101 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0101.txt"

/-- The manuscript's 96 terms at X0101 give the contradiction. -/
theorem X0101_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0101, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0101 termsX0101 (by decide +kernel) z hz h

def factorsX0103 : List Expr := [
  triangleFactor .mixed 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .mixed 0 5 9 true (149/20), -- C_AFS_2
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 1, -- L1
  boxFactor .mixed 11, -- L11
  boxFactor .mixed 2, -- L2
  boxFactor .mixed 24, -- L24
  boxFactor .mixed 27, -- L27
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  quadFactor .mixed 0 2 9 1 (24/5), -- Q_ABSH_1
  quadFactor .mixed 4 5 9 1 (24/5), -- Q_EFSH_1
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 1 9 false 1, -- T_AHS-
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s] -- left_px_S

private def termsX0103 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0103.txt"

/-- The manuscript's 16 terms at X0103 give the contradiction. -/
theorem X0103_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0103, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0103 termsX0103 (by decide +kernel) z hz h

def factorsX0104 : List Expr := [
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
  boxFactor .mixed 6, -- L6
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 3 4 5 true 1, -- T_CEF+
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s] -- left_x_S

private def termsX0104 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0104.txt"

/-- The manuscript's 17 terms at X0104 give the contradiction. -/
theorem X0104_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0104, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0104 termsX0104 (by decide +kernel) z hz h

def factorsX0105 : List Expr := [
  triangleFactor .mixed 3 1 6 true 3, -- C_CHP_1
  separationFactor .mixed 0 6 12 false, -- DX_PS
  boxFactor .mixed 0, -- L0
  boxFactor .mixed 10, -- L10
  boxFactor .mixed 12, -- L12
  boxFactor .mixed 15, -- L15
  boxFactor .mixed 5, -- L5
  boxFactor .mixed 7, -- L7
  boxFactor .mixed 9, -- L9
  triangleFactor .mixed 0 2 3 true 1, -- T_ABC+
  triangleFactor .mixed 0 1 6 false 1, -- T_AHP-
  triangleFactor .mixed 0 6 9 false 1, -- T_APS-
  triangleFactor .mixed 5 1 9 false 1, -- T_FHS-
  (1 - coordinate .mixed 5) * (coordinate .mixed 4 - coordinate .mixed 12) - k s, -- left_px_S
  coordinate .mixed 4 - coordinate .mixed 12 - k s, -- left_x_S
  coordinate .mixed 13 - coordinate .mixed 5 - k s, -- left_y_S
  k ((1-s) / Box.rho .mixed) - coordinate .mixed 6 - coordinate .mixed 7] -- low_P

private def termsX0105 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSide/X0105.txt"

/-- The manuscript's 14 terms at X0105 give the contradiction. -/
theorem X0105_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsX0105, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsX0105 termsX0105 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.TwoLowerSide
