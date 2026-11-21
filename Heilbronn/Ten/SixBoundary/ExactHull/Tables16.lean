module

public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_EXACT_HULL.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsN0247 : List Expr := [
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 4 5 7 true (149/20), -- C_EFQ_2
  triangleFactor .central 4 7 8 false 3, -- C_EQR_1
  boxFactor .central 0, -- L0
  boxFactor .central 1, -- L1
  boxFactor .central 10, -- L10
  boxFactor .central 11, -- L11
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 2, -- L2
  boxFactor .central 20, -- L20
  boxFactor .central 21, -- L21
  boxFactor .central 22, -- L22
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 3 4 5 7 8, -- Q_CEFQ_2
  triangleFactor .central 0 4 7 true 1, -- T_AEQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 3 5 8 true 1, -- T_CFR+
  triangleFactor .central 4 5 1 true 1, -- T_EFH+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 7 8 true 1, -- T_FQR+
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 3] -- he

private def termsN0247 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0247.txt"

/-- The 41 terms printed at N0247 give the contradiction. -/
theorem N0247_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0247, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0247 termsN0247 (by decide +kernel) z hz h

def factorsN0248 : List Expr := [
  triangleFactor .central 0 5 1 true (149/20), -- C_AFH_2
  triangleFactor .central 2 3 5 true 3, -- C_BCF_1
  triangleFactor .central 3 4 8 true 3, -- C_CER_1
  triangleFactor .central 5 1 7 true 3, -- C_FHQ_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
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
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 0 2 6 1 (24/5), -- Q_ABPH_1
  quadFactor .central 0 2 8 1 (24/5), -- Q_ABRH_1
  quadFactor .central 2 3 4 9 (24/5), -- Q_BCES_1
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 4 5 1 7 8, -- Q_EFHQ_2
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 9 true 1, -- T_AES+
  triangleFactor .central 0 5 7 true 1, -- T_AFQ+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 7 8 false 1, -- T_AQR-
  triangleFactor .central 2 5 9 false 1, -- T_BFS-
  triangleFactor .central 2 1 7 false 1, -- T_BHQ-
  triangleFactor .central 2 6 8 true 1, -- T_BPR+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 6 9 false 1, -- T_CPS-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 6 9 false 1, -- T_EPS-
  triangleFactor .central 4 7 9 false 1, -- T_EQS-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 true 1, -- T_FPS+
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 7 9 true 1, -- T_FQS+
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0248 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0248.txt"

/-- The 292 terms printed at N0248 give the contradiction. -/
theorem N0248_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0248, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0248 termsN0248 (by decide +kernel) z hz h

def factorsN0252 : List Expr := [
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 2 6 8 true 3, -- C_BPR_1
  triangleFactor .central 5 1 6 true (149/20), -- C_FHP_2
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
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
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 2 6 9 8 (24/5), -- Q_BPSR_1
  quadFactor .central 5 8 7 6 (24/5), -- Q_FRQP_1
  triangleFactor .central 0 2 1 true 1, -- T_ABH+
  triangleFactor .central 0 2 6 true 1, -- T_ABP+
  triangleFactor .central 0 2 7 true 1, -- T_ABQ+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 2 6 7 true 1, -- T_BPQ+
  triangleFactor .central 2 6 9 true 1, -- T_BPS+
  triangleFactor .central 2 7 8 true 1, -- T_BQR+
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 false 1, -- T_FPS-
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 6 8 true 1, -- T_HPR+
  triangleFactor .central 1 7 8 true 1, -- T_HQR+
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 7 8 false 1, -- T_PQR-
  triangleFactor .central 6 7 9 false 1, -- T_PQS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0252 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0252.txt"

/-- The 291 terms printed at N0252 give the contradiction. -/
theorem N0252_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0252, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0252 termsN0252 (by decide +kernel) z hz h

def factorsN0255 : List Expr := [
  triangleFactor .central 0 2 8 true 3, -- C_ABR_1
  triangleFactor .central 0 3 7 true 3, -- C_ACQ_1
  triangleFactor .central 0 6 8 true 3, -- C_APR_1
  triangleFactor .central 2 1 6 false 3, -- C_BHP_1
  triangleFactor .central 3 5 8 true 3, -- C_CFR_1
  triangleFactor .central 5 1 9 true 3, -- C_FHS_1
  triangleFactor .central 5 6 8 false 3, -- C_FPR_1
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
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  (coordinate .central 5 - coordinate .central 0) * (coordinate .central 2 - coordinate .central 1) - k ((39/50)*(39/50)) * coordinate .central 5 * coordinate .central 2, -- Product
  quadFactor .central 0 2 3 7 (24/5), -- Q_ABCQ_1
  quadFactor .central 2 3 5 8 8, -- Q_BCFR_2
  quadFactor .central 3 4 5 8 (24/5), -- Q_CEFR_1
  quadFactor .central 5 8 7 6 (24/5), -- Q_FRQP_1
  triangleFactor .central 0 2 3 true 1, -- T_ABC+
  triangleFactor .central 0 3 6 true 1, -- T_ACP+
  triangleFactor .central 0 4 1 true 1, -- T_AEH+
  triangleFactor .central 0 6 7 true 1, -- T_APQ+
  triangleFactor .central 0 6 9 true 1, -- T_APS+
  triangleFactor .central 0 7 8 true 1, -- T_AQR+
  triangleFactor .central 2 3 5 true 1, -- T_BCF+
  triangleFactor .central 2 5 8 true 1, -- T_BFR+
  triangleFactor .central 2 7 8 false 1, -- T_BQR-
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 4 9 true 1, -- T_CES+
  triangleFactor .central 3 5 7 true 1, -- T_CFQ+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 3 8 9 false 1, -- T_CRS-
  triangleFactor .central 4 5 8 true 1, -- T_EFR+
  triangleFactor .central 4 5 9 true 1, -- T_EFS+
  triangleFactor .central 4 7 8 false 1, -- T_EQR-
  triangleFactor .central 4 8 9 true 1, -- T_ERS+
  triangleFactor .central 5 1 8 true 1, -- T_FHR+
  triangleFactor .central 5 6 9 false 1, -- T_FPS-
  triangleFactor .central 5 7 8 false 1, -- T_FQR-
  triangleFactor .central 5 8 9 true 1, -- T_FRS+
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  triangleFactor .central 1 8 9 false 1, -- T_HRS-
  triangleFactor .central 6 8 9 false 1, -- T_PRS-
  triangleFactor .central 7 8 9 false 1, -- T_QRS-
  coordinate .central 2 - coordinate .central 4, -- cf
  coordinate .central 3 - coordinate .central 0, -- ea
  coordinate .central 4 - coordinate .central 1, -- fb
  coordinate .central 5 - coordinate .central 0, -- ha
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7, -- low_P
  k ((1-s) / Box.rho .central) - coordinate .central 8 - coordinate .central 9, -- low_Q
  coordinate .central 10 + coordinate .central 11 - k (Box.rho .central + s), -- up_R
  coordinate .central 12 + coordinate .central 13 - k (Box.rho .central + s)] -- up_S

private def termsN0255 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0255.txt"

/-- The 163 terms printed at N0255 give the contradiction. -/
theorem N0255_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0255, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0255 termsN0255 (by decide +kernel) z hz h

def factorsN0256 : List Expr := [
  triangleFactor .central 4 6 7 false (149/20), -- C_EPQ_2
  triangleFactor .central 5 6 7 false (149/20), -- C_FPQ_2
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 19, -- L19
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 5 1 6 true 1, -- T_FHP+
  triangleFactor .central 5 1 7 true 1, -- T_FHQ+
  triangleFactor .central 1 6 7 false 1] -- T_HPQ-

private def termsN0256 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0256.txt"

/-- The 9 terms printed at N0256 give the contradiction. -/
theorem N0256_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0256, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0256 termsN0256 (by decide +kernel) z hz h

def factorsN0257 : List Expr := [
  triangleFactor .central 4 5 7 true 3, -- C_EFQ_1
  triangleFactor .central 5 6 7 false (149/20), -- C_FPQ_2
  boxFactor .central 12, -- L12
  boxFactor .central 13, -- L13
  boxFactor .central 14, -- L14
  boxFactor .central 16, -- L16
  boxFactor .central 17, -- L17
  boxFactor .central 18, -- L18
  boxFactor .central 19, -- L19
  boxFactor .central 4, -- L4
  boxFactor .central 5, -- L5
  boxFactor .central 6, -- L6
  boxFactor .central 7, -- L7
  boxFactor .central 8, -- L8
  boxFactor .central 9, -- L9
  triangleFactor .central 3 4 5 true 1, -- T_CEF+
  triangleFactor .central 3 6 7 false 1, -- T_CPQ-
  triangleFactor .central 1 6 7 false 1, -- T_HPQ-
  coordinate .central 5 - coordinate .central 3, -- he
  k ((1-s) / Box.rho .central) - coordinate .central 6 - coordinate .central 7] -- low_P

private def termsN0257 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ExactHull/N0257.txt"

/-- The 17 terms printed at N0257 give the contradiction. -/
theorem N0257_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsN0257, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsN0257 termsN0257 (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.ExactHull
