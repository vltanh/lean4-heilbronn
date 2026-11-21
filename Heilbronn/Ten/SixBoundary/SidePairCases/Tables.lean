module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed side-pair sums printed in the two N6 manuscript notes. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cert Cert.Expr

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def factorsOpposite : List Expr := [
  triangleFactor .opposite 3 4 7 false 3, -- C_CEQ_1
  pentagonFactor .opposite 3 4 9 2, -- F5_CEFSB_X
  pentagonFactor .opposite 9 2 7 4, -- F5_SBCQE_X
  boxFactor .opposite 0, -- L0
  boxFactor .opposite 1, -- L1
  boxFactor .opposite 10, -- L10
  boxFactor .opposite 11, -- L11
  boxFactor .opposite 16, -- L12
  boxFactor .opposite 17, -- L13
  boxFactor .opposite 18, -- L14
  boxFactor .opposite 19, -- L15
  boxFactor .opposite 24, -- L16
  boxFactor .opposite 25, -- L17
  boxFactor .opposite 27, -- L19
  boxFactor .opposite 2, -- L2
  boxFactor .opposite 3, -- L3
  boxFactor .opposite 4, -- L4
  boxFactor .opposite 5, -- L5
  boxFactor .opposite 6, -- L6
  boxFactor .opposite 7, -- L7
  boxFactor .opposite 8, -- L8
  boxFactor .opposite 9, -- L9
  (coordinate .opposite 4 * (1 - coordinate .opposite 0) - k (4*s)), -- Left_support
  quadFactor .opposite 2 3 7 4 (24/5), -- Q_BCQE_1
  (coordinate .opposite 3 * (1 - coordinate .opposite 1) - k ((149/20)*s)), -- Right_support
  triangleFactor .opposite 0 2 3 true 1, -- T_ABC+
  triangleFactor .opposite 0 2 1 true 1, -- T_ABH+
  triangleFactor .opposite 0 1 9 false 1, -- T_AHS-
  triangleFactor .opposite 2 3 5 true 1, -- T_BCF+
  triangleFactor .opposite 2 3 7 true 1, -- T_BCQ+
  triangleFactor .opposite 5 1 9 false 1, -- T_FHS-
  (coordinate .opposite 2 - coordinate .opposite 4), -- cf
  (coordinate .opposite 3 - coordinate .opposite 0), -- ea
  (coordinate .opposite 4 - coordinate .opposite 1), -- fb
  (coordinate .opposite 5 - coordinate .opposite 0), -- ha
  (coordinate .opposite 5 - coordinate .opposite 3), -- he
  ((1 - coordinate .opposite 5) * (coordinate .opposite 4 - coordinate .opposite 12) - k s), -- left_px_S
  (coordinate .opposite 4 - coordinate .opposite 12 - k s), -- left_x_S
  (coordinate .opposite 13 - coordinate .opposite 5 - k s), -- left_y_S
  ((1 - coordinate .opposite 2) * (coordinate .opposite 3 - coordinate .opposite 9) - k (3*s)), -- right_py_Q
  (coordinate .opposite 8 - coordinate .opposite 2 - k (3*s)), -- right_x_Q
  (coordinate .opposite 3 - coordinate .opposite 9 - k (3*s)), -- right_y_Q
  (coordinate .opposite 8 + coordinate .opposite 9 - k (4*s+s)), -- up_Q
  (coordinate .opposite 12 + coordinate .opposite 13 - k (4*s+s))] -- up_S

private def termsOpposite : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SidePairCases/Opposite.txt"

/-- The manuscript's 71 terms give a contradiction. -/
theorem rowOpposite_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsOpposite, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsOpposite termsOpposite (by decide +kernel) z hz h

def factorsAC : List Expr := [
  triangleFactor .top 3 4 7 false 3, -- C_CEQ_1
  pentagonFactor .top 6 3 4 1, -- F5_PCQEH_X
  boxFactor .top 0, -- L0
  boxFactor .top 1, -- L1
  boxFactor .top 10, -- L10
  boxFactor .top 11, -- L11
  boxFactor .top 14, -- L14
  boxFactor .top 16, -- L16
  boxFactor .top 17, -- L17
  boxFactor .top 18, -- L18
  boxFactor .top 19, -- L19
  boxFactor .top 2, -- L2
  boxFactor .top 21, -- L21
  boxFactor .top 24, -- L24
  boxFactor .top 25, -- L25
  boxFactor .top 26, -- L26
  boxFactor .top 27, -- L27
  boxFactor .top 3, -- L3
  boxFactor .top 4, -- L4
  boxFactor .top 5, -- L5
  boxFactor .top 6, -- L6
  boxFactor .top 7, -- L7
  boxFactor .top 8, -- L8
  boxFactor .top 9, -- L9
  (coordinate .top 0 * coordinate .top 2 - coordinate .top 1 * coordinate .top 5), -- Order_ac
  triangleFactor .top 0 2 1 true 1, -- T_ABH+
  triangleFactor .top 0 2 6 true 1, -- T_ABP+
  triangleFactor .top 0 4 1 true 1, -- T_AEH+
  triangleFactor .top 0 4 9 true 1, -- T_AES+
  triangleFactor .top 0 5 1 true 1, -- T_AFH+
  triangleFactor .top 2 3 5 true 1, -- T_BCF+
  triangleFactor .top 2 3 7 true 1, -- T_BCQ+
  triangleFactor .top 3 4 9 true 1, -- T_CES+
  triangleFactor .top 3 1 6 true 1, -- T_CHP+
  triangleFactor .top 4 5 1 true 1, -- T_EFH+
  triangleFactor .top 4 5 9 false 1, -- T_EFS-
  triangleFactor .top 4 1 9 false 1, -- T_EHS-
  triangleFactor .top 5 1 9 true 1, -- T_FHS+
  ((1 - coordinate .top 3) * (1 - coordinate .top 4) - k s), -- TopCount
  (coordinate .top 5 * coordinate .top 2 - k (135501/250000)), -- Vlow
  (coordinate .top 2 - coordinate .top 4), -- cf
  (coordinate .top 3 - coordinate .top 0), -- ea
  (coordinate .top 4 - coordinate .top 1), -- fb
  (coordinate .top 5 - coordinate .top 0), -- ha
  (coordinate .top 5 - coordinate .top 3), -- he
  ((1 - coordinate .top 2) * (coordinate .top 3 - coordinate .top 9) - k (3*s)), -- right_py_Q
  (coordinate .top 8 - coordinate .top 2 - k (3*s)), -- right_x_Q
  (coordinate .top 10 - coordinate .top 2 - k (s)), -- right_x_R
  (coordinate .top 3 - coordinate .top 9 - k (3*s)), -- right_y_Q
  ((1 - coordinate .top 3) * (coordinate .top 12 - coordinate .top 4) - k s), -- top_px_S
  ((1 - coordinate .top 4) * (coordinate .top 13 - coordinate .top 3) - k s), -- top_py_S
  (coordinate .top 12 - coordinate .top 4 - k s), -- top_x_S
  (coordinate .top 13 - coordinate .top 3 - k s), -- top_y_S
  (coordinate .top 8 + coordinate .top 9 - k (135501/250000+s)), -- up_Q
  (coordinate .top 12 + coordinate .top 13 - k (135501/250000+s))] -- up_S

private def termsAC : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SidePairCases/AC.txt"

/-- The manuscript's 109 terms give a contradiction. -/
theorem rowAC_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsAC, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsAC termsAC (by decide +kernel) z hz h

def factorsBH : List Expr := [
  triangleFactor .top 0 3 1 true 3, -- C_ACH_1
  triangleFactor .top 3 4 7 false 3, -- C_CEQ_1
  (coordinate .top 5 * coordinate .top 1 * (coordinate .top 2 - coordinate .top 1) - k s * (coordinate .top 2 + coordinate .top 1)), -- Central_bh
  boxFactor .top 0, -- L0
  boxFactor .top 1, -- L1
  boxFactor .top 10, -- L10
  boxFactor .top 11, -- L11
  boxFactor .top 17, -- L17
  boxFactor .top 18, -- L18
  boxFactor .top 2, -- L2
  boxFactor .top 21, -- L21
  boxFactor .top 25, -- L25
  boxFactor .top 27, -- L27
  boxFactor .top 3, -- L3
  boxFactor .top 4, -- L4
  boxFactor .top 5, -- L5
  boxFactor .top 6, -- L6
  boxFactor .top 7, -- L7
  boxFactor .top 8, -- L8
  boxFactor .top 9, -- L9
  (coordinate .top 1 * coordinate .top 5 - coordinate .top 0 * coordinate .top 2), -- Order_bh
  (coordinate .top 3 * (1 - coordinate .top 1) - k ((149/20)*s)), -- Right_support
  triangleFactor .top 0 2 3 true 1, -- T_ABC+
  triangleFactor .top 0 2 1 true 1, -- T_ABH+
  triangleFactor .top 2 3 7 true 1, -- T_BCQ+
  triangleFactor .top 2 4 9 true 1, -- T_BES+
  triangleFactor .top 3 4 9 true 1, -- T_CES+
  triangleFactor .top 4 5 1 true 1, -- T_EFH+
  triangleFactor .top 4 5 9 false 1, -- T_EFS-
  triangleFactor .top 5 1 9 true 1, -- T_FHS+
  (coordinate .top 5 * coordinate .top 2 - k (135501/250000)), -- Vlow
  (coordinate .top 2 - coordinate .top 4), -- cf
  (coordinate .top 4 - coordinate .top 1), -- fb
  (coordinate .top 5 - coordinate .top 3), -- he
  ((1 - coordinate .top 2) * (coordinate .top 3 - coordinate .top 9) - k (3*s)), -- right_py_Q
  (coordinate .top 8 - coordinate .top 2 - k (3*s)), -- right_x_Q
  (coordinate .top 3 - coordinate .top 9 - k (3*s)), -- right_y_Q
  (coordinate .top 3 - coordinate .top 11 - k (s)), -- right_y_R
  ((1 - coordinate .top 3) * (coordinate .top 12 - coordinate .top 4) - k s), -- top_px_S
  (coordinate .top 12 - coordinate .top 4 - k s), -- top_x_S
  (coordinate .top 8 + coordinate .top 9 - k (135501/250000+s)), -- up_Q
  (coordinate .top 10 + coordinate .top 11 - k (135501/250000+s))] -- up_R

private def termsBH : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SidePairCases/BH.txt"

/-- The manuscript's 75 terms give a contradiction. -/
theorem rowBH_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ E ∈ factorsBH, 0 ≤ E.eval z) : False :=
  TableCertificate.row_false factorsBH termsBH (by decide +kernel) z hz h

end Heilbronn.Ten.SixBoundary.SidePairCases
