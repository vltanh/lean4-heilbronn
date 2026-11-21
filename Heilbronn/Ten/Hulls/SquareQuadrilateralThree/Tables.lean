module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Factors
meta import Heilbronn.Common.DataReader

/-! The ten sums printed in `n10/hand/SQUARE_QUADRILATERAL_THREE.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SquareQuadrilateralThree

open Cert Cert.Expr QuadrilateralThree

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The connectors in the mesh on the upper triangle. -/
def connectorFactor (p : Pattern) (x y z : ℕ) : Expr :=
  tri p 0 z y .square + tri p 2 x z .square + tri p 3 y x .square -
    k ((J - 4) * Threshold.square.rat)

/-- The remainder of the upper triangle after deleting an ear. -/
def earFactor (p : Pattern) (i j l : ℕ) : Expr :=
  tri p 0 2 3 .square - tri p i j l .square - k ((J - 1) * Threshold.square.rat)

/-- The spread across AP in the subquadrilateral ABPD. -/
def spreadFactor : Expr :=
  tri .adjacent 0 1 4 .square + tri .adjacent 0 4 3 .square -
    k (6 * Threshold.square.rat) +
    (tri .adjacent 4 5 6 .square - tri .adjacent 0 5 6 .square)

/-- The factors in the manuscript's row S. -/
def factorsS : List Expr := [
  triangleFactor .same true 0 1 5 .square, -- ABQ+
  triangleFactor .same true 0 1 6 .square, -- ABR+
  triangleFactor .same false 0 3 5 .square, -- ADQ-
  triangleFactor .same false 0 3 6 .square, -- ADR-
  triangleFactor .same true 1 2 6 .square, -- BCR+
  triangleFactor .same true 2 3 4 .square, -- CDP+
  triangleFactor .same true 2 5 6 .square, -- CQR+
  occupancyFactor .same [0, 1, 2, 5] true 1 .square, -- C_ABCQ_1
  occupancyFactor .same [1, 2, 5] true 1 .square, -- C_BCQ_1
  occupancyFactor .same [2, 3, 5, 6] true 1 .square, -- C_CDQR_1
  triangleFactor .same true 3 5 6 .square, -- DQR+
  affineFactor .same 0 .square, -- L0
  affineFactor .same 1 .square, -- L1
  affineFactor .same 10 .square, -- L10
  affineFactor .same 11 .square, -- L11
  affineFactor .same 12 .square, -- L12
  affineFactor .same 14 .square, -- L14
  affineFactor .same 15 .square, -- L15
  affineFactor .same 2 .square, -- L2
  affineFactor .same 3 .square, -- L3
  affineFactor .same 8 .square, -- L8
  affineFactor .same 9 .square, -- L9
  earFactor .same 0 2 6, -- M_ACR
  earFactor .same 3 0 5, -- M_DAQ
  connectorFactor .same 4 5 6, -- M_connectors
  triangleFactor .same true 4 5 6 .square] -- PQR+

private def weightsS : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/S.txt"

/-- The 32 printed terms in row S give a contradiction. -/
theorem rowS_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsS, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsS weightsS (by decide +kernel) z hz h

/-- The factors in the manuscript's row A1. -/
def factorsA1 : List Expr := [
  occupancyFactor .adjacent [0, 3, 6] false 1 .square, -- C_ADR_1
  occupancyFactor .adjacent [1, 2, 6] true 2 .square] -- C_BCR_2

private def weightsA1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/A1.txt"

/-- The 2 printed terms in row A1 give a contradiction. -/
theorem rowA1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA1, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA1 weightsA1 (by decide +kernel) z hz h

/-- The factors in the manuscript's row A2P. -/
def factorsA2P : List Expr := [
  triangleFactor .adjacent false 0 4 5 .square, -- APQ-
  triangleFactor .adjacent true 2 3 4 .square, -- CDP+
  occupancyFactor .adjacent [0, 1, 4, 3] true 2 .square, -- C_ABPD_2
  occupancyFactor .adjacent [0, 1, 4, 6] true 1 .square, -- C_ABPR_1
  occupancyFactor .adjacent [0, 1, 4] true 1 .square, -- C_ABP_1
  occupancyFactor .adjacent [0, 2, 4, 6] true 1 .square, -- C_ACPR_1
  occupancyFactor .adjacent [0, 2, 4] true 1 .square, -- C_ACP_1
  affineFactor .adjacent 1 .square, -- L1
  affineFactor .adjacent 3 .square, -- L3
  spreadFactor] -- S_ABPD_AP+

private def weightsA2P : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/A2P.txt"

/-- The 8 printed terms in row A2P give a contradiction. -/
theorem rowA2P_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA2P, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA2P weightsA2P (by decide +kernel) z hz h

/-- The factors in the manuscript's row A2M. -/
def factorsA2M : List Expr := [
  triangleFactor .adjacent true 0 1 5 .square, -- ABQ+
  triangleFactor .adjacent true 0 2 3 .square, -- ACD+
  triangleFactor .adjacent false 0 3 4 .square, -- ADP-
  triangleFactor .adjacent false 0 3 6 .square, -- ADR-
  triangleFactor .adjacent true 0 4 6 .square, -- APR+
  triangleFactor .adjacent true 1 2 4 .square, -- BCP+
  triangleFactor .adjacent true 1 2 5 .square, -- BCQ+
  triangleFactor .adjacent false 1 4 5 .square, -- BPQ-
  triangleFactor .adjacent true 2 3 4 .square, -- CDP+
  triangleFactor .adjacent false 2 5 6 .square, -- CQR-
  occupancyFactor .adjacent [0, 1, 2, 4] true 1 .square, -- C_ABCP_1
  occupancyFactor .adjacent [0, 1, 2, 6] true 1 .square, -- C_ABCR_1
  occupancyFactor .adjacent [0, 1, 5, 3] true 1 .square, -- C_ABQD_1
  occupancyFactor .adjacent [0, 2, 6] true 1 .square, -- C_ACR_1
  occupancyFactor .adjacent [1, 2, 4] true 1 .square, -- C_BCP_1
  occupancyFactor .adjacent [2, 3, 5] true 1 .square, -- C_CDQ_1
  occupancyFactor .adjacent [2, 3, 6] true 1 .square, -- C_CDR_1
  triangleFactor .adjacent false 3 4 5 .square, -- DPQ-
  triangleFactor .adjacent false 3 4 6 .square, -- DPR-
  triangleFactor .adjacent false 3 5 6 .square, -- DQR-
  affineFactor .adjacent 0 .square, -- L0
  affineFactor .adjacent 1 .square, -- L1
  affineFactor .adjacent 10 .square, -- L10
  affineFactor .adjacent 11 .square, -- L11
  affineFactor .adjacent 12 .square, -- L12
  affineFactor .adjacent 13 .square, -- L13
  affineFactor .adjacent 14 .square, -- L14
  affineFactor .adjacent 15 .square, -- L15
  affineFactor .adjacent 2 .square, -- L2
  affineFactor .adjacent 3 .square, -- L3
  affineFactor .adjacent 4 .square, -- L4
  affineFactor .adjacent 5 .square, -- L5
  affineFactor .adjacent 6 .square, -- L6
  affineFactor .adjacent 7 .square, -- L7
  affineFactor .adjacent 8 .square, -- L8
  earFactor .adjacent 0 2 5] -- M_ACQ

private def weightsA2M : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/A2M.txt"

/-- The 50 printed terms in row A2M give a contradiction. -/
theorem rowA2M_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA2M, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA2M weightsA2M (by decide +kernel) z hz h

/-- The factors in the manuscript's row A3. -/
def factorsA3 : List Expr := [
  triangleFactor .adjacent true 0 1 6 .square, -- ABR+
  occupancyFactor .adjacent [0, 3, 6] false 1 .square] -- C_ADR_1

private def weightsA3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/A3.txt"

/-- The 2 printed terms in row A3 give a contradiction. -/
theorem rowA3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA3, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA3 weightsA3 (by decide +kernel) z hz h

/-- The factors in the manuscript's row O. -/
def factorsO : List Expr := [
  triangleFactor .opposite true 0 1 6 .square, -- ABR+
  occupancyFactor .opposite [2, 3, 6] true 2 .square] -- C_CDR_2

private def weightsO : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/O.txt"

/-- The 2 printed terms in row O give a contradiction. -/
theorem rowO_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsO, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsO weightsO (by decide +kernel) z hz h

/-- The factors in the manuscript's row T1. -/
def factorsT1 : List Expr := [
  triangleFactor .three true 2 3 4 .square, -- CDP+
  occupancyFactor .three [0, 1, 4] true 2 .square, -- C_ABP_2
  affineFactor .three 17 .square] -- L17

private def weightsT1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/T1.txt"

/-- The 3 printed terms in row T1 give a contradiction. -/
theorem rowT1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT1, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT1 weightsT1 (by decide +kernel) z hz h

/-- The factors in the manuscript's row T2. -/
def factorsT2 : List Expr := [
  triangleFactor .three false 0 3 5 .square, -- ADQ-
  triangleFactor .three true 0 4 5 .square, -- APQ+
  triangleFactor .three false 0 5 6 .square, -- AQR-
  triangleFactor .three true 1 4 6 .square, -- BPR+
  triangleFactor .three false 1 5 6 .square, -- BQR-
  triangleFactor .three true 2 3 4 .square, -- CDP+
  triangleFactor .three true 2 4 6 .square, -- CPR+
  occupancyFactor .three [1, 2, 5] true 1 .square, -- C_BCQ_1
  occupancyFactor .three [1, 3, 5] true 1 .square, -- C_BDQ_1
  occupancyFactor .three [1, 4, 5] true 1 .square, -- C_BPQ_1
  affineFactor .three 10 .square, -- L10
  affineFactor .three 12 .square, -- L12
  affineFactor .three 16 .square, -- L16
  affineFactor .three 17 .square, -- L17
  affineFactor .three 3 .square, -- L3
  affineFactor .three 6 .square, -- L6
  affineFactor .three 7 .square] -- L7

private def weightsT2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/T2.txt"

/-- The 13 printed terms in row T2 give a contradiction. -/
theorem rowT2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT2, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT2 weightsT2 (by decide +kernel) z hz h

/-- The factors in the manuscript's row T3. -/
def factorsT3 : List Expr := [
  triangleFactor .three true 0 1 6 .square, -- ABR+
  triangleFactor .three false 0 3 5 .square, -- ADQ-
  triangleFactor .three true 0 4 5 .square, -- APQ+
  triangleFactor .three false 0 5 6 .square, -- AQR-
  triangleFactor .three true 1 5 6 .square, -- BQR+
  triangleFactor .three true 2 3 4 .square, -- CDP+
  triangleFactor .three true 2 4 5 .square, -- CPQ+
  occupancyFactor .three [0, 1, 4, 3] true 2 .square, -- C_ABPD_2
  occupancyFactor .three [0, 1, 4, 5] true 1 .square, -- C_ABPQ_1
  occupancyFactor .three [0, 1, 5] true 1 .square, -- C_ABQ_1
  occupancyFactor .three [1, 2, 3, 5] true 1 .square, -- C_BCDQ_1
  occupancyFactor .three [2, 3, 5] true 1 .square, -- C_CDQ_1
  triangleFactor .three false 3 4 5 .square, -- DPQ-
  affineFactor .three 0 .square, -- L0
  affineFactor .three 1 .square, -- L1
  affineFactor .three 10 .square, -- L10
  affineFactor .three 11 .square, -- L11
  affineFactor .three 12 .square, -- L12
  affineFactor .three 13 .square, -- L13
  affineFactor .three 15 .square, -- L15
  affineFactor .three 16 .square, -- L16
  affineFactor .three 17 .square, -- L17
  affineFactor .three 2 .square, -- L2
  affineFactor .three 3 .square, -- L3
  affineFactor .three 4 .square, -- L4
  affineFactor .three 6 .square, -- L6
  affineFactor .three 7 .square, -- L7
  affineFactor .three 8 .square, -- L8
  affineFactor .three 9 .square] -- L9

private def weightsT3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/T3.txt"

/-- The 33 printed terms in row T3 give a contradiction. -/
theorem rowT3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT3, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT3 weightsT3 (by decide +kernel) z hz h

/-- The factors in the manuscript's row T4. -/
def factorsT4 : List Expr := [
  triangleFactor .three true 0 1 6 .square, -- ABR+
  triangleFactor .three false 0 3 5 .square, -- ADQ-
  triangleFactor .three true 1 2 4 .square, -- BCP+
  triangleFactor .three false 2 4 5 .square, -- CPQ-
  triangleFactor .three true 2 4 6 .square, -- CPR+
  triangleFactor .three false 3 4 5 .square, -- DPQ-
  affineFactor .three 0 .square, -- L0
  affineFactor .three 16 .square, -- L16
  affineFactor .three 17 .square, -- L17
  affineFactor .three 6 .square] -- L6

private def weightsT4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SquareQuadrilateralThree/T4.txt"

/-- The 8 printed terms in row T4 give a contradiction. -/
theorem rowT4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT4, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT4 weightsT4 (by decide +kernel) z hz h

end Heilbronn.Ten.SquareQuadrilateralThree
