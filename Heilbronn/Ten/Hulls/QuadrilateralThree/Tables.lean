module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Factors
meta import Heilbronn.Common.DataReader

/-! The nine sums printed in `n10/hand/QUADRILATERAL_THREE.md`. -/

@[expose] public section

namespace Heilbronn.Ten.QuadrilateralThree

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The factors in the manuscript's row S. -/
def factorsS : List Expr := [
  triangleFactor .same true 0 1 5, -- ABQ+
  triangleFactor .same true 0 1 6, -- ABR+
  triangleFactor .same true 0 4 5, -- APQ+
  triangleFactor .same false 0 4 6, -- APR-
  triangleFactor .same true 1 2 3, -- BCD+
  triangleFactor .same true 1 2 6, -- BCR+
  triangleFactor .same true 2 3 4, -- CDP+
  triangleFactor .same true 2 3 6, -- CDR+
  triangleFactor .same true 2 4 5, -- CPQ+
  triangleFactor .same true 2 5 6, -- CQR+
  occupancyFactor .same [0, 1, 2, 4] true 1, -- C_ABCP_1
  occupancyFactor .same [0, 1, 2, 5] true 1, -- C_ABCQ_1
  occupancyFactor .same [0, 1, 6, 3] true 1, -- C_ABRD_1
  occupancyFactor .same [0, 2, 4, 5] true 1, -- C_ACPQ_1
  occupancyFactor .same [0, 2, 4] true 1, -- C_ACP_1
  occupancyFactor .same [0, 2, 5] true 1, -- C_ACQ_1
  occupancyFactor .same [0, 3, 6] false 1, -- C_ADR_1
  occupancyFactor .same [0, 6, 4, 3] true 1, -- C_ARPD_1
  occupancyFactor .same [1, 2, 4, 5] true 1, -- C_BCPQ_1
  occupancyFactor .same [2, 3, 5, 6] true 1, -- C_CDQR_1
  occupancyFactor .same [2, 3, 5] true 1, -- C_CDQ_1
  occupancyFactor .same [2, 3, 6] true 1, -- C_CDR_1
  triangleFactor .same false 3 4 5, -- DPQ-
  triangleFactor .same true 3 5 6, -- DQR+
  affineFactor .same 0, -- L0
  affineFactor .same 1, -- L1
  affineFactor .same 10, -- L10
  affineFactor .same 11, -- L11
  affineFactor .same 12, -- L12
  affineFactor .same 13, -- L13
  affineFactor .same 14, -- L14
  affineFactor .same 15, -- L15
  affineFactor .same 2, -- L2
  affineFactor .same 3, -- L3
  affineFactor .same 4, -- L4
  affineFactor .same 5, -- L5
  affineFactor .same 6, -- L6
  affineFactor .same 7, -- L7
  affineFactor .same 8, -- L8
  affineFactor .same 9, -- L9
  triangleFactor .same true 4 5 6] -- PQR+

private def weightsS : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/S.txt"

/-- The 63 printed terms in row S give a contradiction. -/
theorem rowS_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsS, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsS weightsS (by decide +kernel) z hz h

/-- The factors in the manuscript's row A1. -/
def factorsA1 : List Expr := [
  occupancyFactor .adjacent [0, 3, 6] false 1, -- C_ADR_1
  occupancyFactor .adjacent [1, 2, 6] true 2] -- C_BCR_2

private def weightsA1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/A1.txt"

/-- The 2 printed terms in row A1 give a contradiction. -/
theorem rowA1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA1, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA1 weightsA1 (by decide +kernel) z hz h

/-- The factors in the manuscript's row A2. -/
def factorsA2 : List Expr := [
  triangleFactor .adjacent true 0 1 5, -- ABQ+
  triangleFactor .adjacent true 0 2 3, -- ACD+
  triangleFactor .adjacent false 0 3 6, -- ADR-
  triangleFactor .adjacent true 1 5 6, -- BQR+
  triangleFactor .adjacent false 2 5 6, -- CQR-
  occupancyFactor .adjacent [0, 2, 6] true 1, -- C_ACR_1
  occupancyFactor .adjacent [2, 3, 6] true 1, -- C_CDR_1
  affineFactor .adjacent 0, -- L0
  affineFactor .adjacent 1, -- L1
  affineFactor .adjacent 10, -- L10
  affineFactor .adjacent 11, -- L11
  affineFactor .adjacent 12, -- L12
  affineFactor .adjacent 13, -- L13
  affineFactor .adjacent 14, -- L14
  affineFactor .adjacent 15, -- L15
  affineFactor .adjacent 2, -- L2
  affineFactor .adjacent 3, -- L3
  affineFactor .adjacent 8, -- L8
  affineFactor .adjacent 9] -- L9

private def weightsA2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/A2.txt"

/-- The 23 printed terms in row A2 give a contradiction. -/
theorem rowA2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA2, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA2 weightsA2 (by decide +kernel) z hz h

/-- The factors in the manuscript's row A3. -/
def factorsA3 : List Expr := [
  triangleFactor .adjacent true 0 1 6, -- ABR+
  occupancyFactor .adjacent [0, 3, 6] false 1] -- C_ADR_1

private def weightsA3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/A3.txt"

/-- The 2 printed terms in row A3 give a contradiction. -/
theorem rowA3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsA3, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsA3 weightsA3 (by decide +kernel) z hz h

/-- The factors in the manuscript's row O. -/
def factorsO : List Expr := [
  triangleFactor .opposite true 0 1 6, -- ABR+
  occupancyFactor .opposite [2, 3, 6] true 2] -- C_CDR_2

private def weightsO : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/O.txt"

/-- The 2 printed terms in row O give a contradiction. -/
theorem rowO_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsO, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsO weightsO (by decide +kernel) z hz h

/-- The factors in the manuscript's row T1. -/
def factorsT1 : List Expr := [
  triangleFactor .three true 2 3 4, -- CDP+
  occupancyFactor .three [0, 1, 4] true 2, -- C_ABP_2
  affineFactor .three 17] -- L17

private def weightsT1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/T1.txt"

/-- The 3 printed terms in row T1 give a contradiction. -/
theorem rowT1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT1, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT1 weightsT1 (by decide +kernel) z hz h

/-- The factors in the manuscript's row T2. -/
def factorsT2 : List Expr := [
  triangleFactor .three false 0 3 5, -- ADQ-
  triangleFactor .three true 0 4 5, -- APQ+
  triangleFactor .three false 0 5 6, -- AQR-
  triangleFactor .three true 1 4 6, -- BPR+
  triangleFactor .three false 1 5 6, -- BQR-
  triangleFactor .three true 2 3 4, -- CDP+
  triangleFactor .three true 2 4 6, -- CPR+
  occupancyFactor .three [1, 2, 5] true 1, -- C_BCQ_1
  occupancyFactor .three [1, 3, 5] true 1, -- C_BDQ_1
  occupancyFactor .three [1, 4, 5] true 1, -- C_BPQ_1
  affineFactor .three 10, -- L10
  affineFactor .three 12, -- L12
  affineFactor .three 16, -- L16
  affineFactor .three 17, -- L17
  affineFactor .three 3, -- L3
  affineFactor .three 6, -- L6
  affineFactor .three 7] -- L7

private def weightsT2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/T2.txt"

/-- The 13 printed terms in row T2 give a contradiction. -/
theorem rowT2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT2, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT2 weightsT2 (by decide +kernel) z hz h

/-- The factors in the manuscript's row T3. -/
def factorsT3 : List Expr := [
  triangleFactor .three true 0 1 2, -- ABC+
  triangleFactor .three true 0 1 6, -- ABR+
  triangleFactor .three false 0 3 5, -- ADQ-
  triangleFactor .three false 0 3 6, -- ADR-
  triangleFactor .three true 1 5 6, -- BQR+
  triangleFactor .three true 2 3 4, -- CDP+
  triangleFactor .three true 2 3 5, -- CDQ+
  triangleFactor .three true 2 4 5, -- CPQ+
  occupancyFactor .three [0, 1, 5] true 1, -- C_ABQ_1
  occupancyFactor .three [2, 3, 5] true 1, -- C_CDQ_1
  affineFactor .three 0, -- L0
  affineFactor .three 1, -- L1
  affineFactor .three 10, -- L10
  affineFactor .three 11, -- L11
  affineFactor .three 12, -- L12
  affineFactor .three 13, -- L13
  affineFactor .three 14, -- L14
  affineFactor .three 16, -- L16
  affineFactor .three 17, -- L17
  affineFactor .three 2, -- L2
  affineFactor .three 3, -- L3
  affineFactor .three 4, -- L4
  affineFactor .three 6, -- L6
  affineFactor .three 7, -- L7
  affineFactor .three 8, -- L8
  affineFactor .three 9] -- L9

private def weightsT3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/T3.txt"

/-- The 23 printed terms in row T3 give a contradiction. -/
theorem rowT3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT3, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT3 weightsT3 (by decide +kernel) z hz h

/-- The factors in the manuscript's row T4. -/
def factorsT4 : List Expr := [
  triangleFactor .three true 0 1 6, -- ABR+
  triangleFactor .three false 0 3 5, -- ADQ-
  triangleFactor .three true 1 2 4, -- BCP+
  triangleFactor .three false 2 4 5, -- CPQ-
  triangleFactor .three true 2 4 6, -- CPR+
  triangleFactor .three false 3 4 5, -- DPQ-
  affineFactor .three 0, -- L0
  affineFactor .three 16, -- L16
  affineFactor .three 17, -- L17
  affineFactor .three 6] -- L6

private def weightsT4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/QuadrilateralThree/T4.txt"

/-- The 8 printed terms in row T4 give a contradiction. -/
theorem rowT4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT4, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsT4 weightsT4 (by decide +kernel) z hz h

end Heilbronn.Ten.QuadrilateralThree
