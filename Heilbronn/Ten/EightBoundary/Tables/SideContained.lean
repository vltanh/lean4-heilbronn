module

public import Heilbronn.Ten.EightBoundary.Tables.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of `n10/hand/N8_SIDE_CONTAINED.md`.
The geometry must supply nonnegativity of each named factor. -/

@[expose] public section

namespace Heilbronn.Ten.EightBoundary.Tables.SideContained

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The factors used in the manuscript's row C, in data-file index order. -/
def factorsC : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor false 0 5 8, -- AFO-
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 8 9, -- AOP-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 3 9, -- CDP+
  triangleFactor true 2 5 9, -- CFP+
  triangleFactor false 3 8 9, -- DOP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 8 9, -- HOP+
  affineFactor .sameSide 0, -- L0
  affineFactor .sameSide 1, -- L1
  affineFactor .sameSide 10, -- L10
  affineFactor .sameSide 11, -- L11
  affineFactor .sameSide 12, -- L12
  affineFactor .sameSide 13, -- L13
  affineFactor .sameSide 14, -- L14
  affineFactor .sameSide 15, -- L15
  affineFactor .sameSide 16, -- L16
  affineFactor .sameSide 17, -- L17
  affineFactor .sameSide 18, -- L18
  affineFactor .sameSide 19, -- L19
  affineFactor .sameSide 2, -- L2
  affineFactor .sameSide 20, -- L20
  affineFactor .sameSide 21, -- L21
  affineFactor .sameSide 22, -- L22
  affineFactor .sameSide 23, -- L23
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 28, -- L28
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 35, -- L35
  affineFactor .sameSide 36, -- L36
  affineFactor .sameSide 37, -- L37
  affineFactor .sameSide 38, -- L38
  affineFactor .sameSide 39, -- L39
  affineFactor .sameSide 4, -- L4
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 7, -- L7
  affineFactor .sameSide 8, -- L8
  affineFactor .sameSide 9, -- L9
  spreadFactor [0, 1, 4, 5] 1 5 true 6] -- S

private def weightsC : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideContained/C.txt"

/-- The 262 printed terms in row C give a contradiction. -/
theorem rowC_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsC, 0 ≤ e.eval z) : False :=
  row_false factorsC weightsC (by decide +kernel) z hz h

/-- The factors used in the manuscript's row E, in data-file index order. -/
def factorsE : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 1 9, -- ABP+
  triangleFactor true 0 3 9, -- ADP+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor false 0 5 8, -- AFO-
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 8 9, -- AOP-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 2 9, -- BCP+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor false 1 5 9, -- BFP-
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor true 1 7 8, -- BHO+
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor false 2 7 9, -- CHP-
  triangleFactor true 3 4 9, -- DEP+
  triangleFactor false 3 8 9, -- DOP-
  triangleFactor true 4 7 9, -- EHP+
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  occupancyFactor [0, 1, 4, 7] 2, -- HABEH_2
  occupancyFactor [0, 1, 6, 7] 1, -- HABGH_1
  occupancyFactor [0, 1, 7] 1, -- HABH_1
  occupancyFactor [0, 3, 4, 7] 2, -- HADEH_2
  occupancyFactor [0, 3, 4] 1, -- HADE_1
  occupancyFactor [0, 3, 7] 1, -- HADH_1
  triangleFactor true 7 0 8, -- HAO+
  capFactor 0 4 5, -- K
  affineFactor .sameSide 0, -- L0
  affineFactor .sameSide 1, -- L1
  affineFactor .sameSide 10, -- L10
  affineFactor .sameSide 11, -- L11
  affineFactor .sameSide 12, -- L12
  affineFactor .sameSide 14, -- L14
  affineFactor .sameSide 15, -- L15
  affineFactor .sameSide 16, -- L16
  affineFactor .sameSide 17, -- L17
  affineFactor .sameSide 18, -- L18
  affineFactor .sameSide 19, -- L19
  affineFactor .sameSide 2, -- L2
  affineFactor .sameSide 20, -- L20
  affineFactor .sameSide 21, -- L21
  affineFactor .sameSide 22, -- L22
  affineFactor .sameSide 23, -- L23
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 28, -- L28
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 36, -- L36
  affineFactor .sameSide 37, -- L37
  affineFactor .sameSide 38, -- L38
  affineFactor .sameSide 39, -- L39
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 7, -- L7
  affineFactor .sameSide 8, -- L8
  affineFactor .sameSide 9, -- L9
  spreadFactor [0, 1, 4, 5] 1 5 true 6] -- S

private def weightsE : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideContained/E.txt"

/-- The 140 printed terms in row E give a contradiction. -/
theorem rowE_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsE, 0 ≤ e.eval z) : False :=
  row_false factorsE weightsE (by decide +kernel) z hz h

/-- The factors used in the manuscript's row R-, in data-file index order. -/
def factorsRNeg : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor false 0 5 8, -- AFO-
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 8 9, -- AOP-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor false 1 7 8, -- BHO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor false 2 5 9, -- CFP-
  triangleFactor true 3 4 9, -- DEP+
  triangleFactor true 3 5 9, -- DFP+
  triangleFactor false 3 8 9, -- DOP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  occupancyFactor [0, 3, 5] 2, -- HADF_2
  triangleFactor true 7 0 8, -- HAO+
  occupancyFactor [1, 4, 7] 2, -- HBEH_2
  triangleFactor true 7 8 9, -- HOP+
  affineFactor .sameSide 0, -- L0
  affineFactor .sameSide 1, -- L1
  affineFactor .sameSide 10, -- L10
  affineFactor .sameSide 11, -- L11
  affineFactor .sameSide 12, -- L12
  affineFactor .sameSide 13, -- L13
  affineFactor .sameSide 14, -- L14
  affineFactor .sameSide 15, -- L15
  affineFactor .sameSide 16, -- L16
  affineFactor .sameSide 17, -- L17
  affineFactor .sameSide 18, -- L18
  affineFactor .sameSide 19, -- L19
  affineFactor .sameSide 2, -- L2
  affineFactor .sameSide 20, -- L20
  affineFactor .sameSide 21, -- L21
  affineFactor .sameSide 22, -- L22
  affineFactor .sameSide 23, -- L23
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 28, -- L28
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 36, -- L36
  affineFactor .sameSide 37, -- L37
  affineFactor .sameSide 38, -- L38
  affineFactor .sameSide 39, -- L39
  affineFactor .sameSide 4, -- L4
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 7, -- L7
  affineFactor .sameSide 8, -- L8
  affineFactor .sameSide 9, -- L9
  spreadFactor [0, 1, 4, 5] 1 5 true 6] -- S

private def weightsRNeg : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideContained/RNeg.txt"

/-- The 182 printed terms in row R- give a contradiction. -/
theorem rowRNeg_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsRNeg, 0 ≤ e.eval z) : False :=
  row_false factorsRNeg weightsRNeg (by decide +kernel) z hz h

/-- The factors used in the manuscript's row R+, in data-file index order. -/
def factorsRPos : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor false 0 5 8, -- AFO-
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 8 9, -- AOP-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor false 1 5 9, -- BFP-
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor false 1 7 8, -- BHO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 5 9, -- CFP+
  triangleFactor false 3 8 9, -- DOP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 7 0 8, -- HAO+
  occupancyFactor [1, 4, 7] 2, -- HBEH_2
  triangleFactor true 7 8 9, -- HOP+
  affineFactor .sameSide 0, -- L0
  affineFactor .sameSide 1, -- L1
  affineFactor .sameSide 10, -- L10
  affineFactor .sameSide 11, -- L11
  affineFactor .sameSide 12, -- L12
  affineFactor .sameSide 13, -- L13
  affineFactor .sameSide 14, -- L14
  affineFactor .sameSide 15, -- L15
  affineFactor .sameSide 16, -- L16
  affineFactor .sameSide 17, -- L17
  affineFactor .sameSide 18, -- L18
  affineFactor .sameSide 19, -- L19
  affineFactor .sameSide 2, -- L2
  affineFactor .sameSide 20, -- L20
  affineFactor .sameSide 21, -- L21
  affineFactor .sameSide 22, -- L22
  affineFactor .sameSide 23, -- L23
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 28, -- L28
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 35, -- L35
  affineFactor .sameSide 36, -- L36
  affineFactor .sameSide 37, -- L37
  affineFactor .sameSide 38, -- L38
  affineFactor .sameSide 39, -- L39
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 7, -- L7
  affineFactor .sameSide 8, -- L8
  affineFactor .sameSide 9, -- L9
  spreadFactor [0, 1, 4, 5] 1 5 true 6] -- S

private def weightsRPos : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideContained/RPos.txt"

/-- The 283 printed terms in row R+ give a contradiction. -/
theorem rowRPos_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsRPos, 0 ≤ e.eval z) : False :=
  row_false factorsRPos weightsRPos (by decide +kernel) z hz h

end Heilbronn.Ten.EightBoundary.Tables.SideContained
