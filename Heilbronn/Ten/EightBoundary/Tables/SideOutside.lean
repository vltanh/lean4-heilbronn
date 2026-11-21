module

public import Heilbronn.Ten.EightBoundary.Tables.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of `n10/hand/N8_SIDE_OUTSIDE.md`.
The geometry must supply nonnegativity of each named factor. -/

@[expose] public section

namespace Heilbronn.Ten.EightBoundary.Tables.SideOutside

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The factors used in the manuscript's row D1, in data-file index order. -/
def factorsD1 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 7 8, -- BHO+
  triangleFactor true 2 3 4, -- CDE+
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 1, 7] 1, -- C_ABH_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 0 8, -- HAO+
  affineFactor .sameSide 0, -- L0
  affineFactor .sameSide 10, -- L10
  affineFactor .sameSide 11, -- L11
  affineFactor .sameSide 12, -- L12
  affineFactor .sameSide 13, -- L13
  affineFactor .sameSide 15, -- L15
  affineFactor .sameSide 16, -- L16
  affineFactor .sameSide 17, -- L17
  affineFactor .sameSide 18, -- L18
  affineFactor .sameSide 19, -- L19
  affineFactor .sameSide 2, -- L2
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 9] -- L9

private def weightsD1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D1.txt"

/-- The 70 printed terms in row D1 give a contradiction. -/
theorem rowD1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD1, 0 ≤ e.eval z) : False :=
  row_false factorsD1 weightsD1 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D2, in data-file index order. -/
def factorsD2 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 6 8, -- AGO-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor false 1 7 8, -- BHO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 7 8, -- CHO+
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 1, 6] 1, -- C_ABG_1
  occupancyFactor [1, 6, 7] 1, -- C_BGH_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 7 0 8, -- HAO+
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
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 35, -- L35
  affineFactor .sameSide 4, -- L4
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 9] -- L9

private def weightsD2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D2.txt"

/-- The 121 printed terms in row D2 give a contradiction. -/
theorem rowD2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD2, 0 ≤ e.eval z) : False :=
  row_false factorsD2 weightsD2 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D3, in data-file index order. -/
def factorsD3 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 5 8, -- BFO+
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 6 8, -- CGO+
  triangleFactor true 2 7 8, -- CHO+
  occupancyFactor [2, 3, 4, 5] 1, -- C_CDEF_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 6 7 8, -- GHO+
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
  affineFactor .sameSide 24, -- L24
  affineFactor .sameSide 25, -- L25
  affineFactor .sameSide 26, -- L26
  affineFactor .sameSide 27, -- L27
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 35, -- L35
  affineFactor .sameSide 4, -- L4
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 9] -- L9

private def weightsD3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D3.txt"

/-- The 100 printed terms in row D3 give a contradiction. -/
theorem rowD3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD3, 0 ≤ e.eval z) : False :=
  row_false factorsD3 weightsD3 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D4, in data-file index order. -/
def factorsD4 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor true 0 4 9, -- AEP+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor false 0 8 9, -- AOP-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 6 8, -- CGO+
  triangleFactor true 2 7 8, -- CHO+
  occupancyFactor [0, 4, 5, 6] 2, -- C_AEFG_2
  occupancyFactor [0, 4, 5] 1, -- C_AEF_1
  occupancyFactor [0, 4, 7] 2, -- C_AEH_2
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 4 9, -- DEP+
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor false 3 8 9, -- DOP-
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 5 7 8, -- FHO+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 0 8, -- HAO+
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
  affineFactor .sameSide 8, -- L8
  affineFactor .sameSide 9] -- L9

private def weightsD4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D4.txt"

/-- The 185 printed terms in row D4 give a contradiction. -/
theorem rowD4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD4, 0 ≤ e.eval z) : False :=
  row_false factorsD4 weightsD4 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D5, in data-file index order. -/
def factorsD5 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 2 4, -- ACE+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 2 8, -- BCO+
  triangleFactor true 1 5 7, -- BFH+
  triangleFactor true 1 5 8, -- BFO+
  triangleFactor true 1 5 9, -- BFP+
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 7 8, -- CHO+
  occupancyFactor [0, 1, 4, 5] 1, -- C_ABEF_1
  occupancyFactor [0, 1, 5] 1, -- C_ABF_1
  occupancyFactor [0, 2, 4, 5] 1, -- C_ACEF_1
  occupancyFactor [0, 2, 4, 7] 2, -- C_ACEH_2
  occupancyFactor [0, 4, 5, 7] 1, -- C_AEFH_1
  occupancyFactor [1, 2, 6, 7] 1, -- C_BCGH_1
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor false 3 7 9, -- DHP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 7, -- EFH+
  triangleFactor true 4 5 8, -- EFO+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 5 7 8, -- FHO+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 0 9, -- HAP+
  capFactor 0 1 4, -- K_ABE
  capFactor 0 1 5, -- K_ABF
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
  affineFactor .sameSide 29, -- L29
  affineFactor .sameSide 3, -- L3
  affineFactor .sameSide 30, -- L30
  affineFactor .sameSide 31, -- L31
  affineFactor .sameSide 32, -- L32
  affineFactor .sameSide 33, -- L33
  affineFactor .sameSide 34, -- L34
  affineFactor .sameSide 35, -- L35
  affineFactor .sameSide 36, -- L36
  affineFactor .sameSide 38, -- L38
  affineFactor .sameSide 39, -- L39
  affineFactor .sameSide 4, -- L4
  affineFactor .sameSide 5, -- L5
  affineFactor .sameSide 6, -- L6
  affineFactor .sameSide 7, -- L7
  affineFactor .sameSide 9, -- L9
  spreadFactor [0, 2, 4, 7] 0 4 true (29 / 5)] -- R_ACEH_AE

private def weightsD5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D5.txt"

/-- The 138 printed terms in row D5 give a contradiction. -/
theorem rowD5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD5, 0 ≤ e.eval z) : False :=
  row_false factorsD5 weightsD5 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D6, in data-file index order. -/
def factorsD6 : List Expr := [
  triangleFactor true 0 1 5, -- ABF+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor false 0 5 9, -- AFP-
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor false 1 5 9, -- BFP-
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 3 8, -- CDO+
  triangleFactor true 2 3 9, -- CDP+
  triangleFactor true 2 6 7, -- CGH+
  triangleFactor false 2 6 9, -- CGP-
  triangleFactor true 2 7 8, -- CHO+
  triangleFactor false 2 7 9, -- CHP-
  occupancyFactor [0, 1, 4] 1, -- C_ABE_1
  occupancyFactor [0, 1, 5, 6] 1, -- C_ABFG_1
  occupancyFactor [0, 2, 7] 1, -- C_ACH_1
  occupancyFactor [0, 3, 6] 2, -- C_ADG_2
  occupancyFactor [0, 5, 7] 1, -- C_AFH_1
  occupancyFactor [1, 2, 6, 7] 1, -- C_BCGH_1
  occupancyFactor [1, 4, 5] 1, -- C_BEF_1
  occupancyFactor [1, 4, 7] 2, -- C_BEH_2
  occupancyFactor [2, 3, 6] 1, -- C_CDG_1
  occupancyFactor [3, 6, 7] 1, -- C_DGH_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 6 9, -- DGP+
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor false 3 7 9, -- DHP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 8, -- EFO+
  triangleFactor true 4 5 9, -- EFP+
  triangleFactor true 6 7 8, -- GHO+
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
  affineFactor .sameSide 9] -- L9

private def weightsD6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D6.txt"

/-- The 112 printed terms in row D6 give a contradiction. -/
theorem rowD6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD6, 0 ≤ e.eval z) : False :=
  row_false factorsD6 weightsD6 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D7, in data-file index order. -/
def factorsD7 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 5, -- ABF+
  triangleFactor true 0 1 6, -- ABG+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 1 9, -- ABP+
  triangleFactor true 0 2 8, -- ACO+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor true 1 5 8, -- BFO+
  triangleFactor false 1 5 9, -- BFP-
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 6 7, -- CGH+
  triangleFactor true 2 6 8, -- CGO+
  triangleFactor true 2 7 8, -- CHO+
  triangleFactor false 2 7 9, -- CHP-
  occupancyFactor [0, 1, 4, 5] 1, -- C_ABEF_1
  occupancyFactor [0, 1, 4] 1, -- C_ABE_1
  occupancyFactor [0, 5, 7] 1, -- C_AFH_1
  occupancyFactor [1, 2, 5] 1, -- C_BCF_1
  occupancyFactor [1, 4, 5] 1, -- C_BEF_1
  occupancyFactor [1, 4, 6] 2, -- C_BEG_2
  occupancyFactor [3, 5, 6, 7] 1, -- C_DFGH_1
  triangleFactor true 3 4 8, -- DEO+
  triangleFactor true 3 5 9, -- DFP+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor false 3 7 9, -- DHP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 7 8, -- EHO+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 5 7 8, -- FHO+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 8 9, -- HOP+
  capFactor 2 3 6, -- K_CDG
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
  affineFactor .sameSide 9] -- L9

private def weightsD7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D7.txt"

/-- The 194 printed terms in row D7 give a contradiction. -/
theorem rowD7_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD7, 0 ≤ e.eval z) : False :=
  row_false factorsD7 weightsD7 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row D8, in data-file index order. -/
def factorsD8 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor false 1 4 9, -- BEP-
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 3 9, -- CDP+
  triangleFactor true 2 5 9, -- CFP+
  triangleFactor true 2 7 8, -- CHO+
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 9, -- EFP+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 6 7 8, -- GHO+
  affineFactor .sameSide 0, -- L0
  affineFactor .sameSide 1, -- L1
  affineFactor .sameSide 10, -- L10
  affineFactor .sameSide 11, -- L11
  affineFactor .sameSide 12, -- L12
  affineFactor .sameSide 13, -- L13
  affineFactor .sameSide 14, -- L14
  affineFactor .sameSide 15, -- L15
  affineFactor .sameSide 16, -- L16
  affineFactor .sameSide 18, -- L18
  affineFactor .sameSide 19, -- L19
  affineFactor .sameSide 2, -- L2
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
  affineFactor .sameSide 9] -- L9

private def weightsD8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/D8.txt"

/-- The 225 printed terms in row D8 give a contradiction. -/
theorem rowD8_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsD8, 0 ≤ e.eval z) : False :=
  row_false factorsD8 weightsD8 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row T1, in data-file index order. -/
def factorsT1 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 5 9, -- AFP-
  triangleFactor true 0 6 8, -- AGO+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor false 1 7 8, -- BHO-
  triangleFactor true 2 4 5, -- CEF+
  triangleFactor false 2 7 8, -- CHO-
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 6, 7] 1, -- C_AGH_1
  occupancyFactor [3, 4, 5, 6] 1, -- C_DEFG_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 4 9, -- DEP+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor false 3 7 9, -- DHP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 9, -- EFP+
  triangleFactor true 4 7 8, -- EHO+
  triangleFactor true 4 7 9, -- EHP+
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 5 6 8, -- FGO+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 0 8, -- HAO+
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
  affineFactor .sameSide 9] -- L9

private def weightsT1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/T1.txt"

/-- The 234 printed terms in row T1 give a contradiction. -/
theorem rowT1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT1, 0 ≤ e.eval z) : False :=
  row_false factorsT1 weightsT1 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row T2, in data-file index order. -/
def factorsT2 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor false 0 6 8, -- AGO-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 5 9, -- CFP+
  triangleFactor false 2 7 8, -- CHO-
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 9, -- EFP+
  triangleFactor true 4 6 9, -- EGP+
  triangleFactor true 4 7 9, -- EHP+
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
  affineFactor .sameSide 9] -- L9

private def weightsT2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/T2.txt"

/-- The 294 printed terms in row T2 give a contradiction. -/
theorem rowT2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT2, 0 ≤ e.eval z) : False :=
  row_false factorsT2 weightsT2 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row T3, in data-file index order. -/
def factorsT3 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor false 0 6 8, -- AGO-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor true 1 6 8, -- BGO+
  triangleFactor false 1 7 8, -- BHO-
  triangleFactor true 2 4 9, -- CEP+
  triangleFactor false 2 5 9, -- CFP-
  triangleFactor false 2 7 8, -- CHO-
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 5, 6, 7] 1, -- C_AFGH_1
  occupancyFactor [2, 3, 4, 5] 1, -- C_CDEF_1
  occupancyFactor [3, 4, 5, 6] 1, -- C_DEFG_1
  triangleFactor true 3 4 9, -- DEP+
  triangleFactor true 3 5 9, -- DFP+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 9, -- EFP+
  triangleFactor true 4 7 8, -- EHO+
  triangleFactor true 4 7 9, -- EHP+
  triangleFactor true 4 8 9, -- EOP+
  triangleFactor true 5 6 7, -- FGH+
  triangleFactor true 6 7 8, -- GHO+
  triangleFactor true 7 0 8, -- HAO+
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
  affineFactor .sameSide 9] -- L9

private def weightsT3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/T3.txt"

/-- The 300 printed terms in row T3 give a contradiction. -/
theorem rowT3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT3, 0 ≤ e.eval z) : False :=
  row_false factorsT3 weightsT3 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row T4, in data-file index order. -/
def factorsT4 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 4 9, -- AEP+
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor false 0 5 9, -- AFP-
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 6 8, -- AGO-
  triangleFactor false 0 8 9, -- AOP-
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 5 9, -- CFP+
  triangleFactor false 2 7 8, -- CHO-
  occupancyFactor [0, 4, 5] 1, -- C_AEF_1
  occupancyFactor [0, 4, 6] 2, -- C_AEG_2
  occupancyFactor [0, 4, 7] 2, -- C_AEH_2
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 4 9, -- DEP+
  triangleFactor true 3 6 8, -- DGO+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor false 3 7 9, -- DHP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 9, -- EFP+
  triangleFactor true 4 6 8, -- EGO+
  triangleFactor true 4 7 8, -- EHO+
  triangleFactor true 4 7 9, -- EHP+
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
  affineFactor .sameSide 9] -- L9

private def weightsT4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/T4.txt"

/-- The 216 printed terms in row T4 give a contradiction. -/
theorem rowT4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT4, 0 ≤ e.eval z) : False :=
  row_false factorsT4 weightsT4 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row T5, in data-file index order. -/
def factorsT5 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 6, -- ABG+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 1 8, -- ABO+
  triangleFactor true 0 1 9, -- ABP+
  triangleFactor true 0 4 8, -- AEO+
  triangleFactor false 0 4 9, -- AEP-
  triangleFactor true 0 5 8, -- AFO+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 9, -- BEP+
  triangleFactor false 1 6 8, -- BGO-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 3 5, -- CDF+
  triangleFactor true 2 3 8, -- CDO+
  triangleFactor true 2 3 9, -- CDP+
  triangleFactor true 2 5 9, -- CFP+
  triangleFactor false 2 7 8, -- CHO-
  occupancyFactor [0, 1, 4, 5] 1, -- C_ABEF_1
  occupancyFactor [0, 1, 4] 1, -- C_ABE_1
  occupancyFactor [2, 3, 6, 7] 1, -- C_CDGH_1
  occupancyFactor [2, 3, 7] 1, -- C_CDH_1
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor false 3 6 9, -- DGP-
  triangleFactor true 3 7 8, -- DHO+
  triangleFactor false 3 7 9, -- DHP-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 9, -- EFP+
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
  affineFactor .sameSide 9] -- L9

private def weightsT5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/SideOutside/T5.txt"

/-- The 268 printed terms in row T5 give a contradiction. -/
theorem rowT5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsT5, 0 ≤ e.eval z) : False :=
  row_false factorsT5 weightsT5 (by decide +kernel) z hz h

end Heilbronn.Ten.EightBoundary.Tables.SideOutside
