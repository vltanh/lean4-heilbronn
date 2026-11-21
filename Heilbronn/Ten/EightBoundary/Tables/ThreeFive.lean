module

public import Heilbronn.Ten.EightBoundary.Tables.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of `n10/hand/N8_THREE_FIVE.md`.
The geometry must supply nonnegativity of each named factor. -/

@[expose] public section

namespace Heilbronn.Ten.EightBoundary.Tables.ThreeFive

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The factors used in the manuscript's row 1, in data-file index order. -/
def factors1 : List Expr := [
  occupancyFactor [0, 1, 7] 1, -- C_ABH_1
  occupancyFactor [0, 4, 5] 1, -- C_AEF_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 4 8, -- T+AEO
  triangleFactor true 0 4 9, -- T+AEP
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 2 5, -- T+BCF
  triangleFactor true 1 7 8, -- T+BHO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 4 5, -- T+CEF
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 4 8 9] -- T-EOP

private def weights1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/1.txt"

/-- The 106 printed terms in row 1 give a contradiction. -/
theorem row1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  row_false factors1 weights1 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 2, in data-file index order. -/
def factors2 : List Expr := [
  occupancyFactor [3, 4, 7] 1, -- C_DEH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 22, -- L22
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 24, -- L24
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 3 7, -- T+ADH
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 6 8, -- T+DGO
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 4 7 8, -- T+EHO
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor true 7 8 9, -- T+HOP
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 3 7 8, -- T-DHO
  triangleFactor false 4 8 9] -- T-EOP

private def weights2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/2.txt"

/-- The 147 printed terms in row 2 give a contradiction. -/
theorem row2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  row_false factors2 weights2 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 3, in data-file index order. -/
def factors3 : List Expr := [
  occupancyFactor [0, 4, 7] 2, -- C_AEH_2
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 13, -- L13
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 24, -- L24
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 4 7 9, -- T+EHP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor true 7 8 9, -- T+HOP
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 1 7 8, -- T-BHO
  triangleFactor false 4 8 9] -- T-EOP

private def weights3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/3.txt"

/-- The 204 printed terms in row 3 give a contradiction. -/
theorem row3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  row_false factors3 weights3 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 4, in data-file index order. -/
def factors4 : List Expr := [
  occupancyFactor [0, 3, 4, 7] 1, -- C_ADEH_1
  occupancyFactor [0, 6, 7] 1, -- C_AGH_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 13, -- L13
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 24, -- L24
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 3 7, -- T+ADH
  triangleFactor true 0 6 8, -- T+AGO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 7 8, -- T+DHO
  triangleFactor true 4 5 6, -- T+EFG
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 1 7 8, -- T-BHO
  triangleFactor false 4 7 9] -- T-EHP

private def weights4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/4.txt"

/-- The 156 printed terms in row 4 give a contradiction. -/
theorem row4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  row_false factors4 weights4 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 5, in data-file index order. -/
def factors5 : List Expr := [
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 24, -- L24
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  spreadFactor [0, 4, 5, 7] 4 7 true (29 / 5), -- R_AEFH_EH
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 7 8, -- T+CHO
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 4 7 9] -- T-EHP

private def weights5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/5.txt"

/-- The 184 printed terms in row 5 give a contradiction. -/
theorem row5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  row_false factors5 weights5 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 6, in data-file index order. -/
def factors6 : List Expr := [
  occupancyFactor [1, 2, 5, 6] 2, -- C_BCFG_2
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [2, 5, 7] 2, -- C_CFH_2
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 13, -- L13
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 22, -- L22
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  spreadFactor [0, 4, 5, 7] 4 7 true (29 / 5), -- R_AEFH_EH
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 5 9, -- T+CFP
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 3 7 8, -- T+DHO
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor true 7 8 9, -- T+HOP
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 2 7 8, -- T-CHO
  triangleFactor false 4 7 9] -- T-EHP

private def weights6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/6.txt"

/-- The 227 printed terms in row 6 give a contradiction. -/
theorem row6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  row_false factors6 weights6 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 7, in data-file index order. -/
def factors7 : List Expr := [
  occupancyFactor [0, 5, 6, 7] 1, -- C_AFGH_1
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 13, -- L13
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  spreadFactor [2, 4, 5, 7] 2 5 true (29 / 5), -- R_CEFH_CF
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 3 7 8, -- T+DHO
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 2 5 9, -- T-CFP
  triangleFactor false 2 7 8, -- T-CHO
  triangleFactor false 4 7 9] -- T-EHP

private def weights7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/7.txt"

/-- The 190 printed terms in row 7 give a contradiction. -/
theorem row7_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors7, 0 ≤ e.eval z) : False :=
  row_false factors7 weights7 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 8, in data-file index order. -/
def factors8 : List Expr := [
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 5, 6, 7] 1, -- C_AFGH_1
  occupancyFactor [1, 6, 7] 1, -- C_BGH_1
  occupancyFactor [2, 3, 4, 5] 1, -- C_CDEF_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 13, -- L13
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 22, -- L22
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  spreadFactor [0, 4, 5, 7] 0 5 true (29 / 5), -- R_AEFH_AF
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 6 8, -- T+BGO
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 3 7 8, -- T+DHO
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor false 0 6 8, -- T-AGO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 1 7 8, -- T-BHO
  triangleFactor false 2 5 9, -- T-CFP
  triangleFactor false 4 7 9] -- T-EHP

private def weights8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/8.txt"

/-- The 190 printed terms in row 8 give a contradiction. -/
theorem row8_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors8, 0 ≤ e.eval z) : False :=
  row_false factors8 weights8 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 9, in data-file index order. -/
def factors9 : List Expr := [
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [1, 5, 7] 2, -- C_BFH_2
  occupancyFactor [1, 6, 7] 1, -- C_BGH_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 22, -- L22
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 24, -- L24
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  spreadFactor [0, 1, 5, 6] 1 6 true (29 / 5), -- R_ABFG_BG
  spreadFactor [0, 4, 5, 7] 4 7 true (29 / 5), -- R_AEFH_EH
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 5 9, -- T+BFP
  triangleFactor true 1 6 8, -- T+BGO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 3 7 8, -- T+DHO
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor true 6 7 9, -- T+GHP
  triangleFactor false 0 5 9, -- T-AFP
  triangleFactor false 0 6 8, -- T-AGO
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 1 7 8, -- T-BHO
  triangleFactor false 4 7 9] -- T-EHP

private def weights9 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/9.txt"

/-- The 199 printed terms in row 9 give a contradiction. -/
theorem row9_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors9, 0 ≤ e.eval z) : False :=
  row_false factors9 weights9 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 10, in data-file index order. -/
def factors10 : List Expr := [
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 1, 6] 1, -- C_ABG_1
  occupancyFactor [1, 2, 5] 1, -- C_BCF_1
  occupancyFactor [1, 6, 7] 1, -- C_BGH_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .threeFive 0, -- L0
  affineFactor .threeFive 1, -- L1
  affineFactor .threeFive 10, -- L10
  affineFactor .threeFive 11, -- L11
  affineFactor .threeFive 12, -- L12
  affineFactor .threeFive 13, -- L13
  affineFactor .threeFive 14, -- L14
  affineFactor .threeFive 15, -- L15
  affineFactor .threeFive 16, -- L16
  affineFactor .threeFive 17, -- L17
  affineFactor .threeFive 18, -- L18
  affineFactor .threeFive 19, -- L19
  affineFactor .threeFive 2, -- L2
  affineFactor .threeFive 20, -- L20
  affineFactor .threeFive 21, -- L21
  affineFactor .threeFive 23, -- L23
  affineFactor .threeFive 24, -- L24
  affineFactor .threeFive 25, -- L25
  affineFactor .threeFive 26, -- L26
  affineFactor .threeFive 27, -- L27
  affineFactor .threeFive 28, -- L28
  affineFactor .threeFive 29, -- L29
  affineFactor .threeFive 3, -- L3
  affineFactor .threeFive 30, -- L30
  affineFactor .threeFive 31, -- L31
  affineFactor .threeFive 32, -- L32
  affineFactor .threeFive 33, -- L33
  affineFactor .threeFive 34, -- L34
  affineFactor .threeFive 35, -- L35
  affineFactor .threeFive 36, -- L36
  affineFactor .threeFive 37, -- L37
  affineFactor .threeFive 4, -- L4
  affineFactor .threeFive 5, -- L5
  affineFactor .threeFive 6, -- L6
  affineFactor .threeFive 7, -- L7
  affineFactor .threeFive 8, -- L8
  affineFactor .threeFive 9, -- L9
  spreadFactor [0, 4, 5, 7] 4 7 true (29 / 5), -- R_AEFH_EH
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 5 8, -- T+AFO
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 6 8, -- T+BGO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 5 9, -- T+CFP
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 3 7 8, -- T+DHO
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor true 6 7 8, -- T+GHO
  triangleFactor false 0 6 8, -- T-AGO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 0 8 9, -- T-AOP
  triangleFactor false 1 5 9, -- T-BFP
  triangleFactor false 1 7 8, -- T-BHO
  triangleFactor false 4 7 9] -- T-EHP

private def weights10 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/ThreeFive/10.txt"

/-- The 204 printed terms in row 10 give a contradiction. -/
theorem row10_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors10, 0 ≤ e.eval z) : False :=
  row_false factors10 weights10 (by decide +kernel) z hz h

end Heilbronn.Ten.EightBoundary.Tables.ThreeFive
