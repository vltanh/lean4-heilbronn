module

public import Heilbronn.Ten.EightBoundary.Tables.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of `n10/hand/N8_CORNER_OBLIQUE.md`.
The geometry must supply nonnegativity of each named factor. -/

@[expose] public section

namespace Heilbronn.Ten.EightBoundary.Tables.CornerOblique

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The factors used in the manuscript's row 1, in data-file index order. -/
def factors1 : List Expr := [
  occupancyFactor [0, 1, 2, 3] 1, -- C_ABCD_1
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [1, 2, 5, 6] 1, -- C_BCFG_1
  occupancyFactor [1, 2, 5] 1, -- C_BCF_1
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 13, -- L13
  affineFactor .cornerEdge 14, -- L14
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 22, -- L22
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 8, -- L8
  affineFactor .cornerEdge 9, -- L9
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 4 9, -- T+AEP
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 6 8, -- T+BGO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 5 9, -- T+CFP
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 6, -- T+EFG
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 1 5 9] -- T-BFP

private def weights1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/1.txt"

/-- The 212 printed terms in row 1 give a contradiction. -/
theorem row1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  row_false factors1 weights1 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 2, in data-file index order. -/
def factors2 : List Expr := [
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [0, 3, 4, 7] 1, -- C_ADEH_1
  occupancyFactor [0, 4, 7] 1, -- C_AEH_1
  occupancyFactor [2, 3, 4, 5] 1, -- C_CDEF_1
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 13, -- L13
  affineFactor .cornerEdge 14, -- L14
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 17, -- L17
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 19, -- L19
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 20, -- L20
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 22, -- L22
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 8, -- L8
  affineFactor .cornerEdge 9, -- L9
  spreadFactor [0, 1, 4, 5] 1 5 true 6, -- S_BF
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 3 4, -- T+ADE
  triangleFactor true 0 4 9, -- T+AEP
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 6 8, -- T+BGO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 6, -- T+EFG
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 4 7 9, -- T+EHP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 0 4 8, -- T-AEO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 2 5 9] -- T-CFP

private def weights2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/2.txt"

/-- The 213 printed terms in row 2 give a contradiction. -/
theorem row2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  row_false factors2 weights2 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 3, in data-file index order. -/
def factors3 : List Expr := [
  occupancyFactor [0, 1, 2, 3] 1, -- C_ABCD_1
  occupancyFactor [0, 1, 6, 7] 1, -- C_ABGH_1
  occupancyFactor [2, 3, 4, 5] 1, -- C_CDEF_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 13, -- L13
  affineFactor .cornerEdge 14, -- L14
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 8, -- L8
  affineFactor .cornerEdge 9, -- L9
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 6 8, -- T+BGO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 6, -- T+EFG
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 2 5 9, -- T-CFP
  triangleFactor false 4 7 9] -- T-EHP

private def weights3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/3.txt"

/-- The 244 printed terms in row 3 give a contradiction. -/
theorem row3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  row_false factors3 weights3 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 4, in data-file index order. -/
def factors4 : List Expr := [
  occupancyFactor [0, 4, 7] 1, -- C_AEH_1
  occupancyFactor [1, 2, 5, 6] 2, -- C_BCFG_2
  occupancyFactor [1, 2, 5] 1, -- C_BCF_1
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 13, -- L13
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 17, -- L17
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 19, -- L19
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 22, -- L22
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 9, -- L9
  spreadFactor [0, 1, 4, 5] 0 4 false 6, -- S_AE
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 3 4, -- T+ADE
  triangleFactor true 0 4 9, -- T+AEP
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 0 8 9, -- T+AOP
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 5 8, -- T+BFO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 5 9, -- T+CFP
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 4 7 9, -- T+EHP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 1 5 9, -- T-BFP
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 1 8 9, -- T-BOP
  triangleFactor false 4 8 9] -- T-EOP

private def weights4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/4.txt"

/-- The 207 printed terms in row 4 give a contradiction. -/
theorem row4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  row_false factors4 weights4 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 5, in data-file index order. -/
def factors5 : List Expr := [
  occupancyFactor [0, 1, 2, 3] 1, -- C_ABCD_1
  occupancyFactor [1, 2, 5, 6] 2, -- C_BCFG_2
  occupancyFactor [1, 2, 5] 1, -- C_BCF_1
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 14, -- L14
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 17, -- L17
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 19, -- L19
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 20, -- L20
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 22, -- L22
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 8, -- L8
  affineFactor .cornerEdge 9, -- L9
  spreadFactor [0, 1, 4, 5] 0 4 false 6, -- S_AE
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 3 4, -- T+ADE
  triangleFactor true 0 3 7, -- T+ADH
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 0 8 9, -- T+AOP
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 5 8, -- T+BFO
  triangleFactor true 2 3 4, -- T+CDE
  triangleFactor true 2 5 9, -- T+CFP
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 8 9, -- T+FOP
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 1 5 9, -- T-BFP
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 1 8 9, -- T-BOP
  triangleFactor false 4 7 9, -- T-EHP
  triangleFactor false 4 8 9] -- T-EOP

private def weights5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/5.txt"

/-- The 210 printed terms in row 5 give a contradiction. -/
theorem row5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  row_false factors5 weights5 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 6, in data-file index order. -/
def factors6 : List Expr := [
  occupancyFactor [0, 3, 4, 7] 1, -- C_ADEH_1
  occupancyFactor [0, 4, 7] 1, -- C_AEH_1
  occupancyFactor [1, 2, 5, 6] 1, -- C_BCFG_1
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [2, 3, 4, 5] 1, -- C_CDEF_1
  capFactor 2 3 6, -- K_CDG
  capFactor 2 3 7, -- K_CDH
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 17, -- L17
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 19, -- L19
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 20, -- L20
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 22, -- L22
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 8, -- L8
  affineFactor .cornerEdge 9, -- L9
  spreadFactor [0, 1, 4, 5] 0 4 false 6, -- S_AE
  spreadFactor [0, 1, 4, 5] 1 5 true 6, -- S_BF
  triangleFactor true 0 1 2, -- T+ABC
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 4 9, -- T+AEP
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 2 5, -- T+BCF
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 5 8, -- T+BFO
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 6, -- T+EFG
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 4 7 9, -- T+EHP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 0 7 8, -- T-AHO
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 2 5 9] -- T-CFP

private def weights6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/6.txt"

/-- The 170 printed terms in row 6 give a contradiction. -/
theorem row6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  row_false factors6 weights6 (by decide +kernel) z hz h

/-- The factors used in the manuscript's row 7, in data-file index order. -/
def factors7 : List Expr := [
  occupancyFactor [0, 1, 2, 3] 1, -- C_ABCD_1
  occupancyFactor [1, 2, 5, 6] 1, -- C_BCFG_1
  occupancyFactor [1, 5, 6] 1, -- C_BFG_1
  occupancyFactor [4, 5, 6, 7] 1, -- C_EFGH_1
  affineFactor .cornerEdge 0, -- L0
  affineFactor .cornerEdge 1, -- L1
  affineFactor .cornerEdge 10, -- L10
  affineFactor .cornerEdge 11, -- L11
  affineFactor .cornerEdge 12, -- L12
  affineFactor .cornerEdge 13, -- L13
  affineFactor .cornerEdge 14, -- L14
  affineFactor .cornerEdge 15, -- L15
  affineFactor .cornerEdge 16, -- L16
  affineFactor .cornerEdge 17, -- L17
  affineFactor .cornerEdge 18, -- L18
  affineFactor .cornerEdge 19, -- L19
  affineFactor .cornerEdge 2, -- L2
  affineFactor .cornerEdge 20, -- L20
  affineFactor .cornerEdge 21, -- L21
  affineFactor .cornerEdge 23, -- L23
  affineFactor .cornerEdge 24, -- L24
  affineFactor .cornerEdge 25, -- L25
  affineFactor .cornerEdge 26, -- L26
  affineFactor .cornerEdge 27, -- L27
  affineFactor .cornerEdge 28, -- L28
  affineFactor .cornerEdge 29, -- L29
  affineFactor .cornerEdge 3, -- L3
  affineFactor .cornerEdge 30, -- L30
  affineFactor .cornerEdge 31, -- L31
  affineFactor .cornerEdge 32, -- L32
  affineFactor .cornerEdge 33, -- L33
  affineFactor .cornerEdge 34, -- L34
  affineFactor .cornerEdge 35, -- L35
  affineFactor .cornerEdge 36, -- L36
  affineFactor .cornerEdge 37, -- L37
  affineFactor .cornerEdge 4, -- L4
  affineFactor .cornerEdge 5, -- L5
  affineFactor .cornerEdge 6, -- L6
  affineFactor .cornerEdge 7, -- L7
  affineFactor .cornerEdge 8, -- L8
  affineFactor .cornerEdge 9, -- L9
  spreadFactor [0, 1, 4, 5] 0 4 false 6, -- S_AE
  triangleFactor true 0 1 7, -- T+ABH
  triangleFactor true 0 1 8, -- T+ABO
  triangleFactor true 0 6 7, -- T+AGH
  triangleFactor true 1 2 3, -- T+BCD
  triangleFactor true 1 2 8, -- T+BCO
  triangleFactor true 1 5 8, -- T+BFO
  triangleFactor true 3 4 5, -- T+DEF
  triangleFactor true 3 4 9, -- T+DEP
  triangleFactor true 4 5 9, -- T+EFP
  triangleFactor true 5 6 7, -- T+FGH
  triangleFactor true 5 6 9, -- T+FGP
  triangleFactor false 0 3 8, -- T-ADO
  triangleFactor false 1 5 9, -- T-BFP
  triangleFactor false 1 6 8, -- T-BGO
  triangleFactor false 2 5 9, -- T-CFP
  triangleFactor false 4 7 9] -- T-EHP

private def weights7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/EightBoundary/CornerOblique/7.txt"

/-- The 186 printed terms in row 7 give a contradiction. -/
theorem row7_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors7, 0 ≤ e.eval z) : False :=
  row_false factors7 weights7 (by decide +kernel) z hz h

end Heilbronn.Ten.EightBoundary.Tables.CornerOblique
