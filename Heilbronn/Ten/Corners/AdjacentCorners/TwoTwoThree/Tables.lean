module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of TYPE_II_223_CORE.md. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Printed row 1, labeled A in the manuscript. -/
def names1 : List Factor := [
  .triangle true 2 4 6 1,
  .triangle true 2 4 6 3,
  .triangle true 2 4 7 1,
  .triangle true 2 3 4 1,
  .triangle true 2 3 7 1,
  .triangle true 4 5 7 1,
  .triangle true 3 6 7 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .affine 0,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 22,
  .affine 26,
  .affine 29,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 7,
  .affine 9]

def factors1 : List Expr := names1.map Factor.expression

private def products1 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII223Core/Row1.txt"

/-- The 29 products in row 1 contradict factor nonnegativity. -/
theorem row1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors1 products1 (by decide +kernel) z hz h

/-- Printed row 2, labeled B in the manuscript. -/
def names2 : List Factor := [
  .triangle true 2 3 5 3,
  .triangle true 2 3 4 1,
  .triangle true 2 3 7 1,
  .triangle true 5 6 7 1,
  .triangle true 0 1 2 3,
  .triangle true 1 2 4 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 5 6 1,
  .triangle true 1 3 4 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 6 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 0 3 7 1,
  .triangle false 1 6 7 1,
  .triangle false 4 6 7 1,
  .triangle false 3 6 7 1,
  .affine 0,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

def factors2 : List Expr := names2.map Factor.expression

private def products2 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII223Core/Row2.txt"

/-- The 54 products in row 2 contradict factor nonnegativity. -/
theorem row2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors2 products2 (by decide +kernel) z hz h

/-- Printed row 3, labeled C in the manuscript. -/
def names3 : List Factor := [
  .triangle true 2 4 7 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 6 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 5 6 1,
  .triangle true 4 6 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 0 3 7 1,
  .triangle false 3 6 7 1,
  .affine 0,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 14,
  .affine 15,
  .affine 18,
  .affine 2,
  .affine 20,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 30,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9]

def factors3 : List Expr := names3.map Factor.expression

private def products3 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII223Core/Row3.txt"

/-- The 56 products in row 3 contradict factor nonnegativity. -/
theorem row3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors3 products3 (by decide +kernel) z hz h

/-- Printed row 4, labeled D in the manuscript. -/
def names4 : List Factor := [
  .triangle true 2 4 7 1,
  .triangle true 0 1 2 3,
  .triangle true 0 3 7 1,
  .triangle true 1 2 7 1,
  .triangle false 2 5 7 1,
  .triangle false 0 4 7 1,
  .triangle false 1 4 7 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 23,
  .affine 25,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 9]

def factors4 : List Expr := names4.map Factor.expression

private def products4 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII223Core/Row4.txt"

/-- The 35 products in row 4 contradict factor nonnegativity. -/
theorem row4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors4 products4 (by decide +kernel) z hz h

/-- Printed row 5, labeled E in the manuscript. -/
def names5 : List Factor := [
  .triangle true 2 4 7 1,
  .triangle true 2 3 5 1,
  .triangle true 2 3 4 1,
  .triangle true 2 3 7 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 6 1,
  .triangle true 0 3 7 1,
  .triangle true 1 2 3 1,
  .triangle true 1 4 7 1,
  .triangle true 4 6 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 7 1,
  .triangle false 1 6 7 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

def factors5 : List Expr := names5.map Factor.expression

private def products5 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII223Core/Row5.txt"

/-- The 71 products in row 5 contradict factor nonnegativity. -/
theorem row5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors5 products5 (by decide +kernel) z hz h

/-- Printed row 6, labeled F in the manuscript. -/
def names6 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 6 1,
  .triangle true 0 3 7 1,
  .triangle true 0 6 7 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 5 6 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 7 1,
  .triangle false 4 6 7 1,
  .triangle false 3 6 7 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .square 0,
  .square 1,
  .square 2,
  .square 3,
  .square 4,
  .square 5,
  .square 6]

def factors6 : List Expr := names6.map Factor.expression

private def products6 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII223Core/Row6.txt"

/-- The 179 products in row 6 contradict factor nonnegativity. -/
theorem row6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors6 products6 (by decide +kernel) z hz h

/-- Factor names in the 6 printed rows. -/
def rowNames : Fin 6 → List Factor := ![names1, names2, names3, names4, names5, names6]

/-- Any coefficient row contradicts nonnegativity of all its factors. -/
theorem row_false (i : Fin 6) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (pos : ∀ a ∈ rowNames i, 0 ≤ a.expression.eval z) : False := by
  have h : ∀ e ∈ (rowNames i).map Factor.expression, 0 ≤ e.eval z := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact pos a ha
  fin_cases i
  · exact row1_false z hz h
  · exact row2_false z hz h
  · exact row3_false z hz h
  · exact row4_false z hz h
  · exact row5_false z hz h
  · exact row6_false z hz h

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
