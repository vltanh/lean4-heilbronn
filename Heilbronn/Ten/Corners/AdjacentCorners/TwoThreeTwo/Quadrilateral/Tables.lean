module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Factors
meta import Heilbronn.Common.DataReader

/-! The eleven coefficient rows of TYPE_II_232_LEFT_QUADRILATERAL.md. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Printed row R1mp. -/
def names0 : List Factor := [
  .triangle true 3 4 5,
  .triangle true 3 4 7,
  .triangle true 3 5 6,
  .triangle true 3 6 7,
  .triangle true 4 6 7,
  .triangle true 0 3 7,
  .oneInside true 0 1 4 6,
  .triangle true 0 1 7,
  .triangle true 0 5 6,
  .triangle true 1 4 6,
  .triangle true 1 2 7,
  .triangle true 2 6 7,
  .triangle false 3 2 5,
  .triangle false 3 2 7,
  .triangle false 4 2 5,
  .triangle false 4 2 7,
  .triangle false 4 5 6,
  .triangle false 4 5 7,
  .triangle false 0 4 2,
  .triangle false 1 3 2,
  .triangle false 1 5 7,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 3,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .quadOne 3 4 7 2 5,
  .quadOne 0 1 7 4 6]

def flags0 : Signs := ⟨false, false, false, true⟩

def factors0 : List Expr := names0.map (Factor.expression flags0.epsilon)

private def products0 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R1mp.txt"

theorem row0_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors0, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors0 products0 (by decide +kernel) z hz h

/-- Printed row R1pp. -/
def names1 : List Factor := [
  .triangle true 3 4 5,
  .triangle true 0 3 7,
  .oneInside true 0 1 4 6,
  .triangle true 0 1 7,
  .triangle true 1 5 7,
  .triangle false 3 2 5,
  .triangle false 4 2 5,
  .triangle false 0 5 7,
  .triangle false 1 3 2,
  .twoInside false 1 4 2 5 7,
  .oneInside false 1 4 5 7,
  .triangle false 1 4 7,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 3,
  .affine 5,
  .affine 6,
  .affine 8,
  .affine 9,
  .quadTwo 0 1 5 4 6 7,
  .quadOne 0 1 7 4 6]

def flags1 : Signs := ⟨false, false, true, true⟩

def factors1 : List Expr := names1.map (Factor.expression flags1.epsilon)

private def products1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R1pp.txt"

theorem row1_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors1 products1 (by decide +kernel) z hz h

/-- Printed row R2mm. -/
def names2 : List Factor := [
  .triangle true 3 4 2,
  .triangle true 3 4 5,
  .triangle true 3 5 6,
  .triangle true 3 6 7,
  .triangle true 4 2 5,
  .triangle true 4 6 7,
  .oneInside true 0 3 6 7,
  .triangle true 0 3 7,
  .triangle true 0 1 4,
  .triangle true 0 1 2,
  .triangle true 0 5 6,
  .triangle true 2 5 7,
  .oneInside false 3 2 6 7,
  .triangle false 3 2 7,
  .triangle false 4 2 7,
  .triangle false 0 4 2,
  .triangle false 0 4 5,
  .triangle false 0 4 7,
  .triangle false 1 5 7,
  .triangle false 2 6 7,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 15,
  .affine 16,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 3,
  .affine 4,
  .affine 6,
  .affine 7,
  .affine 9,
  .center,
  .quadTwo 3 4 6 2 5 7,
  .quadOne 3 4 7 2 5]

def flags2 : Signs := ⟨false, true, false, false⟩

def factors2 : List Expr := names2.map (Factor.expression flags2.epsilon)

private def products2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R2mm.txt"

theorem row2_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors2 products2 (by decide +kernel) z hz h

/-- Printed row R2mp. -/
def names3 : List Factor := [
  .oneInside true 3 4 2 5,
  .triangle true 3 4 5,
  .triangle true 4 2 5,
  .triangle true 4 6 7,
  .triangle true 0 3 7,
  .oneInside true 0 1 4 6,
  .triangle true 0 1 2,
  .triangle true 1 4 6,
  .oneInside true 1 2 5 7,
  .triangle true 2 6 7,
  .triangle false 0 4 5,
  .triangle false 0 4 7,
  .triangle false 1 3 2,
  .triangle false 1 5 7,
  .triangle false 1 6 7,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 15,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 3,
  .affine 4,
  .affine 5,
  .affine 7,
  .affine 8,
  .affine 9,
  .center]

def flags3 : Signs := ⟨false, true, false, true⟩

def factors3 : List Expr := names3.map (Factor.expression flags3.epsilon)

private def products3 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R2mp.txt"

theorem row3_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors3 products3 (by decide +kernel) z hz h

/-- Printed row R2pm. -/
def names4 : List Factor := [
  .triangle true 3 4 5,
  .triangle true 3 6 7,
  .triangle true 4 6 7,
  .triangle true 0 3 7,
  .triangle true 0 1 4,
  .triangle true 0 1 2,
  .triangle true 1 5 7,
  .oneInside false 3 2 6 7,
  .triangle false 3 2 7,
  .triangle false 4 2 7,
  .triangle false 0 4 2,
  .triangle false 0 4 7,
  .triangle false 0 5 7,
  .triangle false 0 6 7,
  .triangle false 1 4 7,
  .triangle false 2 6 7,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 21,
  .affine 3,
  .affine 4,
  .affine 6,
  .affine 7,
  .ear,
  .quadTwo 3 4 6 2 5 7,
  .quadOne 0 7 5 4 6]

def flags4 : Signs := ⟨false, true, true, false⟩

def factors4 : List Expr := names4.map (Factor.expression flags4.epsilon)

private def products4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R2pm.txt"

theorem row4_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors4 products4 (by decide +kernel) z hz h

/-- Printed row R2pp. -/
def names5 : List Factor := [
  .triangle true 3 4 5,
  .oneInside true 3 4 7 5,
  .triangle true 3 5 7,
  .triangle true 0 3 7,
  .triangle true 0 1 4,
  .triangle true 1 5 7,
  .triangle false 4 5 7,
  .triangle false 0 5 7,
  .triangle false 1 4 7,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 3,
  .affine 8,
  .affine 9]

def flags5 : Signs := ⟨false, true, true, true⟩

def factors5 : List Expr := names5.map (Factor.expression flags5.epsilon)

private def products5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R2pp.txt"

theorem row5_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors5 products5 (by decide +kernel) z hz h

/-- Printed row R3mp. -/
def names6 : List Factor := [
  .triangle true 0 3 7,
  .oneInside true 1 4 6 7,
  .triangle true 1 4 7,
  .triangle true 2 6 7,
  .triangle false 1 3 2,
  .triangle false 1 6 7,
  .affine 12,
  .affine 17,
  .affine 19,
  .affine 2,
  .affine 21,
  .affine 3,
  .affine 5,
  .affine 6,
  .affine 7,
  .quadOne 0 2 3 6 7,
  .quadTwo 1 2 4 6 5 7]

def flags6 : Signs := ⟨true, false, false, true⟩

def factors6 : List Expr := names6.map (Factor.expression flags6.epsilon)

private def products6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R3mp.txt"

theorem row6_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors6 products6 (by decide +kernel) z hz h

/-- Printed row R3pp. -/
def names7 : List Factor := [
  .oneInside true 3 4 6 5,
  .triangle true 3 5 6,
  .triangle true 4 6 7,
  .oneInside true 0 3 6 7,
  .triangle true 0 3 7,
  .triangle true 0 1 4,
  .triangle true 0 5 6,
  .triangle true 1 6 7,
  .triangle false 4 2 5,
  .triangle false 4 5 7,
  .triangle false 0 4 5,
  .triangle false 0 5 7,
  .triangle false 1 3 2,
  .triangle false 1 4 5,
  .affine 0,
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
  .affine 21,
  .affine 3,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 8,
  .affine 9,
  .connectors,
  .quadOne 0 3 5 6 7,
  .quadOne 0 7 5 4 6]

def flags7 : Signs := ⟨true, false, true, true⟩

def factors7 : List Expr := names7.map (Factor.expression flags7.epsilon)

private def products7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R3pp.txt"

theorem row7_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors7, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors7 products7 (by decide +kernel) z hz h

/-- Printed row R4mm. -/
def names8 : List Factor := [
  .triangle true 3 6 7,
  .triangle true 0 3 7,
  .triangle true 1 4 7,
  .triangle false 0 4 7,
  .triangle false 1 3 2,
  .triangle false 2 6 7,
  .affine 1,
  .affine 12,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 2,
  .affine 21,
  .affine 4,
  .affine 7]

def flags8 : Signs := ⟨true, true, false, false⟩

def factors8 : List Expr := names8.map (Factor.expression flags8.epsilon)

private def products8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R4mm.txt"

theorem row8_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors8, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors8 products8 (by decide +kernel) z hz h

/-- Printed row R4mp. -/
def names9 : List Factor := [
  .oneInside true 3 4 2 5,
  .triangle true 0 3 7,
  .oneInside true 1 4 6 7,
  .triangle true 1 4 7,
  .triangle true 2 6 7,
  .triangle false 1 3 2,
  .triangle false 1 6 7,
  .affine 12,
  .affine 13,
  .affine 17,
  .affine 19,
  .affine 2,
  .affine 21,
  .affine 5,
  .affine 6,
  .affine 7]

def flags9 : Signs := ⟨true, true, false, true⟩

def factors9 : List Expr := names9.map (Factor.expression flags9.epsilon)

private def products9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R4mp.txt"

theorem row9_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors9, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors9 products9 (by decide +kernel) z hz h

/-- Printed row R4pp. -/
def names10 : List Factor := [
  .triangle true 3 4 5,
  .triangle true 3 5 6,
  .triangle true 4 2 5,
  .triangle true 4 6 7,
  .oneInside true 0 3 6 7,
  .triangle true 0 3 7,
  .triangle true 0 1 4,
  .triangle true 0 5 6,
  .triangle true 1 4 7,
  .triangle true 1 6 7,
  .triangle false 4 5 7,
  .triangle false 0 5 7,
  .triangle false 0 6 7,
  .triangle false 1 3 2,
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
  .affine 21,
  .affine 3,
  .affine 4,
  .affine 8,
  .center]

def flags10 : Signs := ⟨true, true, true, true⟩

def factors10 : List Expr := names10.map (Factor.expression flags10.epsilon)

private def products10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/R4pp.txt"

theorem row10_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors10, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors10 products10 (by decide +kernel) z hz h

def rowNames : Fin 11 → List Factor := ![names0, names1, names2, names3, names4, names5, names6, names7, names8, names9, names10]

def rowSigns : Fin 11 → Signs := ![flags0, flags1, flags2, flags3, flags4, flags5, flags6, flags7, flags8, flags9, flags10]

theorem row_false (i : Fin 11) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (pos : ∀ a ∈ rowNames i, 0 ≤ (a.expression (rowSigns i).epsilon).eval z) : False := by
  have h : ∀ e ∈ (rowNames i).map (Factor.expression (rowSigns i).epsilon), 0 ≤ e.eval z := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact pos a ha
  fin_cases i
  · exact row0_false z hz h
  · exact row1_false z hz h
  · exact row2_false z hz h
  · exact row3_false z hz h
  · exact row4_false z hz h
  · exact row5_false z hz h
  · exact row6_false z hz h
  · exact row7_false z hz h
  · exact row8_false z hz h
  · exact row9_false z hz h
  · exact row10_false z hz h

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
