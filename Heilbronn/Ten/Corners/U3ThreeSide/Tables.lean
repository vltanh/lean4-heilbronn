module

public import Heilbronn.Ten.Corners.U3ThreeSide.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of U3_THREE_ONE.md. -/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3ThreeSide

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Printed row 1, with basic sign row 0 and additional signs `(-,0,0)`. -/
def names1 : List Factor := [
  .conditional .pWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 10,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 37,
  .affine 39,
  .affine 40,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 9,
  .triangle true 0 7 8,
  .triangle true 0 3 5,
  .triangle true 1 6 7,
  .triangle true 1 3 8,
  .triangle true 1 3 5,
  .triangle true 2 7 8,
  .triangle true 5 7 8,
  .triangle true 3 6 7,
  .triangle false 0 6 7,
  .triangle false 0 6 8,
  .triangle false 0 3 6,
  .triangle false 0 3 8,
  .triangle false 1 5 8,
  .triangle false 1 3 6,
  .triangle false 1 3 7,
  .triangle false 3 5 6]

def factors1 : List Expr := names1.map Factor.expression

private def products1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row1.txt"

/-- The 72 products in row 1 contradict factor nonnegativity. -/
theorem row1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors1 products1 (by decide +kernel) z hz h

/-- Printed row 2, with basic sign row 0 and additional signs `(+,-,0)`. -/
def names2 : List Factor := [
  .conditional .pWide,
  .quadratic 2,
  .affine 10,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 36,
  .affine 37,
  .affine 39,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 8,
  .affine 9,
  .triangle true 0 7 8,
  .triangle true 1 6 7,
  .triangle true 1 6 8,
  .triangle true 1 3 8,
  .triangle true 1 3 5,
  .triangle true 2 7 8,
  .triangle true 3 7 8,
  .triangle true 3 5 6,
  .triangle false 0 6 7,
  .triangle false 0 6 8,
  .triangle false 0 3 6,
  .triangle false 1 5 8,
  .triangle false 1 3 7,
  .triangle false 3 5 7]

def factors2 : List Expr := names2.map Factor.expression

private def products2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row2.txt"

/-- The 83 products in row 2 contradict factor nonnegativity. -/
theorem row2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors2 products2 (by decide +kernel) z hz h

/-- Printed row 3, with basic sign row 0 and additional signs `(+,+,0)`. -/
def names3 : List Factor := [
  .conditional .qWide,
  .quadratic 2,
  .affine 10,
  .affine 15,
  .affine 19,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 25,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 40,
  .affine 44,
  .affine 45,
  .affine 8,
  .triangle true 0 7 8,
  .triangle true 1 3 8,
  .triangle true 1 3 5,
  .triangle true 2 5 7,
  .triangle true 2 5 8,
  .triangle true 5 7 8,
  .triangle true 3 5 7,
  .triangle false 0 6 8,
  .triangle false 1 5 7,
  .triangle false 1 5 8,
  .triangle false 1 3 7]

def factors3 : List Expr := names3.map Factor.expression

private def products3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row3.txt"

/-- The 36 products in row 3 contradict factor nonnegativity. -/
theorem row3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors3 products3 (by decide +kernel) z hz h

/-- Printed row 4, with basic sign row 1 and additional signs `(0,0,0)`. -/
def names4 : List Factor := [
  .conditional .rLow,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 25,
  .affine 30,
  .affine 31,
  .affine 32,
  .triangle true 1 7 8,
  .triangle true 1 3 8,
  .triangle false 0 6 8,
  .triangle false 1 3 7,
  .triangle false 2 7 8]

def factors4 : List Expr := names4.map Factor.expression

private def products4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row4.txt"

/-- The 13 products in row 4 contradict factor nonnegativity. -/
theorem row4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors4 products4 (by decide +kernel) z hz h

/-- Printed row 5, with basic sign row 2 and additional signs `(0,0,0)`. -/
def names5 : List Factor := [
  .conditional .pLow,
  .affine 13,
  .affine 30,
  .affine 32,
  .affine 34,
  .affine 45,
  .triangle false 0 6 8,
  .triangle false 2 6 8]

def factors5 : List Expr := names5.map Factor.expression

private def products5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row5.txt"

/-- The 5 products in row 5 contradict factor nonnegativity. -/
theorem row5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors5 products5 (by decide +kernel) z hz h

/-- Printed row 6, with basic sign row 3 and additional signs `(-,0,0)`. -/
def names6 : List Factor := [
  .conditional .pWide,
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 39,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 0 3 5,
  .triangle true 1 6 7,
  .triangle true 1 7 8,
  .triangle true 1 3 8,
  .triangle true 2 7 8,
  .triangle true 3 6 7,
  .triangle false 0 6 7,
  .triangle false 0 3 6,
  .triangle false 1 5 8,
  .triangle false 1 3 6,
  .triangle false 1 3 7,
  .triangle false 3 5 6]

def factors6 : List Expr := names6.map Factor.expression

private def products6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row6.txt"

/-- The 120 products in row 6 contradict factor nonnegativity. -/
theorem row6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors6 products6 (by decide +kernel) z hz h

/-- Printed row 7, with basic sign row 3 and additional signs `(+,-,0)`. -/
def names7 : List Factor := [
  .conditional .pWide,
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 39,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 1 6 7,
  .triangle true 1 3 5,
  .triangle true 2 7 8,
  .triangle true 2 5 8,
  .triangle true 5 6 7,
  .triangle true 5 7 8,
  .triangle true 3 6 7,
  .triangle true 3 5 6,
  .triangle false 0 6 7,
  .triangle false 1 5 8,
  .triangle false 1 3 7,
  .triangle false 3 5 7]

def factors7 : List Expr := names7.map Factor.expression

private def products7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row7.txt"

/-- The 52 products in row 7 contradict factor nonnegativity. -/
theorem row7_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors7, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors7 products7 (by decide +kernel) z hz h

/-- Printed row 8, with basic sign row 3 and additional signs `(+,+,0)`. -/
def names8 : List Factor := [
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 10,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 39,
  .affine 40,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 0 7 8,
  .triangle true 1 7 8,
  .triangle true 1 3 8,
  .triangle true 1 3 5,
  .triangle true 3 5 7,
  .triangle false 0 6 7,
  .triangle false 0 5 8,
  .triangle false 1 5 7,
  .triangle false 1 5 8,
  .triangle false 1 3 7]

def factors8 : List Expr := names8.map Factor.expression

private def products8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row8.txt"

/-- The 55 products in row 8 contradict factor nonnegativity. -/
theorem row8_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors8, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors8 products8 (by decide +kernel) z hz h

/-- Printed row 9, with basic sign row 4 and additional signs `(-,0,0)`. -/
def names9 : List Factor := [
  .conditional .pWide,
  .conditional .qLow,
  .conditional .rLow,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 20,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 39,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 0 3 5,
  .triangle true 1 6 7,
  .triangle true 1 3 8,
  .triangle true 2 6 8,
  .triangle true 2 5 8,
  .triangle true 5 6 8,
  .triangle true 5 7 8,
  .triangle true 3 7 8,
  .triangle false 0 6 7,
  .triangle false 1 3 6,
  .triangle false 1 3 7,
  .triangle false 2 7 8,
  .triangle false 3 5 6]

def factors9 : List Expr := names9.map Factor.expression

private def products9 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row9.txt"

/-- The 89 products in row 9 contradict factor nonnegativity. -/
theorem row9_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors9, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors9 products9 (by decide +kernel) z hz h

/-- Printed row 10, with basic sign row 4 and additional signs `(+,0,-)`. -/
def names10 : List Factor := [
  .conditional .pWide,
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .quadratic 3,
  .affine 1,
  .affine 10,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 0 7 8,
  .triangle true 1 6 7,
  .triangle true 1 6 8,
  .triangle true 1 3 5,
  .triangle true 1 4 6,
  .triangle true 1 4 7,
  .triangle true 1 4 8,
  .triangle true 1 4 5,
  .triangle true 2 6 8,
  .triangle true 2 5 8,
  .triangle true 2 4 7,
  .triangle true 3 5 6,
  .triangle false 0 6 7,
  .triangle false 0 3 6,
  .triangle false 0 4 6,
  .triangle false 0 4 5,
  .triangle false 1 5 8,
  .triangle false 1 3 7,
  .triangle false 1 3 4,
  .triangle false 2 7 8,
  .triangle false 2 4 5,
  .triangle false 3 5 7,
  .triangle false 3 4 8]

def factors10 : List Expr := names10.map Factor.expression

private def products10 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row10.txt"

/-- The 114 products in row 10 contradict factor nonnegativity. -/
theorem row10_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors10, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors10 products10 (by decide +kernel) z hz h

/-- Printed row 11, with basic sign row 4 and additional signs `(+,0,+)`. -/
def names11 : List Factor := [
  .conditional .pWide,
  .conditional .rLow,
  .quadratic 2,
  .quadratic 3,
  .affine 1,
  .affine 10,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 1 6 7,
  .triangle true 1 3 8,
  .triangle true 1 3 5,
  .triangle true 1 4 6,
  .triangle true 1 4 8,
  .triangle true 2 5 6,
  .triangle true 2 5 8,
  .triangle true 2 3 8,
  .triangle true 2 4 8,
  .triangle true 5 6 7,
  .triangle true 5 7 8,
  .triangle true 3 6 7,
  .triangle true 3 5 6,
  .triangle true 3 4 8,
  .triangle false 0 6 7,
  .triangle false 0 5 6,
  .triangle false 0 5 8,
  .triangle false 0 4 7,
  .triangle false 1 3 7,
  .triangle false 2 7 8,
  .triangle false 2 3 4,
  .triangle false 2 4 5,
  .triangle false 3 5 7,
  .triangle false 4 5 6]

def factors11 : List Expr := names11.map Factor.expression

private def products11 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row11.txt"

/-- The 148 products in row 11 contradict factor nonnegativity. -/
theorem row11_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors11, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors11 products11 (by decide +kernel) z hz h

/-- Printed row 12, with basic sign row 5 and additional signs `(0,0,-)`. -/
def names12 : List Factor := [
  .conditional .pLow,
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 10,
  .affine 11,
  .affine 13,
  .affine 14,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle true 1 6 7,
  .triangle true 1 3 5,
  .triangle true 1 4 6,
  .triangle true 1 4 7,
  .triangle true 1 4 8,
  .triangle true 1 4 5,
  .triangle true 2 3 7,
  .triangle true 2 3 8,
  .triangle true 2 4 8,
  .triangle true 5 7 8,
  .triangle true 3 6 7,
  .triangle true 3 6 8,
  .triangle true 4 6 8,
  .triangle true 4 7 8,
  .triangle false 0 6 7,
  .triangle false 1 5 7,
  .triangle false 1 5 8,
  .triangle false 1 3 6,
  .triangle false 1 3 7,
  .triangle false 2 6 8,
  .triangle false 2 3 4,
  .triangle false 2 4 5,
  .triangle false 3 5 6,
  .triangle false 3 5 7,
  .triangle false 3 4 8]

def factors12 : List Expr := names12.map Factor.expression

private def products12 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row12.txt"

/-- The 110 products in row 12 contradict factor nonnegativity. -/
theorem row12_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors12, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors12 products12 (by decide +kernel) z hz h

/-- Printed row 13, with basic sign row 5 and additional signs `(0,0,+)`. -/
def names13 : List Factor := [
  .conditional .pLow,
  .conditional .rLow,
  .affine 13,
  .affine 14,
  .affine 17,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 3,
  .affine 30,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 38,
  .affine 4,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 45,
  .affine 6,
  .affine 7,
  .triangle true 1 3 8,
  .triangle true 2 3 8,
  .triangle true 2 4 8,
  .triangle true 3 6 7,
  .triangle true 3 4 8,
  .triangle false 0 6 7,
  .triangle false 0 3 8,
  .triangle false 1 3 7,
  .triangle false 1 3 4,
  .triangle false 2 6 8,
  .triangle false 2 3 4]

def factors13 : List Expr := names13.map Factor.expression

private def products13 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row13.txt"

/-- The 41 products in row 13 contradict factor nonnegativity. -/
theorem row13_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors13, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors13 products13 (by decide +kernel) z hz h

/-- Printed row 14, with basic sign row 6 and additional signs `(0,0,0)`. -/
def names14 : List Factor := [
  .conditional .qWide,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 18,
  .affine 19,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 28,
  .affine 29,
  .affine 32,
  .affine 34,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 6,
  .affine 9,
  .triangle true 1 7 8,
  .triangle true 1 5 8,
  .triangle true 1 3 5,
  .triangle true 1 4 7,
  .triangle true 1 4 8,
  .triangle true 2 7 8,
  .triangle true 2 5 8,
  .triangle true 2 4 7,
  .triangle true 2 4 8,
  .triangle false 0 4 5,
  .triangle false 1 3 7,
  .triangle false 2 3 5,
  .triangle false 2 4 5,
  .triangle false 3 5 8,
  .triangle false 3 4 8,
  .triangle false 3 4 5,
  .triangle false 4 5 8]

def factors14 : List Expr := names14.map Factor.expression

private def products14 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row14.txt"

/-- The 54 products in row 14 contradict factor nonnegativity. -/
theorem row14_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors14, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors14 products14 (by decide +kernel) z hz h

/-- Printed row 15, with basic sign row 7 and additional signs `(0,0,0)`. -/
def names15 : List Factor := [
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 28,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle true 0 6 8,
  .triangle true 0 3 4,
  .triangle true 1 6 7,
  .triangle true 1 6 8,
  .triangle true 1 7 8,
  .triangle true 1 3 8,
  .triangle true 1 4 7,
  .triangle true 2 7 8,
  .triangle true 2 5 8,
  .triangle true 2 3 6,
  .triangle true 2 3 8,
  .triangle true 2 4 6,
  .triangle true 5 6 8,
  .triangle true 3 5 6,
  .triangle true 4 6 7,
  .triangle false 0 6 7,
  .triangle false 0 5 6,
  .triangle false 0 3 7,
  .triangle false 0 4 5,
  .triangle false 1 5 8,
  .triangle false 1 3 4,
  .triangle false 1 4 6,
  .triangle false 2 3 4,
  .triangle false 2 4 5,
  .triangle false 3 4 5,
  .triangle false 4 5 6]

def factors15 : List Expr := names15.map Factor.expression

private def products15 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row15.txt"

/-- The 94 products in row 15 contradict factor nonnegativity. -/
theorem row15_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors15, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors15 products15 (by decide +kernel) z hz h

/-- Printed row 16, with basic sign row 8 and additional signs `(0,0,-)`. -/
def names16 : List Factor := [
  .conditional .pLow,
  .conditional .qWide,
  .conditional .rLow,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 13,
  .affine 14,
  .affine 17,
  .affine 18,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 1 6 8,
  .triangle true 1 4 7,
  .triangle true 1 4 5,
  .triangle true 2 6 8,
  .triangle true 2 3 8,
  .triangle true 5 7 8,
  .triangle true 3 5 6,
  .triangle false 0 6 7,
  .triangle false 0 4 6,
  .triangle false 0 4 5,
  .triangle false 1 5 8,
  .triangle false 1 3 7,
  .triangle false 1 3 4,
  .triangle false 1 4 6,
  .triangle false 2 7 8,
  .triangle false 2 4 5,
  .triangle false 3 5 7,
  .triangle false 3 4 8,
  .triangle false 4 5 7]

def factors16 : List Expr := names16.map Factor.expression

private def products16 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row16.txt"

/-- The 77 products in row 16 contradict factor nonnegativity. -/
theorem row16_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors16, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors16 products16 (by decide +kernel) z hz h

/-- Printed row 17, with basic sign row 8 and additional signs `(0,0,+)`. -/
def names17 : List Factor := [
  .conditional .rLow,
  .affine 1,
  .affine 12,
  .affine 14,
  .affine 17,
  .affine 18,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 28,
  .affine 30,
  .affine 32,
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 4,
  .affine 42,
  .affine 43,
  .affine 45,
  .affine 7,
  .triangle true 0 6 8,
  .triangle true 1 3 8,
  .triangle true 2 3 8,
  .triangle true 3 6 8,
  .triangle true 3 4 8,
  .triangle false 0 3 8,
  .triangle false 0 4 8,
  .triangle false 1 3 7,
  .triangle false 1 3 4,
  .triangle false 1 4 6,
  .triangle false 2 7 8,
  .triangle false 2 3 4]

def factors17 : List Expr := names17.map Factor.expression

private def products17 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row17.txt"

/-- The 48 products in row 17 contradict factor nonnegativity. -/
theorem row17_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors17, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors17 products17 (by decide +kernel) z hz h

/-- Printed row 18, with basic sign row 9 and additional signs `(0,0,0)`. -/
def names18 : List Factor := [
  .conditional .pLow,
  .conditional .qWide,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 21,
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
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 41,
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 1 6 7,
  .triangle true 1 6 8,
  .triangle true 1 5 8,
  .triangle true 1 3 5,
  .triangle true 1 4 7,
  .triangle true 1 4 8,
  .triangle true 1 4 5,
  .triangle true 2 6 8,
  .triangle true 2 7 8,
  .triangle true 2 5 8,
  .triangle true 2 4 7,
  .triangle true 3 5 6,
  .triangle false 0 6 7,
  .triangle false 0 4 7,
  .triangle false 0 4 5,
  .triangle false 1 3 4,
  .triangle false 1 4 6,
  .triangle false 2 3 4,
  .triangle false 2 4 5,
  .triangle false 3 4 8,
  .triangle false 3 4 5]

def factors18 : List Expr := names18.map Factor.expression

private def products18 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row18.txt"

/-- The 77 products in row 18 contradict factor nonnegativity. -/
theorem row18_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors18, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors18 products18 (by decide +kernel) z hz h

/-- Printed row 19, with basic sign row 10 and additional signs `(0,0,0)`. -/
def names19 : List Factor := [
  .conditional .pLow,
  .conditional .qLow,
  .conditional .rLow,
  .quadratic 2,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 21,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 43,
  .affine 44,
  .affine 7,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 0 3 4,
  .triangle true 1 3 8,
  .triangle true 1 3 5,
  .triangle true 3 5 7,
  .triangle false 0 6 7,
  .triangle false 0 4 5,
  .triangle false 1 5 8,
  .triangle false 1 3 4,
  .triangle false 1 4 7,
  .triangle false 2 3 4,
  .triangle false 2 4 5,
  .triangle false 3 4 5]

def factors19 : List Expr := names19.map Factor.expression

private def products19 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row19.txt"

/-- The 44 products in row 19 contradict factor nonnegativity. -/
theorem row19_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors19, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors19 products19 (by decide +kernel) z hz h

/-- Printed row 20, with basic sign row 11 and additional signs `(0,0,0)`. -/
def names20 : List Factor := [
  .conditional .pLow,
  .conditional .qLow,
  .quadratic 2,
  .affine 1,
  .affine 12,
  .affine 16,
  .affine 17,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 28,
  .affine 29,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 38,
  .affine 39,
  .affine 40,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 7,
  .affine 9,
  .triangle true 0 6 8,
  .triangle true 0 7 8,
  .triangle true 1 7 8,
  .triangle true 1 5 8,
  .triangle true 1 3 5,
  .triangle true 1 4 5,
  .triangle true 2 7 8,
  .triangle true 2 5 8,
  .triangle true 2 3 8,
  .triangle true 3 5 7,
  .triangle false 0 6 7,
  .triangle false 0 4 5,
  .triangle false 1 3 4,
  .triangle false 1 4 7,
  .triangle false 2 4 5,
  .triangle false 3 5 8,
  .triangle false 3 4 8,
  .triangle false 4 5 8]

def factors20 : List Expr := names20.map Factor.expression

private def products20 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3ThreeSide/Row20.txt"

/-- The 60 products in row 20 contradict factor nonnegativity. -/
theorem row20_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors20, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors20 products20 (by decide +kernel) z hz h

/-- Factor names in the 20 printed rows. -/
def rowNames : Fin 20 → List Factor := ![names1, names2, names3, names4, names5, names6, names7, names8, names9, names10, names11, names12, names13, names14, names15, names16, names17, names18, names19, names20]

/-- Any coefficient row contradicts nonnegativity of all its factors. -/
theorem row_false (i : Fin 20) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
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
  · exact row7_false z hz h
  · exact row8_false z hz h
  · exact row9_false z hz h
  · exact row10_false z hz h
  · exact row11_false z hz h
  · exact row12_false z hz h
  · exact row13_false z hz h
  · exact row14_false z hz h
  · exact row15_false z hz h
  · exact row16_false z hz h
  · exact row17_false z hz h
  · exact row18_false z hz h
  · exact row19_false z hz h
  · exact row20_false z hz h

end Heilbronn.Ten.Corners.U3ThreeSide
