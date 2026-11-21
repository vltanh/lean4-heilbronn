module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Factors
meta import Heilbronn.Common.DataReader

/-! The eighteen polynomial rows of TYPE_II_223_COMPLETE.md. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Printed row 1, on box A. -/
def names1 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 5 (149 / 20),
  .triangle true 0 4 7 1,
  .triangle true 0 3 7 1,
  .triangle true 0 6 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 5 6 1,
  .triangle true 1 6 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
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
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

def factors1 : List Expr := names1.map (Factor.expression 0)

private def products1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row1.txt"

/-- The 132 weighted products in row 1 rule out its geometric premises. -/
theorem row1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors1 products1 (by decide +kernel) z hz h

/-- Printed row 2, on box A. -/
def names2 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 5 6 8 1,
  .triangle true 0 1 6 1,
  .triangle true 0 4 8 1,
  .triangle true 1 2 3 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 2 6 8 1,
  .triangle false 5 4 8 3,
  .triangle false 5 3 8 3,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 0 7 8 1,
  .triangle false 6 7 8 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 12,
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
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 30,
  .affine 32,
  .affine 34,
  .affine 36,
  .affine 5,
  .affine 6,
  .affine 9]

def factors2 : List Expr := names2.map (Factor.expression 0)

private def products2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row2.txt"

/-- The 45 weighted products in row 2 rule out its geometric premises. -/
theorem row2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors2 products2 (by decide +kernel) z hz h

/-- Printed row 3, on box B. -/
def names3 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 5 6 8 1,
  .triangle true 0 1 6 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 8 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 2 6 8 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 8 1,
  .triangle false 0 7 8 1,
  .triangle false 1 6 8 1,
  .triangle false 4 6 8 1,
  .triangle false 6 7 8 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 13,
  .affine 15,
  .affine 17,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 30,
  .affine 32,
  .affine 34,
  .affine 36,
  .affine 5,
  .affine 6,
  .affine 9]

def factors3 : List Expr := names3.map (Factor.expression 1)

private def products3 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row3.txt"

/-- The 44 weighted products in row 3 rule out its geometric premises. -/
theorem row3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors3 products3 (by decide +kernel) z hz h

/-- Printed row 4, on box C. -/
def names4 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 6 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 2 8 1,
  .triangle true 1 5 6 1,
  .triangle true 1 4 8 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 5 4 8 3,
  .triangle false 0 2 6 1,
  .triangle false 0 4 8 1,
  .triangle false 0 3 8 1,
  .triangle false 1 5 8 1,
  .triangle false 1 6 8 1,
  .triangle false 1 7 8 1,
  .triangle false 4 6 8 1,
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
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 34,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 9]

def factors4 : List Expr := names4.map (Factor.expression 2)

private def products4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row4.txt"

/-- The 74 weighted products in row 4 rule out its geometric premises. -/
theorem row4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors4 products4 (by decide +kernel) z hz h

/-- Printed row 5, on box C. -/
def names5 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 0 1 6 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 6 1,
  .triangle true 1 3 4 1,
  .triangle true 1 7 8 1,
  .triangle true 4 5 7 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 8 1,
  .triangle false 0 3 8 1,
  .triangle false 1 5 8 1,
  .triangle false 1 6 8 1,
  .triangle false 4 6 7 3,
  .triangle false 4 6 8 1,
  .triangle false 6 7 8 1,
  .affine 0,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 32,
  .affine 34,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

def factors5 : List Expr := names5.map (Factor.expression 2)

private def products5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row5.txt"

/-- The 49 weighted products in row 5 rule out its geometric premises. -/
theorem row5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors5 products5 (by decide +kernel) z hz h

/-- Printed row 6, on box C. -/
def names6 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 7 8 1,
  .triangle true 0 1 2 3,
  .triangle true 0 3 8 1,
  .triangle true 1 2 3 1,
  .triangle true 3 5 7 1,
  .triangle true 3 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 7 8 1,
  .triangle false 0 7 8 1,
  .triangle false 1 7 8 1,
  .affine 0,
  .affine 1,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 29,
  .affine 3,
  .affine 32,
  .affine 33,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6]

def factors6 : List Expr := names6.map (Factor.expression 2)

private def products6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row6.txt"

/-- The 41 weighted products in row 6 rule out its geometric premises. -/
theorem row6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors6 products6 (by decide +kernel) z hz h

/-- Printed row 7, on box C. -/
def names7 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 0 1 6 1,
  .triangle true 0 1 8 3,
  .triangle true 0 4 7 1,
  .triangle true 0 3 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 6 1,
  .triangle true 1 7 8 1,
  .triangle true 4 5 7 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 8 1,
  .triangle false 0 7 8 1,
  .triangle false 1 5 8 1,
  .triangle false 4 6 7 3,
  .triangle false 4 6 8 1,
  .triangle false 6 7 8 1,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 8,
  .affine 9]

def factors7 : List Expr := names7.map (Factor.expression 2)

private def products7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row7.txt"

/-- The 59 weighted products in row 7 rule out its geometric premises. -/
theorem row7_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors7, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors7 products7 (by decide +kernel) z hz h

/-- Printed row 8, on box A. -/
def names8 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 4 7 1,
  .triangle true 0 4 7 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 8 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 5 7 8 1,
  .triangle false 0 7 8 1,
  .triangle false 4 7 8 1,
  .affine 0,
  .affine 10,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 30,
  .affine 34,
  .affine 36,
  .affine 6,
  .affine 8,
  .affine 9]

def factors8 : List Expr := names8.map (Factor.expression 0)

private def products8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row8.txt"

/-- The 26 weighted products in row 8 rule out its geometric premises. -/
theorem row8_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors8, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors8 products8 (by decide +kernel) z hz h

/-- Printed row 9, on box A. -/
def names9 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 0 1 6 1,
  .triangle true 0 1 7 (149 / 20),
  .triangle true 0 1 8 3,
  .triangle true 0 4 5 (149 / 20),
  .triangle true 0 4 8 1,
  .triangle true 0 3 4 1,
  .triangle true 0 3 7 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 3 8 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 7 1,
  .triangle true 6 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 0 7 8 1,
  .triangle false 1 6 8 1,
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
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9]

def factors9 : List Expr := names9.map (Factor.expression 0)

private def products9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row9.txt"

/-- The 211 weighted products in row 9 rule out its geometric premises. -/
theorem row9_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors9, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors9 products9 (by decide +kernel) z hz h

/-- Printed row 10, on box D. -/
def names10 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 0 1 6 1,
  .triangle true 0 1 7 (149 / 20),
  .triangle true 0 4 7 1,
  .triangle true 0 3 7 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 5 6 1,
  .triangle true 4 5 7 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 7 1,
  .triangle true 6 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 8 1,
  .triangle false 0 7 8 1,
  .triangle false 1 5 7 1,
  .triangle false 1 5 8 1,
  .triangle false 1 6 7 1,
  .triangle false 1 6 8 1,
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
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9]

def factors10 : List Expr := names10.map (Factor.expression 3)

private def products10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row10.txt"

/-- The 81 weighted products in row 10 rule out its geometric premises. -/
theorem row10_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors10, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors10 products10 (by decide +kernel) z hz h

/-- Printed row 11, on box E. -/
def names11 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 2 3 7 1,
  .triangle true 0 1 6 1,
  .triangle true 0 4 7 1,
  .triangle true 0 3 7 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 8 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle true 6 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 0 4 8 1,
  .triangle false 0 7 8 1,
  .triangle false 1 6 8 1,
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
  .affine 22,
  .affine 23,
  .affine 24,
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
  .affine 35,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

def factors11 : List Expr := names11.map (Factor.expression 4)

private def products11 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row11.txt"

/-- The 206 weighted products in row 11 rule out its geometric premises. -/
theorem row11_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors11, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors11 products11 (by decide +kernel) z hz h

/-- Printed row 12, on box F. -/
def names12 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 7 8 1,
  .triangle true 0 4 8 1,
  .triangle true 0 3 4 1,
  .triangle true 0 7 8 1,
  .triangle true 4 5 7 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 7 1,
  .triangle true 3 4 8 1,
  .triangle true 3 7 8 1,
  .triangle false 5 4 8 3,
  .triangle false 5 3 8 3,
  .triangle false 5 7 8 1,
  .triangle false 1 5 8 1,
  .affine 10,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 37,
  .affine 5,
  .affine 6,
  .affine 8]

def factors12 : List Expr := names12.map (Factor.expression 5)

private def products12 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row12.txt"

/-- The 37 weighted products in row 12 rule out its geometric premises. -/
theorem row12_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors12, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors12 products12 (by decide +kernel) z hz h

/-- Printed row 13, on box G. -/
def names13 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 0 1 5 (149 / 20),
  .triangle true 0 1 6 1,
  .triangle true 0 4 5 (149 / 20),
  .triangle true 0 7 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 8 1,
  .triangle true 4 7 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 7 1,
  .triangle true 3 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 1 6 8 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9]

def factors13 : List Expr := names13.map (Factor.expression 6)

private def products13 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row13.txt"

/-- The 195 weighted products in row 13 rule out its geometric premises. -/
theorem row13_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors13, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors13 products13 (by decide +kernel) z hz h

/-- Printed row 14, on box H. -/
def names14 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 4 7 1,
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 6 1,
  .triangle true 0 4 7 1,
  .triangle true 1 5 6 1,
  .triangle true 4 5 7 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle false 2 5 7 1,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 1 5 8 1,
  .triangle false 1 6 8 1,
  .triangle false 4 7 8 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 13,
  .affine 14,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 37,
  .affine 6,
  .affine 9]

def factors14 : List Expr := names14.map (Factor.expression 7)

private def products14 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row14.txt"

/-- The 43 weighted products in row 14 rule out its geometric premises. -/
theorem row14_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors14, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors14 products14 (by decide +kernel) z hz h

/-- Printed row 15, on box I. -/
def names15 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 8 3,
  .triangle true 0 4 7 1,
  .triangle true 0 3 7 1,
  .triangle true 0 3 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 2 6 1,
  .triangle true 1 5 6 1,
  .triangle true 1 5 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle true 3 4 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 6 8 1,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 1 5 7 1,
  .triangle false 1 6 8 1,
  .triangle false 4 7 8 1,
  .triangle false 3 6 7 1,
  .triangle false 3 7 8 1,
  .affine 0,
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
  .affine 20,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

def factors15 : List Expr := names15.map (Factor.expression 8)

private def products15 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row15.txt"

/-- The 92 weighted products in row 15 rule out its geometric premises. -/
theorem row15_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors15, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors15 products15 (by decide +kernel) z hz h

/-- Printed row 16, on box I. -/
def names16 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 0 1 2 3,
  .triangle true 0 1 5 (149 / 20),
  .triangle true 0 1 6 1,
  .triangle true 0 4 7 1,
  .triangle true 0 7 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 6 1,
  .triangle true 1 5 8 1,
  .triangle true 4 5 7 1,
  .triangle true 4 5 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 5 1,
  .triangle true 3 4 7 1,
  .triangle true 3 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 3 8 3,
  .triangle false 0 2 6 1,
  .triangle false 1 6 8 1,
  .triangle false 4 7 8 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 36,
  .affine 5,
  .affine 6,
  .affine 9]

def factors16 : List Expr := names16.map (Factor.expression 8)

private def products16 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row16.txt"

/-- The 60 weighted products in row 16 rule out its geometric premises. -/
theorem row16_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors16, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors16 products16 (by decide +kernel) z hz h

/-- Printed row 17, on box I. -/
def names17 : List Factor := [
  .triangle true 2 5 8 1,
  .triangle true 2 3 4 1,
  .triangle true 2 7 8 1,
  .triangle true 5 6 8 1,
  .triangle true 0 4 7 1,
  .triangle true 0 7 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 8 1,
  .triangle true 3 4 5 1,
  .triangle false 2 5 7 1,
  .triangle false 0 2 6 1,
  .triangle false 3 7 8 1,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 26,
  .affine 28,
  .affine 32,
  .affine 34,
  .affine 37,
  .affine 6,
  .affine 7,
  .affine 9]

def factors17 : List Expr := names17.map (Factor.expression 8)

private def products17 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row17.txt"

/-- The 29 weighted products in row 17 rule out its geometric premises. -/
theorem row17_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors17, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors17 products17 (by decide +kernel) z hz h

/-- Printed row 18, on box I. -/
def names18 : List Factor := [
  .triangle true 2 3 4 1,
  .triangle true 5 6 8 1,
  .triangle true 0 1 5 (149 / 20),
  .triangle true 0 4 7 1,
  .triangle true 0 7 8 1,
  .triangle true 1 2 3 1,
  .triangle true 1 5 8 1,
  .triangle true 4 5 7 1,
  .triangle true 4 5 8 1,
  .triangle true 3 5 7 1,
  .triangle true 3 4 7 1,
  .triangle true 3 7 8 1,
  .triangle false 2 5 7 1,
  .triangle false 5 3 8 3,
  .triangle false 5 7 8 1,
  .triangle false 0 2 6 1,
  .triangle false 4 7 8 1,
  .affine 1,
  .affine 10,
  .affine 12,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 23,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 30,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 9]

def factors18 : List Expr := names18.map (Factor.expression 8)

private def products18 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row18.txt"

/-- The 38 weighted products in row 18 rule out its geometric premises. -/
theorem row18_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors18, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors18 products18 (by decide +kernel) z hz h

/-- Factor names in the eighteen printed rows. -/
def rowNames : Fin 18 → List Factor := ![names1, names2, names3, names4, names5, names6, names7, names8, names9, names10, names11, names12, names13, names14, names15, names16, names17, names18]

/-- The box index of each printed row, where box A is zero. -/
def rowBox : Fin 18 → Fin 9 := ![0, 0, 1, 2, 2, 2, 2, 0, 0, 3, 4, 5, 6, 7, 8, 8, 8, 8]

/-- Any printed row rules out its full collection of geometric premises. -/
theorem row_false (i : Fin 18) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (pos : ∀ a ∈ rowNames i, 0 ≤ (a.expression (rowBox i)).eval z) : False := by
  have h : ∀ e ∈ (rowNames i).map (Factor.expression (rowBox i)), 0 ≤ e.eval z := by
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

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
