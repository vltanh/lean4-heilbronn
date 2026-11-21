module

public import Heilbronn.Ten.Corners.U3FourSide.Factors
meta import Heilbronn.Common.DataReader

/-! The six polynomial rows of U3_FOUR_ONE_SIDE.md. -/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3FourSide

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The factors in case 1, using the manuscript's strip and cyclic order. -/
def factors1 : List Expr := [
  bFactor 1 2,
  bFactor 3 4,
  cFactor 3 4,
  affineFactor 10,
  affineFactor 12,
  affineFactor 13,
  affineFactor 14,
  affineFactor 15,
  affineFactor 16,
  affineFactor 17,
  affineFactor 18,
  affineFactor 21,
  affineFactor 22,
  affineFactor 4,
  affineFactor 5,
  affineFactor 6,
  affineFactor 7,
  affineFactor 9,
  triFactor 0 2 1,
  triFactor 0 2 3,
  triFactor 0 2 4,
  triFactor 0 3 4,
  triFactor 2 3 4]

private def weights1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case1.txt"

/-- The 37 printed products in case 1 contradict factor nonnegativity. -/
theorem case1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors1, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors1 weights1 (by decide +kernel) z hz h

/-- The cyclic order from Case 1, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order1 (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [0, 2, 3, 4, 1] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case1_false z frame.box
  intro e he
  simp only [factors1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.bClear 1 2 (by decide) (by decide) (by decide)
  · exact frame.bClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.affineClear 10 (by decide)
  · exact frame.affineClear 12 (by decide)
  · exact frame.affineClear 13 (by decide)
  · exact frame.affineClear 14 (by decide)
  · exact frame.affineClear 15 (by decide)
  · exact frame.affineClear 16 (by decide)
  · exact frame.affineClear 17 (by decide)
  · exact frame.affineClear 18 (by decide)
  · exact frame.affineClear 21 (by decide)
  · exact frame.affineClear 22 (by decide)
  · exact frame.affineClear 4 (by decide)
  · exact frame.affineClear 5 (by decide)
  · exact frame.affineClear 6 (by decide)
  · exact frame.affineClear 7 (by decide)
  · exact frame.affineClear 9 (by decide)
  · exact positive 0 2 1 (by decide)
  · exact positive 0 2 3 (by decide)
  · exact positive 0 2 4 (by decide)
  · exact positive 0 3 4 (by decide)
  · exact positive 2 3 4 (by decide)

/-- The factors in case 2, using the manuscript's strip and cyclic order. -/
def factors2 : List Expr := [
  bFactor 2 3,
  bFactor 3 4,
  cFactor 1 2,
  cFactor 3 4,
  affineFactor 0,
  affineFactor 1,
  affineFactor 10,
  affineFactor 11,
  affineFactor 12,
  affineFactor 13,
  affineFactor 14,
  affineFactor 15,
  affineFactor 16,
  affineFactor 17,
  affineFactor 18,
  affineFactor 19,
  affineFactor 2,
  affineFactor 20,
  affineFactor 21,
  affineFactor 22,
  affineFactor 4,
  affineFactor 5,
  affineFactor 6,
  affineFactor 8,
  triFactor 0 1 3,
  triFactor 0 3 2,
  triFactor 0 3 4,
  triFactor 0 4 2,
  triFactor 1 3 4,
  triFactor 3 4 2]

private def weights2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case2.txt"

/-- The 45 printed products in case 2 contradict factor nonnegativity. -/
theorem case2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors2, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors2 weights2 (by decide +kernel) z hz h

/-- The cyclic order from Case 2, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order2 (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [0, 1, 3, 4, 2] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case2_false z frame.box
  intro e he
  simp only [factors2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.bClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.bClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 1 2 (by decide) (by decide) (by decide)
  · exact frame.cClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.affineClear 0 (by decide)
  · exact frame.affineClear 1 (by decide)
  · exact frame.affineClear 10 (by decide)
  · exact frame.affineClear 11 (by decide)
  · exact frame.affineClear 12 (by decide)
  · exact frame.affineClear 13 (by decide)
  · exact frame.affineClear 14 (by decide)
  · exact frame.affineClear 15 (by decide)
  · exact frame.affineClear 16 (by decide)
  · exact frame.affineClear 17 (by decide)
  · exact frame.affineClear 18 (by decide)
  · exact frame.affineClear 19 (by decide)
  · exact frame.affineClear 2 (by decide)
  · exact frame.affineClear 20 (by decide)
  · exact frame.affineClear 21 (by decide)
  · exact frame.affineClear 22 (by decide)
  · exact frame.affineClear 4 (by decide)
  · exact frame.affineClear 5 (by decide)
  · exact frame.affineClear 6 (by decide)
  · exact frame.affineClear 8 (by decide)
  · exact positive 0 1 3 (by decide)
  · exact positive 0 3 2 (by decide)
  · exact positive 0 3 4 (by decide)
  · exact positive 0 4 2 (by decide)
  · exact positive 1 3 4 (by decide)
  · exact positive 3 4 2 (by decide)

/-- The factors in case 3, using the manuscript's strip and cyclic order. -/
def factors3 : List Expr := [
  bFactor 2 3,
  bFactor 2 4,
  bFactor 3 4,
  cFactor 2 3,
  affineFactor 0,
  affineFactor 1,
  affineFactor 10,
  affineFactor 13,
  affineFactor 15,
  affineFactor 16,
  affineFactor 17,
  affineFactor 2,
  affineFactor 20,
  affineFactor 21,
  affineFactor 5,
  affineFactor 6,
  affineFactor 7,
  triFactor 0 1 2,
  triFactor 0 1 4,
  triFactor 0 2 3,
  triFactor 0 2 4,
  triFactor 0 4 3,
  triFactor 1 2 4,
  triFactor 2 4 3]

private def weights3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case3.txt"

/-- The 25 printed products in case 3 contradict factor nonnegativity. -/
theorem case3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors3, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors3 weights3 (by decide +kernel) z hz h

/-- The cyclic order from Case 3, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order3 (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [0, 1, 2, 4, 3] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case3_false z frame.box
  intro e he
  simp only [factors3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.bClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.bClear 2 4 (by decide) (by decide) (by decide)
  · exact frame.bClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.affineClear 0 (by decide)
  · exact frame.affineClear 1 (by decide)
  · exact frame.affineClear 10 (by decide)
  · exact frame.affineClear 13 (by decide)
  · exact frame.affineClear 15 (by decide)
  · exact frame.affineClear 16 (by decide)
  · exact frame.affineClear 17 (by decide)
  · exact frame.affineClear 2 (by decide)
  · exact frame.affineClear 20 (by decide)
  · exact frame.affineClear 21 (by decide)
  · exact frame.affineClear 5 (by decide)
  · exact frame.affineClear 6 (by decide)
  · exact frame.affineClear 7 (by decide)
  · exact positive 0 1 2 (by decide)
  · exact positive 0 1 4 (by decide)
  · exact positive 0 2 3 (by decide)
  · exact positive 0 2 4 (by decide)
  · exact positive 0 4 3 (by decide)
  · exact positive 1 2 4 (by decide)
  · exact positive 2 4 3 (by decide)

/-- The factors in case 4, using the manuscript's strip and cyclic order. -/
def factors4 : List Expr := [
  bFactor 1 2,
  bFactor 1 4,
  bFactor 2 3,
  bFactor 2 4,
  bFactor 3 4,
  cFactor 1 2,
  cFactor 3 4,
  affineFactor 0,
  affineFactor 1,
  affineFactor 10,
  affineFactor 11,
  affineFactor 12,
  affineFactor 14,
  affineFactor 15,
  affineFactor 16,
  affineFactor 17,
  affineFactor 18,
  affineFactor 19,
  affineFactor 2,
  affineFactor 20,
  affineFactor 21,
  affineFactor 22,
  affineFactor 3,
  affineFactor 4,
  affineFactor 5,
  affineFactor 6,
  affineFactor 7,
  affineFactor 8,
  affineFactor 9,
  triFactor 0 2 1,
  triFactor 0 3 2,
  triFactor 0 3 4,
  triFactor 0 4 1,
  triFactor 0 4 2,
  triFactor 3 2 1,
  triFactor 3 4 1,
  triFactor 3 4 2,
  triFactor 4 2 1]

private def weights4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case4.txt"

/-- The 55 printed products in case 4 contradict factor nonnegativity. -/
theorem case4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors4, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors4 weights4 (by decide +kernel) z hz h

/-- The cyclic order from Case 4, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order4 (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [0, 3, 4, 2, 1] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case4_false z frame.box
  intro e he
  simp only [factors4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.bClear 1 2 (by decide) (by decide) (by decide)
  · exact frame.bClear 1 4 (by decide) (by decide) (by decide)
  · exact frame.bClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.bClear 2 4 (by decide) (by decide) (by decide)
  · exact frame.bClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 1 2 (by decide) (by decide) (by decide)
  · exact frame.cClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.affineClear 0 (by decide)
  · exact frame.affineClear 1 (by decide)
  · exact frame.affineClear 10 (by decide)
  · exact frame.affineClear 11 (by decide)
  · exact frame.affineClear 12 (by decide)
  · exact frame.affineClear 14 (by decide)
  · exact frame.affineClear 15 (by decide)
  · exact frame.affineClear 16 (by decide)
  · exact frame.affineClear 17 (by decide)
  · exact frame.affineClear 18 (by decide)
  · exact frame.affineClear 19 (by decide)
  · exact frame.affineClear 2 (by decide)
  · exact frame.affineClear 20 (by decide)
  · exact frame.affineClear 21 (by decide)
  · exact frame.affineClear 22 (by decide)
  · exact frame.affineClear 3 (by decide)
  · exact frame.affineClear 4 (by decide)
  · exact frame.affineClear 5 (by decide)
  · exact frame.affineClear 6 (by decide)
  · exact frame.affineClear 7 (by decide)
  · exact frame.affineClear 8 (by decide)
  · exact frame.affineClear 9 (by decide)
  · exact positive 0 2 1 (by decide)
  · exact positive 0 3 2 (by decide)
  · exact positive 0 3 4 (by decide)
  · exact positive 0 4 1 (by decide)
  · exact positive 0 4 2 (by decide)
  · exact positive 3 2 1 (by decide)
  · exact positive 3 4 1 (by decide)
  · exact positive 3 4 2 (by decide)
  · exact positive 4 2 1 (by decide)

/-- The factors in case 5, using the manuscript's strip and cyclic order. -/
def factors5 : List Expr := [
  bFactor 1 2,
  bFactor 1 3,
  bFactor 2 3,
  bFactor 2 4,
  bFactor 3 4,
  cFactor 1 4,
  cFactor 2 3,
  affineFactor 0,
  affineFactor 1,
  affineFactor 10,
  affineFactor 11,
  affineFactor 12,
  affineFactor 13,
  affineFactor 14,
  affineFactor 15,
  affineFactor 16,
  affineFactor 17,
  affineFactor 18,
  affineFactor 19,
  affineFactor 2,
  affineFactor 20,
  affineFactor 21,
  affineFactor 22,
  affineFactor 3,
  affineFactor 4,
  affineFactor 5,
  affineFactor 6,
  affineFactor 7,
  affineFactor 8,
  affineFactor 9,
  triFactor 0 2 1,
  triFactor 0 2 4,
  triFactor 0 3 1,
  triFactor 0 4 1,
  triFactor 0 4 3,
  triFactor 2 3 1,
  triFactor 2 4 3,
  triFactor 4 3 1]

private def weights5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case5.txt"

/-- The 71 printed products in case 5 contradict factor nonnegativity. -/
theorem case5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors5, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors5 weights5 (by decide +kernel) z hz h

/-- The cyclic order from Case 5, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order5 (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [0, 2, 4, 3, 1] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case5_false z frame.box
  intro e he
  simp only [factors5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.bClear 1 2 (by decide) (by decide) (by decide)
  · exact frame.bClear 1 3 (by decide) (by decide) (by decide)
  · exact frame.bClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.bClear 2 4 (by decide) (by decide) (by decide)
  · exact frame.bClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 1 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.affineClear 0 (by decide)
  · exact frame.affineClear 1 (by decide)
  · exact frame.affineClear 10 (by decide)
  · exact frame.affineClear 11 (by decide)
  · exact frame.affineClear 12 (by decide)
  · exact frame.affineClear 13 (by decide)
  · exact frame.affineClear 14 (by decide)
  · exact frame.affineClear 15 (by decide)
  · exact frame.affineClear 16 (by decide)
  · exact frame.affineClear 17 (by decide)
  · exact frame.affineClear 18 (by decide)
  · exact frame.affineClear 19 (by decide)
  · exact frame.affineClear 2 (by decide)
  · exact frame.affineClear 20 (by decide)
  · exact frame.affineClear 21 (by decide)
  · exact frame.affineClear 22 (by decide)
  · exact frame.affineClear 3 (by decide)
  · exact frame.affineClear 4 (by decide)
  · exact frame.affineClear 5 (by decide)
  · exact frame.affineClear 6 (by decide)
  · exact frame.affineClear 7 (by decide)
  · exact frame.affineClear 8 (by decide)
  · exact frame.affineClear 9 (by decide)
  · exact positive 0 2 1 (by decide)
  · exact positive 0 2 4 (by decide)
  · exact positive 0 3 1 (by decide)
  · exact positive 0 4 1 (by decide)
  · exact positive 0 4 3 (by decide)
  · exact positive 2 3 1 (by decide)
  · exact positive 2 4 3 (by decide)
  · exact positive 4 3 1 (by decide)

/-- The factors in case 6, using the manuscript's strip and cyclic order. -/
def factors6 : List Expr := [
  bFactor 2 3,
  bFactor 3 4,
  cFactor 1 2,
  cFactor 2 3,
  cFactor 3 4,
  affineFactor 0,
  affineFactor 13,
  affineFactor 14,
  affineFactor 15,
  affineFactor 16,
  affineFactor 17,
  affineFactor 18,
  affineFactor 19,
  affineFactor 2,
  affineFactor 20,
  affineFactor 21,
  affineFactor 22,
  affineFactor 5,
  affineFactor 6,
  affineFactor 7,
  triFactor 0 1 2,
  triFactor 0 1 4,
  triFactor 0 3 2,
  triFactor 0 4 2,
  triFactor 0 4 3,
  triFactor 4 3 2]

private def weights6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case6.txt"

/-- The 36 printed products in case 6 contradict factor nonnegativity. -/
theorem case6_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors6, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors6 weights6 (by decide +kernel) z hz h

/-- The cyclic order from Case 6, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order6 (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [0, 1, 4, 3, 2] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case6_false z frame.box
  intro e he
  simp only [factors6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.bClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.bClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.cClear 1 2 (by decide) (by decide) (by decide)
  · exact frame.cClear 2 3 (by decide) (by decide) (by decide)
  · exact frame.cClear 3 4 (by decide) (by decide) (by decide)
  · exact frame.affineClear 0 (by decide)
  · exact frame.affineClear 13 (by decide)
  · exact frame.affineClear 14 (by decide)
  · exact frame.affineClear 15 (by decide)
  · exact frame.affineClear 16 (by decide)
  · exact frame.affineClear 17 (by decide)
  · exact frame.affineClear 18 (by decide)
  · exact frame.affineClear 19 (by decide)
  · exact frame.affineClear 2 (by decide)
  · exact frame.affineClear 20 (by decide)
  · exact frame.affineClear 21 (by decide)
  · exact frame.affineClear 22 (by decide)
  · exact frame.affineClear 5 (by decide)
  · exact frame.affineClear 6 (by decide)
  · exact frame.affineClear 7 (by decide)
  · exact positive 0 1 2 (by decide)
  · exact positive 0 1 4 (by decide)
  · exact positive 0 3 2 (by decide)
  · exact positive 0 4 2 (by decide)
  · exact positive 0 4 3 (by decide)
  · exact positive 4 3 2 (by decide)

end Heilbronn.Ten.Corners.U3FourSide
