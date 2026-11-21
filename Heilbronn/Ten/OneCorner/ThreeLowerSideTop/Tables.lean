module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for C1_THREE_LOWER_SIDE_TOP.md. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerSideTop

open Pentagon ThreeLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsRTR1 : List SideFactor := [
  .base (.common (.triangle (3,8,9) false [1,4])),
  .base (.common (.quad (0,8,4,1) true [5,6,9])),
  .base (.common (.affine 25)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.affine 20)),
  .base (.common (.triangle (1,3,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 7)),
  .base (.common (.triangle (1,3,9) true []))]

private def termsRTR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/RT.R1.txt"

theorem rowRTR1_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRTR1, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRTR1.map SideFactor.expr) termsRTR1 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRTR2 : List SideFactor := [
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsRTR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/RT.R2.txt"

theorem rowRTR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRTR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRTR2.map SideFactor.expr) termsRTR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRTR3 : List SideFactor := [
  .base (.common (.triangle (3,6,9) false [])),
  .base (.common (.triangle (6,8,9) false [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (3,6,8) true []))]

private def termsRTR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/RT.R3.txt"

theorem rowRTR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRTR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRTR3.map SideFactor.expr) termsRTR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR0 : List SideFactor := [
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (0,3,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.triangle (0,3,8) true [])),
  .base (.common (.affine 25))]

private def termsTRR0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R0.txt"

theorem rowTRR0_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR0, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR0.map SideFactor.expr) termsTRR0 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR4 : List SideFactor := [
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,8,9) true []))]

private def termsTRR4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R4.txt"

theorem rowTRR4_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR4, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR4.map SideFactor.expr) termsTRR4 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR5 : List SideFactor := [
  .base (.top true false 8 []),
  .side .right_x 1,
  .base (.common (.affine 21)),
  .base (.common (.affine 26)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,8,9) true []))]

private def termsTRR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R5.txt"

theorem rowTRR5_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR5, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR5.map SideFactor.expr) termsTRR5 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR6 : List SideFactor := [
  .side .right_x 1,
  .base (.top false false 8 []),
  .side .right_y 1,
  .base (.top true false 8 []),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.triangle (3,8,9) true [2,4])),
  .base (.common (.affine 20)),
  .base (.common (.affine 21)),
  .base (.common (.affine 26)),
  .base (.common (.affine 22)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.affine 4)),
  .base (.common (.triangle (4,8,9) true []))]

private def termsTRR6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R6.txt"

theorem rowTRR6_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR6, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR6.map SideFactor.expr) termsTRR6 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR7 : List SideFactor := [
  .side .right_dmin 1,
  .side .right_y 1,
  .base (.top false false 8 []),
  .base (.top true false 8 []),
  .side .right_cmax 1,
  .side .right_hmin 1,
  .side .right_d 1,
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,4,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.affine 1)),
  .base (.common (.affine 28)),
  .base (.common (.affine 27)),
  .base (.common (.affine 25)),
  .base (.common (.affine 6)),
  .base (.common (.affine 2)),
  .base (.common (.affine 4)),
  .base (.common (.affine 21)),
  .base (.common (.affine 18)),
  .base (.common (.affine 36)),
  .base (.common (.affine 20)),
  .base (.common (.affine 26)),
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.affine 30)),
  .base (.common (.affine 3)),
  .base (.common (.affine 16)),
  .base (.common (.affine 31)),
  .base (.common (.affine 29)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.global .M2)),
  .base (.common (.global .M3)),
  .base (.common (.affine 17)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (0,4,8) false [])),
  .base (.common (.triangle (0,1,7) false [])),
  .base (.common (.affine 34)),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (0,2,9) true []))]

private def termsTRR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R7.txt"

theorem rowTRR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR7.map SideFactor.expr) termsTRR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR8 : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.quad (0,9,3,1) true [5,6])),
  .base (.common (.quad (1,7,2,3) true [5])),
  .base (.common (.quad (1,7,9,3) true [5])),
  .base (.common (.affine 13)),
  .base (.common (.affine 23)),
  .base (.common (.affine 15)),
  .base (.common (.affine 4)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (4,7,8) false [])),
  .base (.common (.triangle (4,6,8) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 17)),
  .base (.common (.triangle (0,4,8) false [])),
  .base (.common (.affine 25)),
  .base (.common (.triangle (2,4,7) true [])),
  .base (.common (.triangle (4,8,9) true []))]

private def termsTRR8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R8.txt"

theorem rowTRR8_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR8, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR8.map SideFactor.expr) termsTRR8 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTRR9 : List SideFactor := [
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (4,8,9) true []))]

private def termsTRR9 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TR.R9.txt"

theorem rowTRR9_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTRR9, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTRR9.map SideFactor.expr) termsTRR9 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLTR0 : List SideFactor := [
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (2,4,8) true [])),
  .base (.common (.affine 27))]

private def termsLTR0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/LT.R0.txt"

theorem rowLTR0_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLTR0, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLTR0.map SideFactor.expr) termsLTR0 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLTR5 : List SideFactor := [
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (2,4,8) true [])),
  .base (.common (.triangle (2,8,9) true []))]

private def termsLTR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/LT.R5.txt"

theorem rowLTR5_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLTR5, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLTR5.map SideFactor.expr) termsLTR5 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLTR6 : List SideFactor := [
  .base (.common (.triangle (4,8,9) true [2,3])),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (2,4,8) true [])),
  .base (.common (.affine 26)),
  .base (.common (.triangle (2,8,9) true []))]

private def termsLTR6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/LT.R6.txt"

theorem rowLTR6_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLTR6, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLTR6.map SideFactor.expr) termsLTR6 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLTR7 : List SideFactor := [
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsLTR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/LT.R7.txt"

theorem rowLTR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLTR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLTR7.map SideFactor.expr) termsLTR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLTR8 : List SideFactor := [
  .side .left_x 0,
  .base (.top true false 9 []),
  .base (.common (.affine 23)),
  .base (.common (.affine 25)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsLTR8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/LT.R8.txt"

theorem rowLTR8_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLTR8, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLTR8.map SideFactor.expr) termsLTR8 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLTR9 : List SideFactor := [
  .side .left_fmin 0,
  .side .left_x 0,
  .base (.top false false 9 []),
  .side .left_hmax 0,
  .base (.top true false 9 []),
  .side .left_cmin 0,
  .side .left_f 0,
  .base (.top true true 9 []),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .side .left_xmax 0,
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.affine 3)),
  .base (.common (.affine 21)),
  .base (.common (.affine 0)),
  .base (.common (.affine 26)),
  .base (.common (.affine 6)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.affine 12)),
  .base (.common (.affine 23)),
  .base (.common (.affine 37)),
  .base (.common (.affine 20)),
  .base (.common (.affine 25)),
  .base (.common (.affine 27)),
  .base (.common (.affine 22)),
  .base (.common (.affine 29)),
  .base (.common (.affine 36)),
  .base (.common (.affine 14)),
  .base (.common (.affine 7)),
  .base (.common (.global .M1)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.affine 30)),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (0,3,9) true []))]

private def termsLTR9 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/LT.R9.txt"

theorem rowLTR9_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLTR9, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLTR9.map SideFactor.expr) termsLTR9 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTLR1 : List SideFactor := [
  .side .left_y 1,
  .base (.top false false 8 []),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.top true false 8 []),
  .side .left_x 1,
  .base (.common (.triangle (4,8,9) false [1,3])),
  .base (.common (.affine 22)),
  .base (.common (.affine 20)),
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 6)),
  .base (.common (.triangle (1,4,9) true []))]

private def termsTLR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TL.R1.txt"

theorem rowTLR1_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTLR1, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTLR1.map SideFactor.expr) termsTLR1 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTLR2 : List SideFactor := [
  .base (.top false false 8 []),
  .side .left_y 1,
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (1,4,9) true []))]

private def termsTLR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TL.R2.txt"

theorem rowTLR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTLR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTLR2.map SideFactor.expr) termsTLR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTLR3 : List SideFactor := [
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,4,9) true []))]

private def termsTLR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideTop/TL.R3.txt"

theorem rowTLR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTLR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTLR3.map SideFactor.expr) termsTLR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.ThreeLowerSideTop
