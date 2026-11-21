module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for C1_THREE_LOWER_ONE_SIDE.md. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerSideCentral

open Pentagon ThreeLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsRUR0p : List SideFactor := [
  .side .right_x 0,
  .side .right_ymax 0,
  .side .right_cmax 0,
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,2,8) true [9])),
  .base (.common (.quad (0,2,3,1) true [5,6,7,9])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .side .right_y 0,
  .base (.common (.affine 20)),
  .base (.common (.affine 21)),
  .base (.common (.affine 23)),
  .base (.common (.affine 36)),
  .base (.common (.affine 26)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.affine 37)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (2,3,8) false [])),
  .base (.common (.triangle (1,8,9) false []))]

private def termsRUR0p : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R0p.txt"

theorem rowRUR0p_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR0p, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR0p.map SideFactor.expr) termsRUR0p (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR1 : List SideFactor := [
  .base (.common (.triangle (0,3,8) false [])),
  .base (.common (.affine 25)),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (0,3,9) true [])),
  .base (.common (.affine 21))]

private def termsRUR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R1.txt"

theorem rowRUR1_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR1, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR1.map SideFactor.expr) termsRUR1 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR2 : List SideFactor := [
  .side .right_ymax 0,
  .base (.common (.triangle (0,8,9) true [3])),
  .base (.common (.triangle (1,4,9) false [8])),
  .base (.common (.drop 10 (0,1,8) [5,6,9])),
  .base (.common (.triangle (2,8,9) true [3])),
  .base (.common (.quad (0,2,4,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (1,9,3,4) true [8])),
  .base (.common (.affine 6)),
  .base (.common (.affine 21)),
  .base (.common (.affine 25)),
  .base (.common (.affine 1)),
  .base (.common (.affine 20)),
  .base (.common (.affine 37)),
  .base (.common (.affine 26)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 24)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (0,3,8) false [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.affine 36)),
  .base (.common (.triangle (0,3,9) true []))]

private def termsRUR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R2.txt"

theorem rowRUR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR2.map SideFactor.expr) termsRUR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR3 : List SideFactor := [
  .side .right_cmax 0,
  .side .right_ymax 0,
  .base (.common (.quad (0,2,8,5) true [7,9])),
  .base (.common (.affine 37))]

private def termsRUR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R3.txt"

theorem rowRUR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR3.map SideFactor.expr) termsRUR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR4 : List SideFactor := [
  .side .right_ymax 0,
  .side .right_x 0,
  .base (.common (.drop 11 (0,2,8) [9])),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.triangle (2,8,9) true [3])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.affine 27)),
  .base (.common (.affine 25)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (0,8,9) false []))]

private def termsRUR4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R4.txt"

theorem rowRUR4_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR4, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR4.map SideFactor.expr) termsRUR4 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR5 : List SideFactor := [
  .side .right_ymax 0,
  .side .right_x 0,
  .base (.common (.drop 11 (0,2,8) [9])),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.triangle (0,4,9) false [5,8])),
  .base (.common (.triangle (2,8,9) true [3])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.affine 20)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (4,8,9) true []))]

private def termsRUR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R5.txt"

theorem rowRUR5_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR5, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR5.map SideFactor.expr) termsRUR5 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR6 : List SideFactor := [
  .base (.common (.triangle (2,3,8) false [])),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsRUR6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R6.txt"

theorem rowRUR6_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR6, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR6.map SideFactor.expr) termsRUR6 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR7 : List SideFactor := [
  .base (.common (.triangle (2,3,8) false [])),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsRUR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R7.txt"

theorem rowRUR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR7.map SideFactor.expr) termsRUR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsRUR8 : List SideFactor := [
  .side .right_dmin 0,
  .side .right_x 0,
  .side .right_ymax 0,
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .side .right_y 0,
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 10 (0,1,8) [5,6])),
  .base (.common (.triangle (3,8,9) false [2])),
  .base (.common (.quad (0,9,4,1) true [5,6,8])),
  .base (.common (.affine 20)),
  .base (.common (.affine 27)),
  .base (.common (.affine 36)),
  .base (.common (.affine 6)),
  .base (.common (.affine 22)),
  .base (.common (.affine 21)),
  .base (.common (.affine 25)),
  .base (.common (.affine 30)),
  .base (.common (.affine 26)),
  .base (.common (.affine 4)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,3,4) true []))]

private def termsRUR8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/RU.R8.txt"

theorem rowRUR8_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsRUR8, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsRUR8.map SideFactor.expr) termsRUR8 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR3 : List SideFactor := [
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,8,9) true []))]

private def termsURR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R3.txt"

theorem rowURR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR3.map SideFactor.expr) termsURR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR4 : List SideFactor := [
  .side .right_x 1,
  .side .right_dmin 1,
  .base (.common (.triangle (3,8,9) true [2])),
  .base (.common (.affine 21)),
  .base (.common (.affine 26)),
  .base (.common (.affine 22)),
  .base (.common (.affine 25)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 4)),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,8,9) true []))]

private def termsURR4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R4.txt"

theorem rowURR4_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR4, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR4.map SideFactor.expr) termsURR4 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR5 : List SideFactor := [
  .base (.common (.triangle (4,8,9) true [2])),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (2,4,8) true [])),
  .base (.common (.affine 26)),
  .base (.common (.triangle (2,8,9) true []))]

private def termsURR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R5.txt"

theorem rowURR5_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR5, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR5.map SideFactor.expr) termsURR5 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR6mm : List SideFactor := [
  .side .right_cmax 1,
  .side .right_dmin 1,
  .base (.common (.drop 10 (0,1,8) [5,6,7])),
  .side .right_x 1,
  .base (.common (.triangle (0,5,8) false [7])),
  .base (.common (.triangle (2,3,4) true [8])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,8,4,1) true [5,6,7])),
  .base (.common (.quad (0,9,8,5) true [7])),
  .base (.common (.mesh (0,1,8,5,6,7) true 2)),
  .side .right_support 1,
  .base (.common (.affine 2)),
  .base (.common (.affine 29)),
  .base (.common (.affine 24)),
  .base (.common (.affine 36)),
  .base (.common (.affine 4)),
  .base (.common (.affine 26)),
  .base (.common (.affine 1)),
  .base (.common (.affine 34)),
  .base (.common (.global .ED)),
  .base (.common (.affine 20)),
  .base (.common (.affine 37)),
  .base (.common (.affine 11)),
  .base (.common (.affine 21)),
  .base (.common (.affine 27)),
  .base (.common (.affine 23)),
  .base (.common (.affine 30)),
  .base (.common (.affine 22)),
  .base (.common (.affine 25)),
  .base (.common (.affine 5)),
  .base (.common (.affine 31)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,5) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 6)),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.affine 10)),
  .base (.common (.affine 35)),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,2,3) true [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (0,2,9) true []))]

private def termsURR6mm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R6mm.txt"

theorem rowURR6mm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR6mm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR6mm.map SideFactor.expr) termsURR6mm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR6mpm : List SideFactor := [
  .side .right_ymax 1,
  .side .right_cmax 1,
  .side .right_x 1,
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 10 (0,1,8) [5,6])),
  .base (.common (.drop 11 (0,2,8) [7])),
  .side .right_dmin 1,
  .side .right_y 1,
  .side .right_d 1,
  .base (.common (.triangle (0,2,6) true [7])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,4) true [5,7,8])),
  .base (.common (.quad (0,2,9,6) true [7])),
  .base (.common (.quad (0,9,3,4) true [5,7,8])),
  .base (.common (.quad (0,7,8,4) true [5])),
  .base (.common (.quad (1,6,2,8) true [5])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.quad (2,9,3,4) true [8])),
  .base (.common (.quad (4,6,9,8) true [5])),
  .base (.common (.affine 25)),
  .base (.common (.affine 28)),
  .base (.common (.affine 34)),
  .base (.common (.affine 1)),
  .base (.common (.global .CAPZXP)),
  .base (.common (.global .CAPZXQ)),
  .base (.common (.global .EF)),
  .base (.common (.affine 11)),
  .base (.common (.affine 21)),
  .base (.common (.affine 14)),
  .base (.common (.affine 31)),
  .base (.common (.affine 15)),
  .base (.common (.affine 16)),
  .base (.common (.affine 37)),
  .base (.common (.affine 2)),
  .base (.common (.affine 20)),
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 6)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.affine 12)),
  .base (.common (.affine 17)),
  .base (.common (.affine 19)),
  .base (.common (.affine 22)),
  .base (.common (.affine 26)),
  .base (.common (.affine 29)),
  .base (.common (.affine 36)),
  .base (.common (.affine 18)),
  .base (.common (.affine 33)),
  .base (.common (.affine 30)),
  .base (.common (.affine 3)),
  .base (.common (.affine 5)),
  .base (.common (.affine 8)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 32)),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.affine 10)),
  .base (.common (.affine 13)),
  .base (.common (.triangle (2,6,8) false [])),
  .base (.common (.triangle (2,6,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,2,6) false [])),
  .base (.common (.triangle (0,1,7) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,7,9) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,7) false [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (2,5,7) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (2,6,7) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,7,8) true [])),
  .base (.common (.triangle (5,7,8) true [])),
  .base (.common (.triangle (5,7,9) true [])),
  .base (.common (.triangle (5,6,9) true [])),
  .base (.common (.triangle (5,6,7) true []))]

private def termsURR6mpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R6mpm.txt"

theorem rowURR6mpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR6mpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR6mpm.map SideFactor.expr) termsURR6mpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR6mpp : List SideFactor := [
  .side .right_ymax 1,
  .side .right_x 1,
  .base (.common (.ear .CDF1_fmax)),
  .side .right_cmax 1,
  .base (.common (.drop 11 (0,2,8) [7])),
  .base (.common (.drop 13 (0,2,9) [7])),
  .side .right_d 1,
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (3,4,9) true [8])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,4,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,4) true [5,7])),
  .base (.common (.quad (2,9,3,4) true [8])),
  .base (.common (.affine 25)),
  .base (.common (.affine 34)),
  .base (.common (.affine 5)),
  .base (.common (.affine 37)),
  .base (.common (.affine 23)),
  .base (.common (.affine 30)),
  .base (.common (.global .EF)),
  .base (.common (.affine 1)),
  .base (.common (.affine 16)),
  .base (.common (.affine 36)),
  .base (.common (.affine 18)),
  .base (.common (.affine 2)),
  .base (.common (.affine 26)),
  .base (.common (.affine 29)),
  .base (.common (.affine 4)),
  .base (.common (.affine 21)),
  .base (.common (.affine 24)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (2,4,7) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.affine 7)),
  .base (.common (.triangle (0,7,9) true []))]

private def termsURR6mpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R6mpp.txt"

theorem rowURR6mpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR6mpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR6mpp.map SideFactor.expr) termsURR6mpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR6p : List SideFactor := [
  .side .right_x 1,
  .side .right_cmax 1,
  .side .right_hmin 1,
  .side .right_ymax 1,
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .side .right_dmin 1,
  .side .right_y 1,
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,2,8) true [5,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,4) true [5,7])),
  .base (.common (.quad (0,2,9,5) true [7])),
  .base (.common (.affine 25)),
  .base (.common (.affine 17)),
  .base (.common (.affine 19)),
  .base (.common (.affine 20)),
  .base (.common (.affine 30)),
  .base (.common (.affine 31)),
  .base (.common (.affine 5)),
  .base (.common (.affine 1)),
  .base (.common (.affine 10)),
  .base (.common (.affine 6)),
  .base (.common (.affine 9)),
  .base (.common (.affine 23)),
  .base (.common (.affine 11)),
  .base (.common (.affine 16)),
  .base (.common (.affine 28)),
  .base (.common (.affine 34)),
  .base (.common (.affine 18)),
  .base (.common (.affine 36)),
  .base (.common (.affine 26)),
  .base (.common (.affine 2)),
  .base (.common (.affine 21)),
  .base (.common (.affine 29)),
  .base (.common (.affine 35)),
  .base (.common (.affine 22)),
  .base (.common (.affine 27)),
  .base (.common (.affine 4)),
  .base (.common (.affine 8)),
  .base (.common (.affine 7)),
  .base (.common (.global .M2)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (3,5,8) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.affine 3)),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (0,2,3) true [])),
  .base (.common (.triangle (0,2,9) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,5,8) true []))]

private def termsURR6p : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R6p.txt"

theorem rowURR6p_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR6p, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR6p.map SideFactor.expr) termsURR6p (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR7mpm : List SideFactor := [
  .side .right_cmax 1,
  .side .right_x 1,
  .base (.common (.drop 10 (0,1,8) [5,6])),
  .base (.common (.drop 11 (0,2,8) [7])),
  .side .right_ymax 1,
  .side .right_hmin 1,
  .base (.common (.triangle (0,2,6) true [7])),
  .base (.common (.triangle (0,2,8) true [7])),
  .base (.common (.triangle (0,4,8) false [5])),
  .base (.common (.triangle (4,6,9) true [5,8])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,4) true [5,7,8])),
  .base (.common (.triangle (0,2,4) true [5,7])),
  .base (.common (.quad (0,2,9,6) true [7])),
  .base (.common (.quad (1,6,2,8) true [5])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.quad (2,9,4,6) true [5,8])),
  .base (.common (.affine 25)),
  .base (.common (.affine 13)),
  .base (.common (.affine 17)),
  .base (.common (.affine 2)),
  .base (.common (.affine 29)),
  .base (.common (.affine 28)),
  .base (.common (.affine 34)),
  .base (.common (.affine 1)),
  .base (.common (.global .CAPZXP)),
  .base (.common (.global .CAPZXQ)),
  .base (.common (.affine 14)),
  .base (.common (.affine 31)),
  .base (.common (.affine 15)),
  .base (.common (.affine 16)),
  .base (.common (.affine 35)),
  .base (.common (.affine 37)),
  .base (.common (.affine 24)),
  .base (.common (.affine 20)),
  .base (.common (.affine 21)),
  .base (.common (.affine 23)),
  .base (.common (.affine 27)),
  .base (.common (.affine 6)),
  .base (.common (.affine 11)),
  .base (.common (.affine 9)),
  .base (.common (.affine 10)),
  .base (.common (.affine 12)),
  .base (.common (.affine 19)),
  .base (.common (.affine 33)),
  .base (.common (.affine 36)),
  .base (.common (.affine 18)),
  .base (.common (.affine 26)),
  .base (.common (.affine 22)),
  .base (.common (.affine 3)),
  .base (.common (.affine 7)),
  .base (.common (.global .M2)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 32)),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.triangle (2,6,8) false [])),
  .base (.common (.triangle (2,6,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (0,4,7) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,1,7) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,7,9) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,7) false [])),
  .base (.common (.triangle (2,5,7) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (2,6,7) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (4,7,9) true [])),
  .base (.common (.triangle (4,5,8) true [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,7,8) true [])),
  .base (.common (.triangle (5,7,8) true [])),
  .base (.common (.triangle (5,7,9) true [])),
  .base (.common (.triangle (5,6,9) true [])),
  .base (.common (.triangle (5,6,7) true []))]

private def termsURR7mpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R7mpm.txt"

theorem rowURR7mpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR7mpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR7mpm.map SideFactor.expr) termsURR7mpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR7mpp : List SideFactor := [
  .side .right_ymax 1,
  .side .right_x 1,
  .side .right_cmax 1,
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.affine 37)),
  .base (.common (.global .EF)),
  .base (.common (.affine 1)),
  .base (.common (.affine 16)),
  .base (.common (.affine 18)),
  .base (.common (.affine 36)),
  .base (.common (.affine 2)),
  .base (.common (.affine 29)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,4,7) true [])),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,7,9) true []))]

private def termsURR7mpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R7mpp.txt"

theorem rowURR7mpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR7mpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR7mpp.map SideFactor.expr) termsURR7mpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR7pmm : List SideFactor := [
  .side .right_ymax 1,
  .side .right_cmax 1,
  .side .right_d 1,
  .side .right_x 1,
  .side .right_dmin 1,
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (0,2,6) true [7])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,6) true [7])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.quad (1,9,3,4) true [8])),
  .base (.common (.quad (1,7,9,3) true [5])),
  .base (.common (.quad (1,6,9,4) true [5,8])),
  .base (.common (.affine 34)),
  .base (.common (.affine 1)),
  .base (.common (.affine 12)),
  .base (.common (.affine 25)),
  .base (.common (.affine 28)),
  .base (.common (.global .CAPZXQ)),
  .base (.common (.global .ED)),
  .base (.common (.global .EF)),
  .base (.common (.affine 14)),
  .base (.common (.affine 31)),
  .base (.common (.affine 15)),
  .base (.common (.affine 16)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 37)),
  .base (.common (.affine 2)),
  .base (.common (.affine 6)),
  .base (.common (.affine 7)),
  .base (.common (.affine 8)),
  .base (.common (.affine 9)),
  .base (.common (.affine 11)),
  .base (.common (.affine 17)),
  .base (.common (.affine 19)),
  .base (.common (.affine 26)),
  .base (.common (.affine 24)),
  .base (.common (.affine 33)),
  .base (.common (.affine 29)),
  .base (.common (.affine 36)),
  .base (.common (.affine 18)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.affine 30)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.affine 10)),
  .base (.common (.affine 13)),
  .base (.common (.triangle (2,6,9) false [])),
  .base (.common (.triangle (4,5,6) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.affine 3)),
  .base (.common (.triangle (0,1,5) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,7,9) false [])),
  .base (.common (.affine 32)),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,7) false [])),
  .base (.common (.triangle (2,5,7) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (2,6,7) true [])),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (5,7,9) true [])),
  .base (.common (.triangle (5,6,9) true [])),
  .base (.common (.triangle (5,6,7) true []))]

private def termsURR7pmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R7pmm.txt"

theorem rowURR7pmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR7pmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR7pmm.map SideFactor.expr) termsURR7pmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR7pmp : List SideFactor := [
  .side .right_ymax 1,
  .side .right_x 1,
  .side .right_cmax 1,
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.affine 37)),
  .base (.common (.affine 16)),
  .base (.common (.affine 18)),
  .base (.common (.affine 36)),
  .base (.common (.affine 2)),
  .base (.common (.affine 29)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,4,7) true [])),
  .base (.common (.affine 1)),
  .base (.common (.triangle (1,3,4) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,7,9) true []))]

private def termsURR7pmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R7pmp.txt"

theorem rowURR7pmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR7pmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR7pmp.map SideFactor.expr) termsURR7pmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR7pp : List SideFactor := [
  .side .right_cmax 1,
  .side .right_x 1,
  .base (.common (.triangle (0,2,5) true [7])),
  .side .right_ymax 1,
  .base (.common (.triangle (0,2,8) true [5,6,7])),
  .base (.common (.quad (0,2,4,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,8) true [5,6,7])),
  .base (.common (.quad (0,2,9,5) true [7])),
  .base (.common (.quad (0,2,9,8) true [5,6,7])),
  .base (.common (.quad (0,9,3,8) true [5,6])),
  .base (.common (.mesh (0,2,8,5,7,6) false 2)),
  .side .right_y 1,
  .base (.common (.affine 20)),
  .base (.common (.affine 1)),
  .base (.common (.affine 24)),
  .base (.common (.affine 36)),
  .base (.common (.affine 37)),
  .base (.common (.affine 6)),
  .base (.common (.affine 9)),
  .base (.common (.affine 21)),
  .base (.common (.affine 25)),
  .base (.common (.affine 22)),
  .base (.common (.affine 27)),
  .base (.common (.affine 10)),
  .base (.common (.affine 23)),
  .base (.common (.affine 31)),
  .base (.common (.affine 26)),
  .base (.common (.affine 5)),
  .base (.common (.affine 29)),
  .base (.common (.triangle (2,3,9) false [])),
  .base (.common (.triangle (2,5,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 34)),
  .base (.common (.affine 35)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,1,4) false [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.triangle (1,5,8) true [])),
  .base (.common (.affine 30))]

private def termsURR7pp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R7pp.txt"

theorem rowURR7pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR7pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR7pp.map SideFactor.expr) termsURR7pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsURR8 : List SideFactor := [
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.triangle (1,3,8) true [])),
  .base (.common (.affine 25))]

private def termsURR8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UR.R8.txt"

theorem rowURR8_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsURR8, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsURR8.map SideFactor.expr) termsURR8 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR0 : List SideFactor := [
  .side .left_xmax 0,
  .side .left_y 0,
  .base (.common (.drop 10 (0,1,8) [9])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (1,8,9) false [4])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.affine 25)),
  .base (.common (.affine 27)),
  .base (.common (.affine 36)),
  .base (.common (.triangle (0,8,9) true []))]

private def termsLUR0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R0.txt"

theorem rowLUR0_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR0, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR0.map SideFactor.expr) termsLUR0 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR1 : List SideFactor := [
  .side .left_xmax 0,
  .side .left_y 0,
  .base (.common (.drop 10 (0,1,8) [9])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (1,8,9) false [4])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.affine 25)),
  .base (.common (.affine 27)),
  .base (.common (.affine 36)),
  .base (.common (.triangle (0,8,9) true []))]

private def termsLUR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R1.txt"

theorem rowLUR1_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR1, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR1.map SideFactor.expr) termsLUR1 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR2 : List SideFactor := [
  .side .left_xmax 0,
  .side .left_y 0,
  .base (.common (.drop 10 (0,1,8) [9])),
  .side .left_cmin 0,
  .base (.common (.spread (0,2,4,1) true 5 9 0 4 true (1457/250))),
  .base (.common (.spread (0,2,4,1) true 7 9 2 1 false (1457/250))),
  .base (.common (.spread (0,2,4,1) true 7 9 2 1 true (1457/250))),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,5,4,1) true [6,9])),
  .base (.common (.affine 23)),
  .base (.common (.affine 36)),
  .base (.common (.affine 6)),
  .base (.common (.affine 0)),
  .base (.common (.affine 37)),
  .base (.common (.affine 22)),
  .base (.common (.affine 25)),
  .base (.common (.affine 31)),
  .base (.common (.affine 27)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.affine 3)),
  .base (.common (.triangle (0,8,9) true [])),
  .base (.common (.affine 1))]

private def termsLUR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R2.txt"

theorem rowLUR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR2.map SideFactor.expr) termsLUR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR3 : List SideFactor := [
  .side .left_xmax 0,
  .base (.common (.triangle (0,8,9) false [4])),
  .base (.common (.triangle (1,8,9) false [4])),
  .base (.common (.triangle (2,3,9) true [8])),
  .base (.common (.drop 11 (0,2,8) [5,7,9])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (2,3,4,9) true [8])),
  .base (.common (.affine 4)),
  .base (.common (.affine 23)),
  .base (.common (.affine 27)),
  .base (.common (.affine 3)),
  .base (.common (.affine 22)),
  .base (.common (.affine 36)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.affine 26)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (0,4,9) false [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (0,4,8) true []))]

private def termsLUR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R3.txt"

theorem rowLUR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR3.map SideFactor.expr) termsLUR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR4 : List SideFactor := [
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (0,4,9) false [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (0,4,8) true [])),
  .base (.common (.affine 27))]

private def termsLUR4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R4.txt"

theorem rowLUR4_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR4, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR4.map SideFactor.expr) termsLUR4 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR5m : List SideFactor := [
  .side .left_y 0,
  .side .left_xmax 0,
  .side .left_hmax 0,
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (1,2,8) true [9])),
  .base (.common (.quad (0,2,4,1) true [5,6,7,9])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .side .left_x 0,
  .base (.common (.affine 22)),
  .base (.common (.affine 23)),
  .base (.common (.affine 21)),
  .base (.common (.affine 37)),
  .base (.common (.affine 24)),
  .base (.common (.affine 25)),
  .base (.common (.affine 26)),
  .base (.common (.affine 36)),
  .base (.common (.affine 6)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (1,4,8) true []))]

private def termsLUR5m : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R5m.txt"

theorem rowLUR5m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR5m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR5m.map SideFactor.expr) termsLUR5m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR6 : List SideFactor := [
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (0,4,9) false [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (0,4,8) true [])),
  .base (.common (.affine 27))]

private def termsLUR6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R6.txt"

theorem rowLUR6_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR6, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR6.map SideFactor.expr) termsLUR6 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7mm : List SideFactor := [
  .side .left_xmax 0,
  .side .left_y 0,
  .side .left_hmax 0,
  .base (.common (.triangle (0,2,6) true [7])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.affine 34)),
  .base (.common (.affine 0)),
  .base (.common (.affine 37)),
  .base (.common (.affine 12)),
  .base (.common (.affine 14)),
  .base (.common (.affine 29)),
  .base (.common (.affine 36)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.affine 11)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 13)),
  .base (.common (.triangle (1,3,6) false [])),
  .base (.common (.affine 3)),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,6,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (1,4,8) true []))]

private def termsLUR7mm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7mm.txt"

theorem rowLUR7mm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7mm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7mm.map SideFactor.expr) termsLUR7mm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7mpm : List SideFactor := [
  .side .left_hmax 0,
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.mesh (0,1,9,5,6,7) true 2)),
  .base (.common (.affine 3)),
  .base (.common (.affine 37)),
  .base (.common (.affine 25)),
  .base (.common (.affine 30)),
  .base (.common (.affine 27)),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.affine 0)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.affine 34))]

private def termsLUR7mpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7mpm.txt"

theorem rowLUR7mpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7mpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7mpm.map SideFactor.expr) termsLUR7mpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7mppmm : List SideFactor := [
  .side .left_fmin 0,
  .side .left_hmax 0,
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (2,3,4) true [9])),
  .base (.common (.spread (0,2,3,1) true 6 9 0 3 true (1457/250))),
  .base (.common (.quad (0,9,3,1) true [5,6])),
  .base (.common (.quad (0,2,5,6) true [7])),
  .side .left_support 0,
  .base (.common (.affine 34)),
  .base (.common (.affine 27)),
  .base (.common (.affine 3)),
  .base (.common (.affine 0)),
  .base (.common (.affine 29)),
  .base (.common (.global .CAPCDY)),
  .base (.common (.global .ED)),
  .base (.common (.affine 12)),
  .base (.common (.affine 23)),
  .base (.common (.affine 37)),
  .base (.common (.affine 14)),
  .base (.common (.affine 36)),
  .base (.common (.affine 4)),
  .base (.common (.affine 25)),
  .base (.common (.affine 30)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.global .M1)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 13)),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (3,5,9) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (0,6,8) true []))]

private def termsLUR7mppmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7mppmm.txt"

theorem rowLUR7mppmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7mppmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7mppmm.map SideFactor.expr) termsLUR7mppmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7mppmpm : List SideFactor := [
  .side .left_hmax 0,
  .side .left_x 0,
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.drop 13 (0,2,9) [7])),
  .side .left_y 0,
  .side .left_fmin 0,
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,4,9) false [5])),
  .base (.common (.triangle (0,6,9) false [5])),
  .base (.common (.triangle (2,6,8) false [5])),
  .base (.common (.triangle (2,6,9) false [5])),
  .base (.common (.quad (0,9,3,1) true [5,6])),
  .base (.common (.quad (0,2,9,6) true [5,7])),
  .base (.common (.spread (0,2,9,6) true 5 7 0 9 false (1457/250))),
  .base (.common (.spread (0,2,9,6) true 5 7 2 6 true (1457/250))),
  .base (.common (.quad (0,9,3,4) true [5])),
  .base (.common (.quad (0,9,3,6) true [5])),
  .base (.common (.quad (0,7,9,6) true [5])),
  .base (.common (.quad (1,6,2,8) true [5])),
  .base (.common (.quad (2,9,6,7) true [5])),
  .base (.common (.affine 3)),
  .base (.common (.affine 7)),
  .base (.common (.affine 20)),
  .base (.common (.affine 30)),
  .base (.common (.affine 32)),
  .base (.common (.affine 35)),
  .base (.common (.affine 0)),
  .base (.common (.affine 25)),
  .base (.common (.affine 34)),
  .base (.common (.affine 11)),
  .base (.common (.affine 12)),
  .base (.common (.affine 31)),
  .base (.common (.affine 23)),
  .base (.common (.affine 26)),
  .base (.common (.affine 37)),
  .base (.common (.affine 13)),
  .base (.common (.affine 14)),
  .base (.common (.affine 27)),
  .base (.common (.affine 29)),
  .base (.common (.affine 15)),
  .base (.common (.affine 22)),
  .base (.common (.affine 36)),
  .base (.common (.affine 4)),
  .base (.common (.affine 6)),
  .base (.common (.affine 5)),
  .base (.common (.affine 9)),
  .base (.common (.global .M1)),
  .base (.common (.triangle (2,5,8) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 21)),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (5,6,8) false [])),
  .base (.common (.triangle (5,6,9) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,4,9) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.affine 10)),
  .base (.common (.triangle (3,5,9) true [])),
  .base (.common (.triangle (3,6,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (0,3,4) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (0,6,8) true [])),
  .base (.common (.affine 8))]

private def termsLUR7mppmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7mppmpm.txt"

theorem rowLUR7mppmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7mppmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7mppmpm.map SideFactor.expr) termsLUR7mppmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7mppmpp : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [7])),
  .side .left_y 0,
  .side .left_hmax 0,
  .side .left_xmax 0,
  .side .left_cmin 0,
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,8,9) false [5,6])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (1,6,9) true [5])),
  .base (.common (.quad (0,2,9,6) true [7])),
  .base (.common (.quad (1,6,7,2) true [5])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.quad (2,9,8,6) true [5])),
  .side .left_support 0,
  .base (.common (.affine 34)),
  .base (.common (.affine 18)),
  .base (.common (.affine 14)),
  .base (.common (.global .CAPHFY)),
  .base (.common (.global .CAPZXP)),
  .base (.common (.affine 23)),
  .base (.common (.affine 3)),
  .base (.common (.global .CAPZXQ)),
  .base (.common (.affine 12)),
  .base (.common (.affine 35)),
  .base (.common (.affine 37)),
  .base (.common (.affine 15)),
  .base (.common (.affine 25)),
  .base (.common (.affine 29)),
  .base (.common (.affine 31)),
  .base (.common (.affine 17)),
  .base (.common (.affine 19)),
  .base (.common (.affine 20)),
  .base (.common (.affine 24)),
  .base (.common (.affine 26)),
  .base (.common (.affine 36)),
  .base (.common (.affine 22)),
  .base (.common (.affine 27)),
  .base (.common (.affine 32)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.affine 21)),
  .base (.common (.global .M4)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (2,5,8) false [])),
  .base (.common (.triangle (4,5,6) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 13)),
  .base (.common (.affine 16)),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,7) false [])),
  .base (.common (.triangle (5,8,9) false [])),
  .base (.common (.triangle (5,7,8) false [])),
  .base (.common (.triangle (6,8,9) false [])),
  .base (.common (.triangle (2,4,9) true [])),
  .base (.common (.affine 33)),
  .base (.common (.triangle (2,4,7) true [])),
  .base (.common (.triangle (2,6,7) true [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (1,7,8) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.affine 10)),
  .base (.common (.triangle (1,6,9) true [])),
  .base (.common (.triangle (1,6,7) true [])),
  .base (.common (.triangle (0,2,6) true [])),
  .base (.common (.triangle (0,7,9) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (0,6,8) true [])),
  .base (.common (.affine 0)),
  .base (.common (.triangle (5,6,9) true []))]

private def termsLUR7mppmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7mppmpp.txt"

theorem rowLUR7mppmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7mppmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7mppmpp.map SideFactor.expr) termsLUR7mppmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7pm : List SideFactor := [
  .side .left_xmax 0,
  .side .left_y 0,
  .side .left_hmax 0,
  .base (.common (.triangle (0,2,6) true [7])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.affine 34)),
  .base (.common (.affine 0)),
  .base (.common (.affine 37)),
  .base (.common (.affine 12)),
  .base (.common (.affine 14)),
  .base (.common (.affine 29)),
  .base (.common (.affine 36)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.affine 11)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 13)),
  .base (.common (.triangle (1,3,6) false [])),
  .base (.common (.affine 3)),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,6,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (1,4,8) true []))]

private def termsLUR7pm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7pm.txt"

theorem rowLUR7pm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7pm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7pm.map SideFactor.expr) termsLUR7pm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7ppmmm : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .side .left_fmin 0,
  .side .left_cmin 0,
  .base (.common (.triangle (2,3,4) true [9])),
  .side .left_support 0,
  .base (.common (.global .ED)),
  .base (.common (.affine 29)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (0,3,9) true []))]

private def termsLUR7ppmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7ppmmm.txt"

theorem rowLUR7ppmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7ppmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7ppmmm.map SideFactor.expr) termsLUR7ppmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7ppmmpm : List SideFactor := [
  .side .left_hmax 0,
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .side .left_y 0,
  .side .left_xmax 0,
  .base (.common (.drop 11 (0,2,8) [5,6,7])),
  .side .left_x 0,
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (0,2,5) true [7])),
  .base (.common (.triangle (0,4,8) true [6,9])),
  .base (.common (.triangle (0,8,9) false [6])),
  .base (.common (.triangle (2,7,9) false [5])),
  .base (.common (.spread (0,2,4,1) true 7 9 0 4 true (1457/250))),
  .base (.common (.quad (0,3,4,1) true [6,9])),
  .base (.common (.quad (0,7,8,1) true [6])),
  .base (.common (.quad (0,7,9,1) true [6])),
  .base (.common (.quad (0,9,8,1) true [6])),
  .base (.common (.spread (0,2,4,8) true 5 9 2 8 false (1457/250))),
  .base (.common (.quad (0,2,5,6) true [7])),
  .base (.common (.quad (0,5,4,8) true [6,9])),
  .base (.common (.quad (1,6,7,2) true [5])),
  .base (.common (.quad (2,9,8,7) true [5])),
  .base (.common (.affine 30)),
  .base (.common (.affine 10)),
  .base (.common (.affine 23)),
  .base (.common (.affine 33)),
  .base (.common (.affine 18)),
  .base (.common (.affine 20)),
  .base (.common (.affine 3)),
  .base (.common (.affine 0)),
  .base (.common (.global .CAPZXQ)),
  .base (.common (.affine 12)),
  .base (.common (.affine 17)),
  .base (.common (.affine 24)),
  .base (.common (.affine 11)),
  .base (.common (.affine 16)),
  .base (.common (.affine 34)),
  .base (.common (.affine 37)),
  .base (.common (.affine 13)),
  .base (.common (.affine 35)),
  .base (.common (.affine 14)),
  .base (.common (.affine 29)),
  .base (.common (.affine 31)),
  .base (.common (.affine 25)),
  .base (.common (.affine 32)),
  .base (.common (.affine 26)),
  .base (.common (.affine 27)),
  .base (.common (.affine 15)),
  .base (.common (.affine 21)),
  .base (.common (.affine 36)),
  .base (.common (.affine 28)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.global .M4)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (4,7,9) false [])),
  .base (.common (.triangle (4,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.affine 6)),
  .base (.common (.triangle (0,6,9) false [])),
  .base (.common (.triangle (0,6,7) false [])),
  .base (.common (.triangle (5,7,8) false [])),
  .base (.common (.triangle (5,7,9) false [])),
  .base (.common (.triangle (2,5,7) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (1,7,8) true [])),
  .base (.common (.triangle (1,7,9) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (1,6,7) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,2,6) true [])),
  .base (.common (.triangle (0,3,9) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.triangle (0,5,9) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (0,6,8) true []))]

private def termsLUR7ppmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7ppmmpm.txt"

theorem rowLUR7ppmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7ppmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7ppmmpm.map SideFactor.expr) termsLUR7ppmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7ppmmpp : List SideFactor := [
  .side .left_y 0,
  .side .left_xmax 0,
  .base (.common (.drop 12 (0,1,9) [6])),
  .side .left_hmax 0,
  .side .left_x 0,
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (0,7,9) true [5])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (1,7,9) true [5])),
  .base (.common (.triangle (2,4,8) true [9])),
  .base (.common (.triangle (4,7,8) false [5,9])),
  .base (.common (.triangle (7,8,9) false [5])),
  .base (.common (.spread (0,2,4,1) true 7 9 0 4 false (1457/250))),
  .base (.common (.spread (0,2,4,1) true 7 9 0 4 true (1457/250))),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,7,8,1) true [6])),
  .base (.common (.spread (0,2,4,8) true 5 9 0 4 true (1457/250))),
  .base (.common (.spread (0,2,4,8) true 7 9 2 8 false (1457/250))),
  .base (.common (.quad (0,7,4,6) true [5])),
  .base (.common (.quad (0,7,4,9) true [5])),
  .base (.common (.quad (0,7,9,6) true [5])),
  .base (.common (.quad (0,7,9,8) true [5,6])),
  .base (.common (.spread (0,7,9,8) true 5 6 0 9 true (1457/250))),
  .base (.common (.quad (1,7,2,8) true [5])),
  .base (.common (.quad (1,7,2,9) true [5])),
  .base (.common (.mesh (0,2,8,5,7,6) false 1)),
  .base (.common (.affine 18)),
  .base (.common (.affine 0)),
  .base (.common (.affine 11)),
  .base (.common (.affine 23)),
  .base (.common (.affine 33)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 22)),
  .base (.common (.affine 5)),
  .base (.common (.affine 30)),
  .base (.common (.affine 7)),
  .base (.common (.affine 12)),
  .base (.common (.affine 26)),
  .base (.common (.affine 13)),
  .base (.common (.affine 14)),
  .base (.common (.affine 25)),
  .base (.common (.affine 16)),
  .base (.common (.affine 17)),
  .base (.common (.affine 36)),
  .base (.common (.affine 28)),
  .base (.common (.affine 31)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 20)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (4,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 15)),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (5,8,9) false [])),
  .base (.common (.triangle (5,7,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (3,4,7) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (0,2,8) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.triangle (5,7,9) true [])),
  .base (.common (.affine 6))]

private def termsLUR7ppmmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7ppmmpp.txt"

theorem rowLUR7ppmmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7ppmmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7ppmmpp.map SideFactor.expr) termsLUR7ppmmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7ppmp : List SideFactor := [
  .base (.common (.drop 12 (0,1,9) [6])),
  .side .left_xmax 0,
  .base (.common (.ear .HDF1_dmax)),
  .side .left_y 0,
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (1,3,8) true [9])),
  .base (.common (.triangle (2,3,8) true [9])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .side .left_hmax 0,
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,9,8,1) true [6])),
  .base (.common (.quad (0,2,9,8) true [5,6,7])),
  .base (.common (.affine 4)),
  .base (.common (.affine 0)),
  .base (.common (.affine 23)),
  .base (.common (.global .ED)),
  .base (.common (.affine 14)),
  .base (.common (.affine 37)),
  .base (.common (.affine 27)),
  .base (.common (.affine 3)),
  .base (.common (.affine 26)),
  .base (.common (.affine 30)),
  .base (.common (.affine 36)),
  .base (.common (.affine 21)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.global .M1)),
  .base (.common (.affine 22)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 15)),
  .base (.common (.triangle (0,6,9) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (0,2,6) true [])),
  .base (.common (.triangle (0,6,8) true []))]

private def termsLUR7ppmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7ppmp.txt"

theorem rowLUR7ppmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7ppmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7ppmp.map SideFactor.expr) termsLUR7ppmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR7ppp : List SideFactor := [
  .side .left_hmax 0,
  .base (.common (.drop 13 (0,2,9) [5,6,7])),
  .side .left_fmin 0,
  .side .left_y 0,
  .side .left_cmin 0,
  .side .left_xmax 0,
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (1,6,2,8) true [5])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.mesh (0,2,9,5,7,6) false 2)),
  .base (.common (.affine 23)),
  .base (.common (.affine 22)),
  .base (.common (.affine 6)),
  .base (.common (.global .EF)),
  .base (.common (.affine 20)),
  .base (.common (.affine 25)),
  .base (.common (.affine 36)),
  .base (.common (.affine 24)),
  .base (.common (.affine 30)),
  .base (.common (.affine 31)),
  .base (.common (.affine 26)),
  .base (.common (.affine 29)),
  .base (.common (.affine 3)),
  .base (.common (.affine 9)),
  .base (.common (.global .M3)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 0)),
  .base (.common (.affine 14)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.affine 34)),
  .base (.common (.affine 35)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 4)),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (0,1,9) false [])),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (0,6,9) true []))]

private def termsLUR7ppp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R7ppp.txt"

theorem rowLUR7ppp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR7ppp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR7ppp.map SideFactor.expr) termsLUR7ppp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR8m : List SideFactor := [
  .side .left_hmax 0,
  .side .left_f 0,
  .side .left_cmin 0,
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .side .left_fmin 0,
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .side .left_xmax 0,
  .base (.common (.triangle (0,3,4) true [5,9])),
  .base (.common (.triangle (0,4,9) false [5])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,3,4,1) true [5,6,9])),
  .base (.common (.quad (1,6,2,3) true [5])),
  .base (.common (.quad (1,3,4,8) true [9])),
  .base (.common (.affine 11)),
  .base (.common (.affine 34)),
  .base (.common (.affine 29)),
  .base (.common (.affine 25)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.affine 12)),
  .base (.common (.affine 23)),
  .base (.common (.affine 20)),
  .base (.common (.affine 24)),
  .base (.common (.affine 37)),
  .base (.common (.affine 31)),
  .base (.common (.affine 30)),
  .base (.common (.affine 27)),
  .base (.common (.affine 3)),
  .base (.common (.affine 6)),
  .base (.common (.affine 26)),
  .base (.common (.affine 35)),
  .base (.common (.affine 36)),
  .base (.common (.global .M1)),
  .base (.common (.global .M3)),
  .base (.common (.affine 15)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.affine 10)),
  .base (.common (.affine 21)),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (0,3,9) true [])),
  .base (.common (.triangle (0,3,5) true [])),
  .base (.common (.triangle (0,5,6) true []))]

private def termsLUR8m : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R8m.txt"

theorem rowLUR8m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR8m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR8m.map SideFactor.expr) termsLUR8m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR8pm : List SideFactor := [
  .side .left_xmax 0,
  .side .left_y 0,
  .side .left_hmax 0,
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,2,6) true [7])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (3,4,8) true [9])),
  .base (.common (.affine 34)),
  .base (.common (.affine 36)),
  .base (.common (.global .ED)),
  .base (.common (.affine 3)),
  .base (.common (.affine 0)),
  .base (.common (.affine 12)),
  .base (.common (.affine 37)),
  .base (.common (.affine 14)),
  .base (.common (.affine 29)),
  .base (.common (.affine 31)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.affine 22)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 13)),
  .base (.common (.triangle (1,3,6) false [])),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (0,6,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (1,4,8) true []))]

private def termsLUR8pm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R8pm.txt"

theorem rowLUR8pm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR8pm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR8pm.map SideFactor.expr) termsLUR8pm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR8ppmm : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .side .left_fmin 0,
  .base (.common (.ear .HDF1_dmax)),
  .side .left_cmin 0,
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,3,4) true [9])),
  .base (.common (.triangle (2,3,4) true [9])),
  .side .left_x 0,
  .base (.common (.triangle (3,4,8) true [9])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (1,3,4,8) true [9])),
  .base (.common (.quad (2,3,4,8) true [9])),
  .side .left_support 0,
  .base (.common (.affine 24)),
  .base (.common (.affine 31)),
  .base (.common (.affine 37)),
  .base (.common (.affine 21)),
  .base (.common (.affine 20)),
  .base (.common (.affine 22)),
  .base (.common (.affine 26)),
  .base (.common (.affine 29)),
  .base (.common (.affine 23)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.affine 7)),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.affine 25))]

private def termsLUR8ppmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R8ppmm.txt"

theorem rowLUR8ppmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR8ppmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR8ppmm.map SideFactor.expr) termsLUR8ppmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR8ppmp : List SideFactor := [
  .side .left_fmin 0,
  .side .left_hmax 0,
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .side .left_cmin 0,
  .base (.common (.drop 12 (0,1,9) [6])),
  .side .left_xmax 0,
  .base (.common (.triangle (0,1,3) false [6])),
  .side .left_y 0,
  .base (.common (.triangle (0,1,4) false [6,9])),
  .base (.common (.triangle (0,1,9) false [6])),
  .base (.common (.triangle (0,4,8) true [6,9])),
  .base (.common (.triangle (3,4,8) true [9])),
  .base (.common (.affine 23)),
  .base (.common (.affine 0)),
  .base (.common (.affine 14)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 12)),
  .base (.common (.affine 20)),
  .base (.common (.affine 7)),
  .base (.common (.affine 27)),
  .base (.common (.affine 13)),
  .base (.common (.affine 21)),
  .base (.common (.affine 37)),
  .base (.common (.affine 25)),
  .base (.common (.affine 24)),
  .base (.common (.affine 31)),
  .base (.common (.affine 5)),
  .base (.common (.affine 29)),
  .base (.common (.affine 6)),
  .base (.common (.global .M1)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.affine 30)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 15)),
  .base (.common (.triangle (0,6,9) false [])),
  .base (.common (.affine 1)),
  .base (.common (.affine 22)),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.affine 26)),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,6,8) true [])),
  .base (.common (.triangle (1,6,9) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.affine 2)),
  .base (.common (.triangle (0,4,6) true [])),
  .base (.common (.triangle (0,6,8) true []))]

private def termsLUR8ppmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R8ppmp.txt"

theorem rowLUR8ppmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR8ppmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR8ppmp.map SideFactor.expr) termsLUR8ppmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsLUR8ppp : List SideFactor := [
  .side .left_hmax 0,
  .base (.common (.drop 13 (0,2,9) [5,6,7])),
  .side .left_fmin 0,
  .side .left_y 0,
  .base (.common (.triangle (1,3,4) true [9])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,9) true [5,6,7])),
  .base (.common (.quad (0,5,9,8) true [6])),
  .base (.common (.mesh (0,2,9,5,7,6) false 2)),
  .base (.common (.affine 20)),
  .base (.common (.affine 0)),
  .base (.common (.affine 37)),
  .base (.common (.affine 6)),
  .base (.common (.global .EF)),
  .base (.common (.affine 13)),
  .base (.common (.affine 22)),
  .base (.common (.affine 25)),
  .base (.common (.affine 3)),
  .base (.common (.affine 36)),
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.affine 26)),
  .base (.common (.affine 9)),
  .base (.common (.global .M1)),
  .base (.common (.global .M3)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 4)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.affine 8)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 30)),
  .base (.common (.triangle (0,1,4) false [])),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.affine 27)),
  .base (.common (.affine 29)),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.affine 10)),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,4,8) true [])),
  .base (.common (.triangle (0,6,9) true []))]

private def termsLUR8ppp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/LU.R8ppp.txt"

theorem rowLUR8ppp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsLUR8ppp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsLUR8ppp.map SideFactor.expr) termsLUR8ppp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsULR0 : List SideFactor := [
  .base (.common (.triangle (3,8,9) false [1])),
  .base (.common (.triangle (1,3,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.affine 20))]

private def termsULR0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UL.R0.txt"

theorem rowULR0_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsULR0, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsULR0.map SideFactor.expr) termsULR0 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsULR1 : List SideFactor := [
  .side .left_y 1,
  .side .left_fmin 1,
  .base (.common (.triangle (4,8,9) false [1])),
  .base (.common (.affine 37)),
  .base (.common (.affine 20)),
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 6)),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (1,4,9) true [])),
  .base (.common (.triangle (0,8,9) true [])),
  .base (.common (.affine 7))]

private def termsULR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UL.R1.txt"

theorem rowULR1_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsULR1, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsULR1.map SideFactor.expr) termsULR1 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsULR2 : List SideFactor := [
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,4,9) true []))]

private def termsULR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UL.R2.txt"

theorem rowULR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsULR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsULR2.map SideFactor.expr) termsULR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsULR6 : List SideFactor := [
  .side .left_y 1,
  .side .left_fmin 1,
  .side .left_xmax 1,
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .side .left_x 1,
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (4,8,9) false [1])),
  .base (.common (.quad (0,2,3,8) true [5,7,9])),
  .base (.common (.affine 21)),
  .base (.common (.affine 26)),
  .base (.common (.affine 37)),
  .base (.common (.affine 4)),
  .base (.common (.affine 20)),
  .base (.common (.affine 23)),
  .base (.common (.affine 24)),
  .base (.common (.affine 31)),
  .base (.common (.affine 27)),
  .base (.common (.affine 6)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsULR6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UL.R6.txt"

theorem rowULR6_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsULR6, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsULR6.map SideFactor.expr) termsULR6 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsULR7 : List SideFactor := [
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,4,9) true []))]

private def termsULR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UL.R7.txt"

theorem rowULR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsULR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsULR7.map SideFactor.expr) termsULR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsULR8 : List SideFactor := [
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (1,4,9) true []))]

private def termsULR8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerSideCentral/UL.R8.txt"

theorem rowULR8_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsULR8, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsULR8.map SideFactor.expr) termsULR8 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.ThreeLowerSideCentral
