module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for C1_THREE_LOWER_ONE_TOP.md. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerOneTop

open Pentagon ThreeLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsTUR0 : List SideFactor := [
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.triangle (1,3,8) true [])),
  .base (.common (.affine 25))]

private def termsTUR0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R0.txt"

theorem rowTUR0_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR0, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR0.map SideFactor.expr) termsTUR0 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1mppm : List SideFactor := [
  .base (.common (.drop 10 (0,1,8) [5,6,9])),
  .base (.top true false 8 []),
  .base (.common (.drop 11 (0,2,8) [7])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.top false false 8 []),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.triangle (0,2,4) true [5,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,3,5) false [9])),
  .base (.common (.triangle (1,5,8) true [9])),
  .base (.common (.triangle (1,7,8) true [5,9])),
  .base (.common (.spread (0,2,8,1) true 7 9 0 8 true (1457/250))),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,8,4,1) true [5,6,9])),
  .base (.common (.quad (0,7,8,1) true [5,6,9])),
  .base (.common (.quad (0,3,8,9) true [5])),
  .base (.common (.quad (1,5,2,3) true [9])),
  .base (.common (.mesh (0,1,8,9,6,5) true 1)),
  .base (.common (.mesh (0,1,8,9,6,5) true 2)),
  .base (.common (.affine 4)),
  .base (.common (.affine 34)),
  .base (.common (.affine 35)),
  .base (.common (.affine 5)),
  .base (.common (.affine 23)),
  .base (.common (.affine 1)),
  .base (.common (.affine 11)),
  .base (.common (.affine 3)),
  .base (.common (.affine 20)),
  .base (.common (.affine 22)),
  .base (.common (.affine 6)),
  .base (.common (.affine 9)),
  .base (.common (.affine 0)),
  .base (.common (.affine 24)),
  .base (.common (.affine 25)),
  .base (.common (.affine 17)),
  .base (.common (.affine 37)),
  .base (.common (.affine 2)),
  .base (.common (.affine 27)),
  .base (.common (.affine 30)),
  .base (.common (.affine 21)),
  .base (.common (.affine 26)),
  .base (.common (.affine 36)),
  .base (.common (.affine 16)),
  .base (.common (.affine 29)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (0,1,9) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.affine 31)),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (5,8,9) true []))]

private def termsTUR1mppm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1mppm.txt"

theorem rowTUR1mppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1mppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1mppm.map SideFactor.expr) termsTUR1mppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1mpppm : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.ear .CDF1_fmax)),
  .base (.top false false 8 []),
  .base (.common (.drop 10 (0,1,8) [5,6,9])),
  .base (.common (.drop 11 (0,2,8) [7])),
  .base (.top true false 8 []),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,1,8) false [5,6,9])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (0,4,8) false [5,9])),
  .base (.common (.triangle (1,3,4) true [9])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.triangle (1,3,8) true [9])),
  .base (.common (.triangle (2,3,4) true [9])),
  .base (.common (.spread (0,2,8,1) true 7 9 2 1 false (1457/250))),
  .base (.common (.spread (0,2,8,1) true 7 9 2 1 true (1457/250))),
  .base (.common (.quad (0,8,4,1) true [5,6,9])),
  .base (.common (.quad (0,3,8,4) true [5,9])),
  .base (.common (.affine 4)),
  .base (.common (.affine 2)),
  .base (.common (.affine 0)),
  .base (.common (.affine 34)),
  .base (.common (.affine 29)),
  .base (.common (.affine 21)),
  .base (.common (.affine 27)),
  .base (.common (.affine 22)),
  .base (.common (.affine 36)),
  .base (.common (.affine 6)),
  .base (.common (.affine 1)),
  .base (.common (.affine 25)),
  .base (.common (.affine 11)),
  .base (.common (.affine 23)),
  .base (.common (.affine 31)),
  .base (.common (.affine 30)),
  .base (.common (.affine 20)),
  .base (.common (.affine 37)),
  .base (.common (.affine 35)),
  .base (.common (.affine 3)),
  .base (.common (.affine 7)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (1,3,9) true []))]

private def termsTUR1mpppm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1mpppm.txt"

theorem rowTUR1mpppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1mpppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1mpppm.map SideFactor.expr) termsTUR1mpppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1mppppm : List SideFactor := [
  .base (.top true false 8 []),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.triangle (0,2,4) true [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.drop 10 (0,1,8) [5,6,9])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.top false false 8 []),
  .base (.common (.drop 11 (0,2,8) [7])),
  .base (.common (.triangle (0,1,4) false [6,9])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (0,6,8) false [5])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (1,3,8) true [9])),
  .base (.common (.triangle (1,7,8) true [5,9])),
  .base (.common (.spread (0,2,4,1) true 5 9 2 1 true (1457/250))),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,7,8,1) true [5,6,9])),
  .base (.common (.quad (0,2,8,5) true [7])),
  .base (.common (.spread (0,2,8,6) true 5 7 2 6 true (1457/250))),
  .base (.common (.quad (0,8,9,6) true [5])),
  .base (.common (.quad (1,6,7,2) true [5])),
  .base (.common (.spread (1,6,2,8) true 5 9 1 2 true (1457/250))),
  .base (.common (.spread (1,6,2,8) true 5 9 6 8 true (1457/250))),
  .base (.common (.quad (1,7,2,9) true [5])),
  .base (.common (.quad (1,3,8,4) true [9])),
  .base (.common (.mesh (0,1,8,9,6,5) true 3)),
  .base (.common (.affine 16)),
  .base (.common (.affine 12)),
  .base (.common (.affine 21)),
  .base (.common (.affine 1)),
  .base (.common (.affine 15)),
  .base (.common (.affine 33)),
  .base (.common (.affine 4)),
  .base (.common (.affine 34)),
  .base (.common (.affine 18)),
  .base (.common (.global .EF)),
  .base (.common (.affine 0)),
  .base (.common (.affine 35)),
  .base (.common (.affine 10)),
  .base (.common (.affine 25)),
  .base (.common (.affine 11)),
  .base (.common (.affine 24)),
  .base (.common (.affine 2)),
  .base (.common (.affine 26)),
  .base (.common (.affine 20)),
  .base (.common (.affine 28)),
  .base (.common (.affine 37)),
  .base (.common (.affine 3)),
  .base (.common (.affine 30)),
  .base (.common (.affine 31)),
  .base (.common (.affine 9)),
  .base (.common (.affine 17)),
  .base (.common (.affine 22)),
  .base (.common (.affine 19)),
  .base (.common (.affine 27)),
  .base (.common (.affine 23)),
  .base (.common (.affine 36)),
  .base (.common (.affine 29)),
  .base (.common (.affine 14)),
  .base (.common (.global .M4)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 32)),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,9) false [])),
  .base (.common (.triangle (5,7,9) false [])),
  .base (.common (.triangle (5,6,8) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,3,7) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (1,6,7) true [])),
  .base (.common (.triangle (0,2,9) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,3,5) true [])),
  .base (.common (.triangle (0,7,8) true []))]

private def termsTUR1mppppm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1mppppm.txt"

theorem rowTUR1mppppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1mppppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1mppppm.map SideFactor.expr) termsTUR1mppppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1mppppp : List SideFactor := [
  .base (.common (.drop 11 (0,2,8) [7])),
  .base (.common (.drop 10 (0,1,8) [5,6,9])),
  .base (.top false false 8 []),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,1,5) false [6])),
  .base (.common (.triangle (0,1,9) false [6])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (0,4,8) false [5])),
  .base (.common (.triangle (0,8,9) true [5])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (1,4,7) false [5,9])),
  .base (.common (.triangle (1,5,8) true [9])),
  .base (.common (.triangle (1,7,9) true [5])),
  .base (.common (.spread (0,2,4,1) true 7 9 2 1 false (1457/250))),
  .base (.common (.spread (0,2,4,1) true 7 9 2 1 true (1457/250))),
  .base (.common (.quad (0,7,4,9) true [5])),
  .base (.common (.quad (0,8,4,9) true [5])),
  .base (.common (.quad (1,7,2,9) true [5])),
  .base (.common (.affine 4)),
  .base (.common (.affine 2)),
  .base (.common (.affine 27)),
  .base (.common (.affine 18)),
  .base (.common (.affine 11)),
  .base (.common (.affine 34)),
  .base (.common (.affine 21)),
  .base (.common (.affine 1)),
  .base (.common (.affine 29)),
  .base (.common (.affine 3)),
  .base (.common (.affine 9)),
  .base (.common (.affine 17)),
  .base (.common (.global .CAPHFY)),
  .base (.common (.global .EF)),
  .base (.common (.affine 0)),
  .base (.common (.affine 16)),
  .base (.common (.affine 24)),
  .base (.common (.affine 35)),
  .base (.common (.affine 37)),
  .base (.common (.affine 30)),
  .base (.common (.affine 20)),
  .base (.common (.affine 28)),
  .base (.common (.affine 31)),
  .base (.common (.affine 5)),
  .base (.common (.affine 23)),
  .base (.common (.affine 26)),
  .base (.common (.affine 19)),
  .base (.common (.affine 36)),
  .base (.common (.affine 22)),
  .base (.common (.affine 6)),
  .base (.common (.affine 33)),
  .base (.common (.affine 7)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (4,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,3,7) true [])),
  .base (.common (.triangle (2,3,5) true [])),
  .base (.common (.triangle (2,5,7) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (3,5,7) true [])),
  .base (.common (.triangle (4,7,8) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.triangle (0,7,8) true [])),
  .base (.common (.triangle (0,5,9) true [])),
  .base (.common (.triangle (5,7,9) true []))]

private def termsTUR1mppppp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1mppppp.txt"

theorem rowTUR1mppppp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1mppppp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1mppppp.map SideFactor.expr) termsTUR1mppppp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmmmm : List SideFactor := [
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (0,1,3) false [6,9])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.top false false 8 []),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (0,1,8) false [6,9])),
  .base (.common (.triangle (0,2,5) true [7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (2,7,8) false [5])),
  .base (.common (.quad (0,8,4,1) true [6,9])),
  .base (.common (.quad (1,7,2,4) true [5])),
  .base (.common (.quad (1,2,8,4) true [9])),
  .base (.common (.spread (2,8,4,7) true 5 9 2 4 false (1457/250))),
  .base (.common (.spread (2,8,4,7) true 5 9 8 7 false (1457/250))),
  .base (.common (.quad (2,9,4,7) true [5])),
  .base (.common (.quad (2,8,9,7) true [5])),
  .base (.common (.quad (4,7,5,8) true [9])),
  .base (.common (.affine 1)),
  .base (.common (.affine 18)),
  .base (.common (.affine 10)),
  .base (.common (.affine 33)),
  .base (.common (.affine 23)),
  .base (.common (.affine 3)),
  .base (.common (.affine 34)),
  .base (.common (.affine 0)),
  .base (.common (.affine 17)),
  .base (.common (.affine 22)),
  .base (.common (.affine 28)),
  .base (.common (.affine 6)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.affine 11)),
  .base (.common (.affine 16)),
  .base (.common (.affine 35)),
  .base (.common (.affine 31)),
  .base (.common (.affine 30)),
  .base (.common (.affine 36)),
  .base (.common (.affine 26)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.affine 8)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (4,5,7) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 25)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,1,4) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (5,7,8) false [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (0,8,9) true [])),
  .base (.common (.triangle (0,5,8) true []))]

private def termsTUR1pmmmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmmmm.txt"

theorem rowTUR1pmmmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmmmm.map SideFactor.expr) termsTUR1pmmmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmmmpm : List SideFactor := [
  .base (.top true false 8 []),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.top false false 8 []),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.triangle (0,1,7) false [6])),
  .base (.common (.triangle (0,2,5) true [7])),
  .base (.common (.triangle (0,7,8) true [5])),
  .base (.common (.triangle (1,3,7) false [5,9])),
  .base (.common (.triangle (2,4,7) true [5])),
  .base (.common (.triangle (4,7,8) true [5,9])),
  .base (.common (.triangle (7,8,9) true [5])),
  .base (.common (.quad (0,7,4,1) true [6])),
  .base (.common (.quad (0,9,4,1) true [6])),
  .base (.common (.spread (0,2,8,4) true 5 9 2 4 false (1457/250))),
  .base (.common (.quad (0,5,8,4) true [9])),
  .base (.common (.quad (2,9,4,7) true [5])),
  .base (.common (.affine 0)),
  .base (.common (.affine 27)),
  .base (.common (.affine 4)),
  .base (.common (.affine 11)),
  .base (.common (.affine 19)),
  .base (.common (.affine 33)),
  .base (.common (.affine 18)),
  .base (.common (.affine 10)),
  .base (.common (.affine 23)),
  .base (.common (.affine 34)),
  .base (.common (.affine 30)),
  .base (.common (.affine 1)),
  .base (.common (.affine 25)),
  .base (.common (.affine 31)),
  .base (.common (.affine 2)),
  .base (.common (.affine 21)),
  .base (.common (.affine 28)),
  .base (.common (.affine 3)),
  .base (.common (.affine 16)),
  .base (.common (.affine 36)),
  .base (.common (.affine 6)),
  .base (.common (.affine 5)),
  .base (.common (.affine 35)),
  .base (.common (.affine 8)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (4,5,7) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.affine 17)),
  .base (.common (.affine 29)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (5,7,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (4,5,9) true [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (1,3,8) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,8,9) true [])),
  .base (.common (.triangle (0,5,8) true [])),
  .base (.common (.triangle (5,8,9) true [])),
  .base (.common (.triangle (5,7,8) true [])),
  .base (.common (.affine 26))]

private def termsTUR1pmmmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmmmpm.txt"

theorem rowTUR1pmmmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmmmpm.map SideFactor.expr) termsTUR1pmmmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmmmpp : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.ear .CDF1_fmax)),
  .base (.top true false 8 []),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.top false false 8 []),
  .base (.common (.triangle (0,1,8) false [6,9])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (1,3,5) false [9])),
  .base (.common (.triangle (1,3,7) false [5,9])),
  .base (.common (.triangle (4,5,8) true [9])),
  .base (.common (.spread (0,7,9,1) true 5 6 0 9 true (1457/250))),
  .base (.common (.quad (0,7,8,9) true [5])),
  .base (.common (.quad (1,7,9,4) true [5])),
  .base (.common (.quad (2,3,8,4) true [9])),
  .base (.common (.affine 3)),
  .base (.common (.affine 23)),
  .base (.common (.affine 11)),
  .base (.common (.affine 1)),
  .base (.common (.affine 18)),
  .base (.common (.affine 0)),
  .base (.common (.affine 17)),
  .base (.common (.affine 6)),
  .base (.common (.affine 16)),
  .base (.common (.affine 22)),
  .base (.common (.affine 24)),
  .base (.common (.affine 37)),
  .base (.common (.affine 21)),
  .base (.common (.affine 30)),
  .base (.common (.affine 34)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 5)),
  .base (.common (.affine 26)),
  .base (.common (.affine 9)),
  .base (.common (.affine 10)),
  .base (.common (.affine 20)),
  .base (.common (.affine 29)),
  .base (.common (.affine 19)),
  .base (.common (.affine 2)),
  .base (.common (.affine 25)),
  .base (.common (.affine 31)),
  .base (.common (.affine 28)),
  .base (.common (.affine 36)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.affine 8)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (3,7,8) false [])),
  .base (.common (.triangle (3,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.affine 33)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (0,6,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (4,5,9) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (0,3,9) true [])),
  .base (.common (.triangle (0,8,9) true [])),
  .base (.common (.triangle (0,5,8) true [])),
  .base (.common (.triangle (0,5,9) true [])),
  .base (.common (.triangle (5,8,9) true [])),
  .base (.common (.triangle (5,7,9) true []))]

private def termsTUR1pmmmmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmmmpp.txt"

theorem rowTUR1pmmmmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmmmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmmmpp.map SideFactor.expr) termsTUR1pmmmmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmmp : List SideFactor := [
  .base (.top true false 8 []),
  .base (.top false false 8 []),
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (0,1,3) false [6,9])),
  .base (.common (.triangle (0,1,4) false [6,9])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,9) true [5,7])),
  .base (.common (.affine 1)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 29)),
  .base (.common (.affine 5)),
  .base (.common (.affine 20)),
  .base (.common (.affine 6)),
  .base (.common (.affine 21)),
  .base (.common (.affine 25)),
  .base (.common (.affine 31)),
  .base (.common (.affine 7)),
  .base (.common (.affine 2)),
  .base (.common (.affine 23)),
  .base (.common (.affine 30)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.affine 26)),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.affine 36)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 22)),
  .base (.common (.affine 27)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,3,8) true []))]

private def termsTUR1pmmmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmmp.txt"

theorem rowTUR1pmmmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmmp.map SideFactor.expr) termsTUR1pmmmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmpm : List SideFactor := [
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,3,4) true [9])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.common (.triangle (2,3,4) true [9])),
  .base (.common (.quad (0,2,3,9) true [5,7])),
  .base (.common (.affine 25)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.affine 6)),
  .base (.common (.affine 31)),
  .base (.common (.affine 4)),
  .base (.common (.affine 0)),
  .base (.common (.affine 3)),
  .base (.common (.affine 36)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.affine 30)),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (1,3,9) true []))]

private def termsTUR1pmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmpm.txt"

theorem rowTUR1pmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmpm.map SideFactor.expr) termsTUR1pmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmppm : List SideFactor := [
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.top false false 8 []),
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,1,4) false [6,9])),
  .base (.common (.triangle (0,2,5) true [7])),
  .base (.common (.triangle (0,2,8) true [5,7])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.spread (0,2,4,1) true 5 9 0 4 true (1457/250))),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,8,4,1) true [6,9])),
  .base (.common (.quad (0,2,3,8) true [5,7])),
  .base (.common (.quad (2,3,8,7) true [5])),
  .base (.common (.quad (2,8,4,7) true [5])),
  .base (.common (.affine 33)),
  .base (.common (.affine 1)),
  .base (.common (.affine 10)),
  .base (.common (.affine 22)),
  .base (.common (.affine 4)),
  .base (.common (.affine 17)),
  .base (.common (.global .ED)),
  .base (.common (.affine 3)),
  .base (.common (.affine 0)),
  .base (.common (.affine 21)),
  .base (.common (.affine 36)),
  .base (.common (.affine 6)),
  .base (.common (.affine 9)),
  .base (.common (.affine 11)),
  .base (.common (.affine 16)),
  .base (.common (.affine 28)),
  .base (.common (.affine 18)),
  .base (.common (.affine 5)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 25)),
  .base (.common (.affine 29)),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (4,5,7) false [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 19)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.affine 20)),
  .base (.common (.triangle (5,7,8) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.affine 30)),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.triangle (0,5,8) true []))]

private def termsTUR1pmmppm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmppm.txt"

theorem rowTUR1pmmppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmppm.map SideFactor.expr) termsTUR1pmmppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmpppm : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.top true false 8 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.triangle (0,2,4) true [5,7])),
  .base (.common (.triangle (0,1,4) false [6,9])),
  .base (.common (.triangle (0,2,5) true [7])),
  .base (.common (.triangle (0,2,8) true [5,7])),
  .base (.common (.triangle (0,7,8) true [5])),
  .base (.common (.quad (1,3,8,4) true [9])),
  .base (.common (.quad (1,5,8,4) true [9])),
  .base (.common (.affine 1)),
  .base (.common (.affine 11)),
  .base (.common (.affine 21)),
  .base (.common (.affine 18)),
  .base (.common (.affine 4)),
  .base (.common (.affine 0)),
  .base (.common (.affine 33)),
  .base (.common (.affine 34)),
  .base (.common (.affine 20)),
  .base (.common (.affine 6)),
  .base (.common (.affine 10)),
  .base (.common (.affine 25)),
  .base (.common (.affine 16)),
  .base (.common (.affine 17)),
  .base (.common (.affine 2)),
  .base (.common (.affine 3)),
  .base (.common (.affine 35)),
  .base (.common (.affine 29)),
  .base (.common (.affine 31)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.affine 24)),
  .base (.common (.affine 14)),
  .base (.common (.affine 15)),
  .base (.common (.affine 22)),
  .base (.common (.affine 23)),
  .base (.common (.affine 27)),
  .base (.common (.affine 26)),
  .base (.common (.affine 30)),
  .base (.common (.affine 8)),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.affine 12)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 28)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,9) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (5,7,9) false [])),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,3,5) true [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.affine 36)),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.triangle (0,8,9) true [])),
  .base (.common (.triangle (0,5,8) true [])),
  .base (.common (.triangle (5,7,8) true []))]

private def termsTUR1pmmpppm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmpppm.txt"

theorem rowTUR1pmmpppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmpppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmpppm.map SideFactor.expr) termsTUR1pmmpppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmmpppp : List SideFactor := [
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.common (.drop 12 (0,1,9) [6])),
  .base (.top true false 8 []),
  .base (.top false false 8 []),
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.triangle (0,2,8) true [5,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,2,7) false [5])),
  .base (.common (.triangle (1,7,9) true [5])),
  .base (.common (.spread (0,2,8,1) true 7 9 0 8 true (1457/250))),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,7,4,9) true [5])),
  .base (.common (.quad (1,5,2,8) true [9])),
  .base (.common (.affine 11)),
  .base (.common (.affine 1)),
  .base (.common (.affine 10)),
  .base (.common (.affine 18)),
  .base (.common (.affine 17)),
  .base (.common (.affine 25)),
  .base (.common (.affine 0)),
  .base (.common (.affine 3)),
  .base (.common (.affine 7)),
  .base (.common (.affine 26)),
  .base (.common (.affine 22)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 9)),
  .base (.common (.affine 21)),
  .base (.common (.affine 30)),
  .base (.common (.affine 37)),
  .base (.common (.affine 36)),
  .base (.common (.affine 23)),
  .base (.common (.affine 31)),
  .base (.common (.affine 34)),
  .base (.common (.affine 29)),
  .base (.common (.affine 33)),
  .base (.common (.affine 4)),
  .base (.common (.affine 20)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (2,7,9) false [])),
  .base (.common (.triangle (3,5,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (4,7,9) false [])),
  .base (.common (.triangle (4,5,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 16)),
  .base (.common (.affine 2)),
  .base (.common (.affine 28)),
  .base (.common (.affine 6)),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (4,5,7) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.triangle (0,5,8) true [])),
  .base (.common (.triangle (5,7,9) true []))]

private def termsTUR1pmmpppp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmmpppp.txt"

theorem rowTUR1pmmpppp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmmpppp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmmpppp.map SideFactor.expr) termsTUR1pmmpppp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmpm : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [5,6,7])),
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.top true false 8 []),
  .base (.top false false 8 []),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,9) true [5,6,7])),
  .base (.common (.quad (1,5,2,3) true [9])),
  .base (.common (.mesh (0,2,9,5,7,6) false 2)),
  .base (.common (.affine 5)),
  .base (.common (.affine 1)),
  .base (.common (.affine 22)),
  .base (.common (.affine 36)),
  .base (.common (.affine 4)),
  .base (.common (.affine 0)),
  .base (.common (.affine 24)),
  .base (.common (.affine 21)),
  .base (.common (.affine 25)),
  .base (.common (.affine 3)),
  .base (.common (.affine 23)),
  .base (.common (.affine 31)),
  .base (.common (.affine 6)),
  .base (.common (.affine 27)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.affine 2)),
  .base (.common (.affine 30)),
  .base (.common (.affine 10)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (0,1,4) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.affine 37))]

private def termsTUR1pmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmpm.txt"

theorem rowTUR1pmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmpm.map SideFactor.expr) termsTUR1pmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pmpp : List SideFactor := [
  .base (.common (.drop 13 (0,2,9) [5,6,7])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.top false false 8 []),
  .base (.top true false 8 []),
  .base (.common (.drop 10 (0,1,8) [6,9])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.triangle (0,1,8) false [6,9])),
  .base (.common (.triangle (0,8,9) true [6])),
  .base (.common (.quad (0,2,3,9) true [5,6,7])),
  .base (.common (.quad (0,2,5,6) true [7])),
  .base (.common (.quad (1,3,8,4) true [9])),
  .base (.common (.mesh (0,2,9,5,7,6) false 2)),
  .base (.common (.affine 21)),
  .base (.common (.affine 9)),
  .base (.common (.affine 1)),
  .base (.common (.affine 22)),
  .base (.common (.affine 13)),
  .base (.common (.affine 0)),
  .base (.common (.affine 23)),
  .base (.common (.affine 31)),
  .base (.common (.affine 24)),
  .base (.common (.affine 3)),
  .base (.common (.affine 6)),
  .base (.common (.affine 4)),
  .base (.common (.affine 20)),
  .base (.common (.affine 7)),
  .base (.common (.affine 26)),
  .base (.common (.affine 10)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 36)),
  .base (.common (.affine 11)),
  .base (.common (.affine 30)),
  .base (.common (.affine 5)),
  .base (.common (.affine 29)),
  .base (.common (.global .M1)),
  .base (.common (.affine 34)),
  .base (.common (.triangle (3,5,8) false [])),
  .base (.common (.triangle (3,5,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 14)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (1,5,6) false [])),
  .base (.common (.triangle (0,6,8) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (2,3,4) true [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (1,6,9) true [])),
  .base (.common (.triangle (0,6,9) true []))]

private def termsTUR1pmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pmpp.txt"

theorem rowTUR1pmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pmpp.map SideFactor.expr) termsTUR1pmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR1pp : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.drop 11 (0,2,8) [5,6,7])),
  .base (.common (.triangle (0,5,8) true [6])),
  .base (.common (.triangle (1,5,8) true [9])),
  .base (.common (.quad (0,2,5,6) true [7])),
  .base (.common (.quad (0,5,8,4) true [6])),
  .base (.common (.quad (1,6,2,4) true [5])),
  .base (.common (.quad (1,2,8,4) true [9])),
  .base (.common (.quad (1,5,8,4) true [9])),
  .base (.common (.quad (1,6,8,4) true [9])),
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.mesh (0,2,8,5,7,6) false 1)),
  .base (.common (.mesh (0,2,8,5,7,6) false 2)),
  .base (.common (.affine 9)),
  .base (.common (.affine 15)),
  .base (.common (.affine 37)),
  .base (.common (.affine 13)),
  .base (.common (.affine 14)),
  .base (.common (.affine 20)),
  .base (.common (.affine 36)),
  .base (.common (.affine 23)),
  .base (.common (.affine 1)),
  .base (.common (.affine 0)),
  .base (.common (.affine 35)),
  .base (.common (.global .EF)),
  .base (.common (.affine 31)),
  .base (.common (.affine 6)),
  .base (.common (.affine 10)),
  .base (.common (.affine 12)),
  .base (.common (.affine 21)),
  .base (.common (.affine 3)),
  .base (.common (.affine 22)),
  .base (.common (.affine 7)),
  .base (.common (.affine 29)),
  .base (.common (.global .M1)),
  .base (.common (.affine 34)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,6) false [])),
  .base (.common (.triangle (0,4,6) false [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (0,6,8) true []))]

private def termsTUR1pp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R1pp.txt"

theorem rowTUR1pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR1pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR1pp.map SideFactor.expr) termsTUR1pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR2 : List SideFactor := [
  .base (.common (.triangle (0,4,8) false [])),
  .base (.common (.affine 27)),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (0,4,9) true [])),
  .base (.common (.affine 23))]

private def termsTUR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R2.txt"

theorem rowTUR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR2.map SideFactor.expr) termsTUR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR3 : List SideFactor := [
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,3,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.triangle (1,3,8) true [])),
  .base (.common (.affine 25))]

private def termsTUR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R3.txt"

theorem rowTUR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR3.map SideFactor.expr) termsTUR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR4mm : List SideFactor := [
  .base (.common (.triangle (0,5,8) false [7])),
  .base (.common (.spread (0,2,8,5) true 7 9 0 8 false (1457/250))),
  .base (.common (.quad (0,3,8,5) true [7])),
  .base (.common (.quad (0,9,8,5) true [7])),
  .base (.common (.quad (2,3,8,5) true [9])),
  .base (.common (.mesh (0,1,8,5,6,7) true 2)),
  .base (.common (.affine 23)),
  .base (.common (.affine 37)),
  .base (.common (.affine 36)),
  .base (.common (.affine 21)),
  .base (.common (.affine 20)),
  .base (.common (.affine 22)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (0,7,8) false [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.affine 34))]

private def termsTUR4mm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R4mm.txt"

theorem rowTUR4mm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR4mm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR4mm.map SideFactor.expr) termsTUR4mm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR4mp : List SideFactor := [
  .base (.top true false 8 []),
  .base (.common (.triangle (0,2,8) true [7,9])),
  .base (.common (.drop 10 (0,1,8) [5,6])),
  .base (.common (.spread (0,2,8,1) true 6 9 0 8 false (1457/250))),
  .base (.common (.spread (0,2,8,1) true 6 9 0 8 true (1457/250))),
  .base (.common (.affine 20)),
  .base (.common (.affine 29)),
  .base (.common (.affine 35)),
  .base (.common (.affine 37)),
  .base (.common (.affine 34)),
  .base (.common (.affine 1)),
  .base (.common (.affine 11)),
  .base (.common (.affine 2)),
  .base (.common (.affine 21)),
  .base (.common (.affine 30)),
  .base (.common (.affine 22)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 5)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.affine 36)),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (0,2,3) true []))]

private def termsTUR4mp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R4mp.txt"

theorem rowTUR4mp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR4mp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR4mp.map SideFactor.expr) termsTUR4mp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR4pmmmmm : List SideFactor := [
  .base (.common (.ear .CDF1_fmax)),
  .base (.top false false 8 []),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.drop 11 (0,2,8) [5,7,9])),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.top true false 8 []),
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,2,3) true [7,9])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (2,3,6) true [5,9])),
  .base (.common (.quad (0,2,5,6) true [7])),
  .base (.common (.spread (0,2,9,6) true 5 7 0 9 false (1457/250))),
  .base (.common (.spread (0,2,9,6) true 5 7 2 6 true (1457/250))),
  .base (.common (.quad (0,9,3,8) true [5])),
  .base (.common (.quad (0,7,9,6) true [5])),
  .base (.common (.quad (2,3,8,4) true [9])),
  .base (.common (.quad (2,8,4,6) true [5,9])),
  .base (.common (.quad (2,9,6,7) true [5])),
  .base (.common (.affine 3)),
  .base (.common (.affine 23)),
  .base (.common (.affine 21)),
  .base (.common (.affine 14)),
  .base (.common (.affine 30)),
  .base (.common (.affine 32)),
  .base (.common (.affine 34)),
  .base (.common (.affine 6)),
  .base (.common (.affine 15)),
  .base (.common (.affine 0)),
  .base (.common (.affine 25)),
  .base (.common (.affine 31)),
  .base (.common (.affine 22)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.affine 35)),
  .base (.common (.affine 5)),
  .base (.common (.affine 8)),
  .base (.common (.affine 9)),
  .base (.common (.affine 1)),
  .base (.common (.affine 11)),
  .base (.common (.affine 12)),
  .base (.common (.affine 29)),
  .base (.common (.affine 10)),
  .base (.common (.affine 26)),
  .base (.common (.affine 2)),
  .base (.common (.affine 36)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (1,4,5) false [])),
  .base (.common (.triangle (1,4,6) false [])),
  .base (.common (.triangle (0,3,9) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.affine 13)),
  .base (.common (.affine 20)),
  .base (.common (.triangle (5,6,8) false [])),
  .base (.common (.triangle (5,6,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (3,5,9) true [])),
  .base (.common (.triangle (3,6,9) true [])),
  .base (.common (.triangle (4,5,8) true [])),
  .base (.common (.triangle (1,5,8) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (1,6,9) true [])),
  .base (.common (.triangle (0,5,8) true []))]

private def termsTUR4pmmmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R4pmmmmm.txt"

theorem rowTUR4pmmmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR4pmmmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR4pmmmmm.map SideFactor.expr) termsTUR4pmmmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR4pmmmmp : List SideFactor := [
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.drop 11 (0,2,8) [5,7,9])),
  .base (.top true false 8 []),
  .base (.top false false 8 []),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,2,3) true [7,9])),
  .base (.common (.triangle (0,7,8) true [5])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (1,6,9) true [5])),
  .base (.common (.triangle (2,4,8) false [9])),
  .base (.common (.triangle (2,6,8) false [5,9])),
  .base (.common (.quad (0,7,5,1) true [6])),
  .base (.common (.quad (0,2,8,6) true [5,7,9])),
  .base (.common (.quad (0,7,8,6) true [5])),
  .base (.common (.quad (0,7,9,8) true [5])),
  .base (.common (.quad (1,6,7,2) true [5])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.quad (2,3,8,7) true [9])),
  .base (.common (.quad (6,7,9,8) true [5])),
  .base (.common (.mesh (0,2,8,9,7,5) false 3)),
  .base (.common (.affine 34)),
  .base (.common (.affine 23)),
  .base (.common (.affine 6)),
  .base (.common (.affine 12)),
  .base (.common (.affine 11)),
  .base (.common (.affine 3)),
  .base (.common (.affine 14)),
  .base (.common (.affine 0)),
  .base (.common (.affine 21)),
  .base (.common (.affine 22)),
  .base (.common (.affine 25)),
  .base (.common (.affine 24)),
  .base (.common (.affine 35)),
  .base (.common (.affine 1)),
  .base (.common (.affine 16)),
  .base (.common (.affine 17)),
  .base (.common (.affine 32)),
  .base (.common (.affine 26)),
  .base (.common (.affine 37)),
  .base (.common (.affine 20)),
  .base (.common (.affine 13)),
  .base (.common (.affine 18)),
  .base (.common (.affine 36)),
  .base (.common (.affine 15)),
  .base (.common (.affine 31)),
  .base (.common (.affine 2)),
  .base (.common (.affine 30)),
  .base (.common (.affine 27)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.affine 9)),
  .base (.common (.global .M4)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,5,7) false [])),
  .base (.common (.triangle (0,1,9) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (0,6,8) false [])),
  .base (.common (.triangle (5,6,8) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.affine 10)),
  .base (.common (.affine 33)),
  .base (.common (.triangle (2,5,7) true [])),
  .base (.common (.triangle (2,6,7) true [])),
  .base (.common (.triangle (1,5,9) true [])),
  .base (.common (.triangle (1,6,9) true [])),
  .base (.common (.triangle (0,7,9) true [])),
  .base (.common (.triangle (0,5,8) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (5,7,8) true [])),
  .base (.common (.triangle (5,6,9) true [])),
  .base (.common (.affine 28))]

private def termsTUR4pmmmmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R4pmmmmp.txt"

theorem rowTUR4pmmmmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR4pmmmmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR4pmmmmp.map SideFactor.expr) termsTUR4pmmmmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR4pmmmp : List SideFactor := [
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.top false false 8 []),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.drop 11 (0,2,8) [5,7,9])),
  .base (.top true false 8 []),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,2,3) true [7,9])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,8) true [5,7,9])),
  .base (.common (.mesh (0,2,8,9,7,5) false 2)),
  .base (.common (.affine 1)),
  .base (.common (.affine 6)),
  .base (.common (.affine 22)),
  .base (.common (.affine 31)),
  .base (.common (.affine 7)),
  .base (.common (.affine 20)),
  .base (.common (.affine 25)),
  .base (.common (.affine 5)),
  .base (.common (.affine 0)),
  .base (.common (.affine 3)),
  .base (.common (.affine 26)),
  .base (.common (.affine 2)),
  .base (.common (.affine 21)),
  .base (.common (.affine 23)),
  .base (.common (.affine 29)),
  .base (.common (.affine 27)),
  .base (.common (.affine 4)),
  .base (.common (.affine 30)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 36)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (0,4,8) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,4,9) true [])),
  .base (.common (.triangle (1,2,9) true []))]

private def termsTUR4pmmmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R4pmmmp.txt"

theorem rowTUR4pmmmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR4pmmmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR4pmmmp.map SideFactor.expr) termsTUR4pmmmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR4pmmp : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.common (.drop 11 (0,2,8) [5,7,9])),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,3,8) true [5,9])),
  .base (.common (.triangle (0,8,9) false [5])),
  .base (.common (.triangle (1,3,4) true [9])),
  .base (.common (.quad (0,2,3,8) true [5,7,9])),
  .base (.common (.quad (1,2,3,4) true [9])),
  .base (.common (.affine 20)),
  .base (.common (.affine 29)),
  .base (.common (.affine 6)),
  .base (.common (.affine 7)),
  .base (.common (.affine 31)),
  .base (.common (.affine 4)),
  .base (.common (.affine 21)),
  .base (.common (.affine 1)),
  .base (.common (.affine 11)),
  .base (.common (.affine 0)),
  .base (.common (.affine 25)),
  .base (.common (.affine 36)),
  .base (.common (.affine 23)),
  .base (.common (.affine 22)),
  .base (.common (.affine 3)),
  .base (.common (.affine 24)),
  .base (.common (.affine 26)),
  .base (.common (.affine 30)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (0,5,8) true []))]

private def termsTUR4pmmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R4pmmp.txt"

theorem rowTUR4pmmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR4pmmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR4pmmp.map SideFactor.expr) termsTUR4pmmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR5 : List SideFactor := [
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.affine 27)),
  .base (.common (.triangle (2,4,9) true [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (4,8,9) true []))]

private def termsTUR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R5.txt"

theorem rowTUR5_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR5, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR5.map SideFactor.expr) termsTUR5 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR6m : List SideFactor := [
  .base (.top true false 8 []),
  .base (.common (.drop 10 (0,1,8) [5,6])),
  .base (.common (.triangle (0,1,8) false [5,6])),
  .base (.common (.triangle (2,3,8) true [9])),
  .base (.common (.affine 4)),
  .base (.common (.affine 35)),
  .base (.common (.affine 36)),
  .base (.common (.affine 2)),
  .base (.common (.affine 22)),
  .base (.common (.affine 34)),
  .base (.common (.affine 5)),
  .base (.common (.affine 21)),
  .base (.common (.affine 30)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (1,3,5) false [])),
  .base (.common (.triangle (0,1,8) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.triangle (1,2,8) true [])),
  .base (.common (.triangle (1,3,8) true []))]

private def termsTUR6m : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R6m.txt"

theorem rowTUR6m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR6m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR6m.map SideFactor.expr) termsTUR6m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR6pmmm : List SideFactor := [
  .base (.common (.ear .CDF1_fmax)),
  .base (.top true false 8 []),
  .base (.top false false 8 []),
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.common (.drop 12 (0,1,9) [5,6,7])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.triangle (0,1,9) false [5,6,7])),
  .base (.common (.triangle (0,8,9) false [5,7])),
  .base (.common (.triangle (2,3,8) true [9])),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (2,3,8,4) true [9])),
  .base (.common (.mesh (0,1,9,5,6,7) true 2)),
  .base (.common (.affine 23)),
  .base (.common (.affine 22)),
  .base (.common (.affine 26)),
  .base (.common (.affine 31)),
  .base (.common (.affine 36)),
  .base (.common (.affine 7)),
  .base (.common (.affine 11)),
  .base (.common (.affine 21)),
  .base (.common (.affine 27)),
  .base (.common (.affine 3)),
  .base (.common (.affine 6)),
  .base (.common (.affine 9)),
  .base (.common (.affine 0)),
  .base (.common (.affine 1)),
  .base (.common (.affine 25)),
  .base (.common (.affine 2)),
  .base (.common (.affine 30)),
  .base (.common (.affine 5)),
  .base (.common (.affine 35)),
  .base (.common (.affine 24)),
  .base (.common (.affine 34)),
  .base (.common (.affine 20)),
  .base (.common (.affine 4)),
  .base (.common (.affine 29)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (2,5,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,3,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,2,3) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (1,3,8) true [])),
  .base (.common (.triangle (0,5,8) true []))]

private def termsTUR6pmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R6pmmm.txt"

theorem rowTUR6pmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR6pmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR6pmmm.map SideFactor.expr) termsTUR6pmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR6pmmpm : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.top true false 8 []),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.triangle (0,2,3) true [7,9])),
  .base (.common (.triangle (1,2,6) false [5])),
  .base (.common (.triangle (2,3,8) true [9])),
  .base (.common (.affine 0)),
  .base (.common (.affine 3)),
  .base (.common (.affine 6)),
  .base (.common (.affine 34)),
  .base (.common (.affine 21)),
  .base (.common (.affine 23)),
  .base (.common (.affine 27)),
  .base (.common (.affine 29)),
  .base (.common (.affine 30)),
  .base (.common (.affine 35)),
  .base (.common (.affine 5)),
  .base (.common (.affine 1)),
  .base (.common (.affine 12)),
  .base (.common (.affine 11)),
  .base (.common (.affine 15)),
  .base (.common (.affine 25)),
  .base (.common (.affine 14)),
  .base (.common (.affine 4)),
  .base (.common (.affine 8)),
  .base (.common (.affine 13)),
  .base (.common (.affine 2)),
  .base (.common (.affine 31)),
  .base (.common (.affine 22)),
  .base (.common (.affine 37)),
  .base (.common (.affine 9)),
  .base (.common (.affine 7)),
  .base (.common (.global .M1)),
  .base (.common (.global .M3)),
  .base (.common (.affine 10)),
  .base (.common (.global .M4)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.affine 36)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,6) false [])),
  .base (.common (.triangle (0,3,9) false [])),
  .base (.common (.triangle (0,1,6) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (0,6,8) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (3,5,9) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,5,6) true [])),
  .base (.common (.triangle (5,6,7) true []))]

private def termsTUR6pmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R6pmmpm.txt"

theorem rowTUR6pmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR6pmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR6pmmpm.map SideFactor.expr) termsTUR6pmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR6pmmpp : List SideFactor := [
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.top true false 8 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,3,8) true [5,9])),
  .base (.common (.triangle (1,3,4) true [9])),
  .base (.common (.triangle (2,3,4) true [9])),
  .base (.common (.triangle (2,3,8) true [9])),
  .base (.common (.quad (0,9,4,1) true [5,6])),
  .base (.common (.quad (0,2,3,8) true [5,7,9])),
  .base (.common (.quad (1,3,8,4) true [9])),
  .base (.common (.quad (2,3,8,4) true [9])),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.common (.affine 2)),
  .base (.common (.affine 6)),
  .base (.common (.affine 4)),
  .base (.common (.affine 0)),
  .base (.common (.affine 30)),
  .base (.common (.affine 25)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.affine 1)),
  .base (.common (.affine 23)),
  .base (.common (.affine 36)),
  .base (.common (.affine 24)),
  .base (.common (.affine 29)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.affine 22)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,3,9) true []))]

private def termsTUR6pmmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R6pmmpp.txt"

theorem rowTUR6pmmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR6pmmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR6pmmpp.map SideFactor.expr) termsTUR6pmmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR6pmp : List SideFactor := [
  .base (.top true false 8 []),
  .base (.top false false 8 []),
  .base (.common (.drop 11 (0,2,8) [5,6,7])),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.triangle (0,4,5) false [6])),
  .base (.common (.triangle (0,5,8) true [6])),
  .base (.common (.triangle (0,8,9) false [5,6])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (0,2,5,6) true [7])),
  .base (.common (.quad (0,2,9,8) true [5,6,7])),
  .base (.common (.quad (2,3,8,6) true [5,9])),
  .base (.common (.mesh (0,2,8,5,7,6) false 1)),
  .base (.common (.mesh (0,2,8,5,7,6) false 2)),
  .base (.common (.affine 1)),
  .base (.common (.affine 9)),
  .base (.common (.affine 13)),
  .base (.common (.affine 15)),
  .base (.common (.affine 37)),
  .base (.common (.affine 23)),
  .base (.common (.affine 21)),
  .base (.common (.affine 3)),
  .base (.common (.affine 20)),
  .base (.common (.affine 6)),
  .base (.common (.global .EF)),
  .base (.common (.affine 0)),
  .base (.common (.affine 31)),
  .base (.common (.affine 36)),
  .base (.common (.affine 12)),
  .base (.common (.affine 34)),
  .base (.common (.affine 35)),
  .base (.common (.affine 14)),
  .base (.common (.affine 25)),
  .base (.common (.affine 22)),
  .base (.common (.global .M1)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.affine 10)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,6) false [])),
  .base (.common (.triangle (0,4,6) false [])),
  .base (.common (.triangle (0,1,4) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (4,6,8) true [])),
  .base (.common (.triangle (1,2,4) true [])),
  .base (.common (.triangle (0,6,8) true []))]

private def termsTUR6pmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R6pmp.txt"

theorem rowTUR6pmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR6pmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR6pmp.map SideFactor.expr) termsTUR6pmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR6pp : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.top true false 8 []),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.triangle (0,2,5) true [7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (2,3,8) true [9])),
  .base (.common (.quad (0,2,5,6) true [7])),
  .base (.common (.quad (2,3,8,4) true [9])),
  .base (.common (.affine 25)),
  .base (.common (.affine 20)),
  .base (.common (.affine 22)),
  .base (.common (.affine 4)),
  .base (.common (.affine 6)),
  .base (.common (.affine 8)),
  .base (.common (.affine 10)),
  .base (.common (.affine 23)),
  .base (.common (.affine 30)),
  .base (.common (.affine 9)),
  .base (.common (.affine 0)),
  .base (.common (.affine 21)),
  .base (.common (.affine 24)),
  .base (.common (.affine 3)),
  .base (.common (.affine 36)),
  .base (.common (.affine 7)),
  .base (.common (.affine 1)),
  .base (.common (.affine 12)),
  .base (.common (.affine 2)),
  .base (.common (.affine 34)),
  .base (.common (.affine 5)),
  .base (.common (.affine 29)),
  .base (.common (.affine 35)),
  .base (.common (.affine 31)),
  .base (.common (.affine 15)),
  .base (.common (.affine 37)),
  .base (.common (.affine 14)),
  .base (.common (.global .M1)),
  .base (.common (.affine 11)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,8,9) false [])),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (3,5,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,4,6) false [])),
  .base (.common (.triangle (0,1,4) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,5,6) true [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (4,5,8) true [])),
  .base (.common (.triangle (4,6,8) true [])),
  .base (.common (.triangle (0,3,9) true [])),
  .base (.common (.triangle (0,5,9) true []))]

private def termsTUR6pp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R6pp.txt"

theorem rowTUR6pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR6pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR6pp.map SideFactor.expr) termsTUR6pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR7 : List SideFactor := [
  .base (.top false false 8 []),
  .base (.common (.triangle (2,4,9) false [8])),
  .base (.common (.quad (1,7,2,3) true [5])),
  .base (.common (.quad (1,6,7,2) true [5])),
  .base (.common (.affine 22)),
  .base (.common (.affine 15)),
  .base (.common (.affine 36)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.affine 27)),
  .base (.common (.affine 28)),
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.affine 16)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (4,7,8) false [])),
  .base (.common (.triangle (4,6,8) false [])),
  .base (.common (.triangle (1,3,7) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 17)),
  .base (.common (.triangle (2,4,7) true [])),
  .base (.common (.affine 23))]

private def termsTUR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R7.txt"

theorem rowTUR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR7.map SideFactor.expr) termsTUR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsTUR8 : List SideFactor := [
  .base (.common (.triangle (3,4,8) false [])),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (3,4,9) true [])),
  .base (.common (.triangle (4,8,9) true []))]

private def termsTUR8 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/TU.R8.txt"

theorem rowTUR8_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsTUR8, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTUR8.map SideFactor.expr) termsTUR8 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR0 : List SideFactor := [
  .base (.top false false 9 []),
  .base (.common (.drop 10 (0,1,8) [9])),
  .base (.top true false 9 []),
  .base (.common (.triangle (2,4,8) false [9])),
  .base (.common (.triangle (3,8,9) false [4])),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,8,4) true [5,7,9])),
  .base (.common (.affine 26)),
  .base (.common (.affine 22)),
  .base (.common (.affine 23)),
  .base (.common (.affine 0)),
  .base (.common (.affine 21)),
  .base (.common (.affine 1)),
  .base (.common (.affine 5)),
  .base (.common (.affine 25)),
  .base (.common (.affine 30)),
  .base (.common (.affine 27)),
  .base (.common (.affine 31)),
  .base (.common (.affine 4)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.affine 20)),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (0,8,9) true []))]

private def termsUTR0 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R0.txt"

theorem rowUTR0_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR0, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR0.map SideFactor.expr) termsUTR0 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR1 : List SideFactor := [
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsUTR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R1.txt"

theorem rowUTR1_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR1, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR1.map SideFactor.expr) termsUTR1 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR2 : List SideFactor := [
  .base (.top false false 9 []),
  .base (.common (.triangle (0,1,3) false [6])),
  .base (.common (.drop 10 (0,1,8) [9])),
  .base (.common (.triangle (1,3,8) true [9])),
  .base (.common (.triangle (4,8,9) true [3])),
  .base (.common (.affine 24)),
  .base (.common (.affine 20)),
  .base (.common (.affine 36)),
  .base (.common (.affine 37)),
  .base (.common (.affine 0)),
  .base (.common (.affine 21)),
  .base (.common (.affine 30)),
  .base (.common (.affine 22)),
  .base (.common (.affine 27)),
  .base (.common (.affine 6)),
  .base (.common (.affine 26)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 25)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 31)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,3,9) true [])),
  .base (.common (.triangle (0,8,9) true []))]

private def termsUTR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R2.txt"

theorem rowUTR2_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR2, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR2.map SideFactor.expr) termsUTR2 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR3 : List SideFactor := [
  .base (.top true false 9 []),
  .base (.common (.drop 11 (0,2,8) [9])),
  .base (.common (.triangle (2,4,8) false [9])),
  .base (.common (.triangle (3,8,9) false [4])),
  .base (.common (.affine 26)),
  .base (.common (.affine 22)),
  .base (.common (.affine 36)),
  .base (.common (.affine 37)),
  .base (.common (.affine 2)),
  .base (.common (.affine 20)),
  .base (.common (.affine 23)),
  .base (.common (.affine 31)),
  .base (.common (.affine 25)),
  .base (.common (.affine 4)),
  .base (.common (.affine 24)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.affine 3)),
  .base (.common (.triangle (2,3,8) true [])),
  .base (.common (.affine 27)),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.affine 30))]

private def termsUTR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R3.txt"

theorem rowUTR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR3.map SideFactor.expr) termsUTR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR4 : List SideFactor := [
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsUTR4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R4.txt"

theorem rowUTR4_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR4, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR4.map SideFactor.expr) termsUTR4 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR5 : List SideFactor := [
  .base (.top true false 9 []),
  .base (.top false false 9 []),
  .base (.common (.drop 11 (0,2,8) [9])),
  .base (.common (.triangle (1,3,8) true [9])),
  .base (.common (.triangle (4,8,9) true [3])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.affine 24)),
  .base (.common (.affine 20)),
  .base (.common (.affine 21)),
  .base (.common (.affine 0)),
  .base (.common (.affine 23)),
  .base (.common (.affine 25)),
  .base (.common (.affine 27)),
  .base (.common (.affine 31)),
  .base (.common (.affine 29)),
  .base (.common (.affine 3)),
  .base (.common (.affine 7)),
  .base (.common (.affine 6)),
  .base (.common (.affine 26)),
  .base (.common (.affine 30)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (2,8,9) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.triangle (1,3,9) true []))]

private def termsUTR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R5.txt"

theorem rowUTR5_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR5, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR5.map SideFactor.expr) termsUTR5 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR6 : List SideFactor := [
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (4,8,9) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true []))]

private def termsUTR6 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R6.txt"

theorem rowUTR6_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR6, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR6.map SideFactor.expr) termsUTR6 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR7 : List SideFactor := [
  .base (.top true false 9 []),
  .base (.top false false 9 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (1,3,8) true [9])),
  .base (.common (.triangle (4,8,9) true [3])),
  .base (.common (.affine 24)),
  .base (.common (.affine 21)),
  .base (.common (.affine 23)),
  .base (.common (.affine 25)),
  .base (.common (.affine 30)),
  .base (.common (.affine 6)),
  .base (.common (.affine 26)),
  .base (.common (.affine 7)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 20)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,8,9) false [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (3,8,9) true [])),
  .base (.common (.affine 5)),
  .base (.common (.triangle (1,3,9) true []))]

private def termsUTR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R7.txt"

theorem rowUTR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR7.map SideFactor.expr) termsUTR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR8m : List SideFactor := [
  .base (.common (.drop 10 (0,1,8) [5,6])),
  .base (.top true false 9 []),
  .base (.top false false 9 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,1,8) false [5,6])),
  .base (.common (.triangle (0,1,9) false [5,6])),
  .base (.common (.triangle (0,4,9) false [5,8])),
  .base (.common (.triangle (1,3,4) true [8])),
  .base (.common (.triangle (1,4,9) false [8])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,9,4,1) true [5,6,8])),
  .base (.common (.quad (0,2,9,4) true [5,7,8])),
  .base (.common (.quad (1,3,9,4) true [8])),
  .base (.common (.affine 4)),
  .base (.common (.affine 25)),
  .base (.common (.affine 21)),
  .base (.common (.affine 36)),
  .base (.common (.affine 7)),
  .base (.common (.affine 31)),
  .base (.common (.affine 34)),
  .base (.common (.global .EF)),
  .base (.common (.affine 1)),
  .base (.common (.affine 2)),
  .base (.common (.affine 30)),
  .base (.common (.affine 5)),
  .base (.common (.affine 6)),
  .base (.common (.affine 29)),
  .base (.common (.affine 27)),
  .base (.common (.global .M3)),
  .base (.common (.affine 22)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.affine 24)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.affine 23)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,5,8) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.affine 20)),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (0,3,8) true []))]

private def termsUTR8m : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R8m.txt"

theorem rowUTR8m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR8m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR8m.map SideFactor.expr) termsUTR8m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR8pmmm : List SideFactor := [
  .base (.top true false 9 []),
  .base (.common (.drop 12 (0,1,9) [5,6,7])),
  .base (.top false false 9 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.quad (0,2,9,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,6) true [7])),
  .base (.common (.quad (0,3,9,5) true [7])),
  .base (.common (.quad (0,3,9,6) true [7])),
  .base (.common (.quad (0,9,5,6) true [7])),
  .base (.common (.quad (1,7,2,3) true [5])),
  .base (.common (.quad (1,6,2,9) true [5])),
  .base (.common (.quad (1,7,9,4) true [5,8])),
  .base (.common (.mesh (0,1,9,5,6,7) true 0)),
  .base (.common (.mesh (0,1,9,5,6,7) true 2)),
  .base (.common (.affine 34)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 26)),
  .base (.common (.affine 36)),
  .base (.common (.affine 28)),
  .base (.common (.affine 25)),
  .base (.common (.affine 29)),
  .base (.common (.affine 16)),
  .base (.common (.affine 24)),
  .base (.common (.affine 27)),
  .base (.common (.affine 1)),
  .base (.common (.affine 37)),
  .base (.common (.affine 15)),
  .base (.common (.affine 19)),
  .base (.common (.affine 2)),
  .base (.common (.affine 30)),
  .base (.common (.affine 35)),
  .base (.common (.global .M1)),
  .base (.common (.global .M3)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (0,1,9) false [])),
  .base (.common (.triangle (0,7,9) false [])),
  .base (.common (.affine 13)),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,6,7) true [])),
  .base (.common (.triangle (1,2,9) true [])),
  .base (.common (.triangle (0,2,3) true [])),
  .base (.common (.triangle (0,3,7) true [])),
  .base (.common (.triangle (5,6,9) true []))]

private def termsUTR8pmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R8pmmm.txt"

theorem rowUTR8pmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR8pmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR8pmmm.map SideFactor.expr) termsUTR8pmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR8pmmpm : List SideFactor := [
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.top false false 9 []),
  .base (.common (.ear .CDF1_fmax)),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,2,8) true [5,7])),
  .base (.common (.triangle (0,4,9) false [5,8])),
  .base (.common (.triangle (1,3,4) true [8])),
  .base (.common (.triangle (1,4,9) false [8])),
  .base (.common (.triangle (2,3,4) true [8])),
  .base (.common (.quad (0,9,4,1) true [5,6,8])),
  .base (.common (.quad (0,2,3,8) true [5,7])),
  .base (.common (.quad (1,3,9,4) true [8])),
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.common (.quad (2,3,9,4) true [8])),
  .base (.common (.affine 4)),
  .base (.common (.affine 0)),
  .base (.common (.affine 2)),
  .base (.common (.affine 31)),
  .base (.common (.affine 6)),
  .base (.common (.affine 23)),
  .base (.common (.affine 5)),
  .base (.common (.affine 7)),
  .base (.common (.affine 3)),
  .base (.common (.affine 25)),
  .base (.common (.affine 22)),
  .base (.common (.affine 29)),
  .base (.common (.affine 37)),
  .base (.common (.triangle (2,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.affine 24)),
  .base (.common (.affine 36)),
  .base (.common (.triangle (4,8,9) true []))]

private def termsUTR8pmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R8pmmpm.txt"

theorem rowUTR8pmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR8pmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR8pmmpm.map SideFactor.expr) termsUTR8pmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR8pmmpp : List SideFactor := [
  .base (.top false false 9 []),
  .base (.top true false 9 []),
  .base (.common (.drop 13 (0,2,9) [7])),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.drop 10 (0,1,8) [6])),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.drop 11 (0,2,8) [5,7])),
  .base (.common (.triangle (0,2,4) true [5,7])),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,1,4) false [6,8])),
  .base (.common (.triangle (1,4,9) false [8])),
  .base (.common (.quad (0,2,3,5) true [7])),
  .base (.common (.affine 17)),
  .base (.common (.affine 21)),
  .base (.common (.affine 25)),
  .base (.common (.affine 27)),
  .base (.common (.affine 29)),
  .base (.common (.affine 31)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.affine 1)),
  .base (.common (.affine 3)),
  .base (.common (.affine 2)),
  .base (.common (.affine 0)),
  .base (.common (.affine 28)),
  .base (.common (.affine 34)),
  .base (.common (.affine 6)),
  .base (.common (.affine 9)),
  .base (.common (.affine 10)),
  .base (.common (.affine 23)),
  .base (.common (.affine 35)),
  .base (.common (.affine 11)),
  .base (.common (.affine 16)),
  .base (.common (.affine 18)),
  .base (.common (.affine 33)),
  .base (.common (.affine 8)),
  .base (.common (.global .M2)),
  .base (.common (.global .M3)),
  .base (.common (.global .M4)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (4,5,8) false [])),
  .base (.common (.affine 30)),
  .base (.common (.affine 36)),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.affine 24)),
  .base (.common (.affine 5)),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.triangle (0,5,7) false [])),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,3,7) true [])),
  .base (.common (.triangle (4,8,9) true [])),
  .base (.common (.triangle (0,2,7) true [])),
  .base (.common (.triangle (0,4,8) true [])),
  .base (.common (.triangle (5,6,7) true []))]

private def termsUTR8pmmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R8pmmpp.txt"

theorem rowUTR8pmmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR8pmmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR8pmmpp.map SideFactor.expr) termsUTR8pmmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR8pmp : List SideFactor := [
  .base (.top false false 9 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.top true false 9 []),
  .base (.common (.drop 12 (0,1,9) [5,6])),
  .base (.common (.drop 11 (0,2,8) [5,6,7])),
  .base (.top true true 9 []),
  .base (.common (.triangle (0,2,8) true [5,6,7])),
  .base (.common (.triangle (0,8,9) false [5,6])),
  .base (.common (.triangle (1,4,9) false [8])),
  .base (.common (.quad (0,2,8,1) true [5,6,7])),
  .base (.common (.quad (0,2,3,5) true [7])),
  .base (.common (.quad (1,3,9,4) true [8])),
  .base (.common (.mesh (0,2,8,5,7,6) false 2)),
  .base (.common (.affine 20)),
  .base (.common (.affine 24)),
  .base (.common (.affine 5)),
  .base (.common (.affine 6)),
  .base (.common (.affine 23)),
  .base (.common (.affine 1)),
  .base (.common (.affine 11)),
  .base (.common (.affine 27)),
  .base (.common (.affine 3)),
  .base (.common (.affine 4)),
  .base (.common (.affine 9)),
  .base (.common (.affine 7)),
  .base (.common (.affine 0)),
  .base (.common (.affine 31)),
  .base (.common (.affine 34)),
  .base (.common (.affine 35)),
  .base (.common (.affine 2)),
  .base (.common (.affine 25)),
  .base (.common (.affine 26)),
  .base (.common (.affine 29)),
  .base (.common (.affine 30)),
  .base (.common (.triangle (2,4,9) false [])),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.affine 21)),
  .base (.common (.triangle (3,8,9) false [])),
  .base (.common (.triangle (1,2,5) false [])),
  .base (.common (.triangle (1,4,8) false [])),
  .base (.common (.triangle (1,8,9) false [])),
  .base (.common (.affine 37)),
  .base (.common (.triangle (0,4,5) false [])),
  .base (.common (.triangle (0,5,9) false [])),
  .base (.common (.affine 22)),
  .base (.common (.triangle (2,3,9) true [])),
  .base (.common (.triangle (2,4,5) true [])),
  .base (.common (.triangle (3,4,8) true [])),
  .base (.common (.triangle (1,3,8) true [])),
  .base (.common (.affine 10)),
  .base (.common (.triangle (1,5,8) true []))]

private def termsUTR8pmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R8pmp.txt"

theorem rowUTR8pmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR8pmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR8pmp.map SideFactor.expr) termsUTR8pmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsUTR8pp : List SideFactor := [
  .base (.top false false 9 []),
  .base (.top true false 9 []),
  .base (.common (.ear .HDF1_dmax)),
  .base (.common (.drop 13 (0,2,9) [5,7])),
  .base (.top true true 9 []),
  .base (.common (.triangle (0,1,2) false [5,6,7])),
  .base (.common (.triangle (0,2,9) true [5,7])),
  .base (.common (.triangle (1,4,9) false [8])),
  .base (.common (.quad (0,2,3,1) true [5,6,7])),
  .base (.common (.quad (1,3,9,4) true [8])),
  .base (.common (.affine 2)),
  .base (.common (.affine 5)),
  .base (.common (.affine 6)),
  .base (.common (.affine 24)),
  .base (.common (.affine 37)),
  .base (.common (.affine 3)),
  .base (.common (.affine 25)),
  .base (.common (.global .EF)),
  .base (.common (.affine 0)),
  .base (.common (.affine 29)),
  .base (.common (.affine 31)),
  .base (.common (.affine 4)),
  .base (.common (.affine 7)),
  .base (.common (.affine 27)),
  .base (.common (.triangle (3,4,9) false [])),
  .base (.common (.triangle (2,3,9) true []))]

private def termsUTR8pp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerOneTop/UT.R8pp.txt"

theorem rowUTR8pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsUTR8pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsUTR8pp.map SideFactor.expr) termsUTR8pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.ThreeLowerOneTop
