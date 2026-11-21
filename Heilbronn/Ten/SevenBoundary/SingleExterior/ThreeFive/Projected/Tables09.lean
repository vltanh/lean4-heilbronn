module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 41 through 45. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartDEF10 : Chart := ⟨3,true,none,false,true,true⟩

def traceDEF10 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨3,6,2,false⟩]

def factorsDEF10 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,4) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,5,8) true,
  .tri (1,6,7) true,
  .triOne (2,3,5) 9,
  .tri (2,3,4) true,
  .triOne (3,4,6) 8,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,6) true,
  .tri (3,4,9) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,7,9) true,
  .tri (3,8,9) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,7,9) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,8,9) false,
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
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .BCDEF,
  .DEFGH,
  .HABCD,
  .quadBoth (2,3,4,6),
  .spread (1,3,5,7) 1 5 true false,
  .spread (1,3,5,7) 3 7 false false,
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .spread (2,3,5,7) 3 7 false false]

private def termsDEF10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF10.txt"

theorem rowDEF10_false {z : ℕ → ℝ} (hz : chartDEF10.Box z)
    (hf : ∀ f ∈ factorsDEF10, 0 ≤ (f.expr chartDEF10.coord chartDEF10.affine).eval (chartDEF10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF10.map (Factor.expr chartDEF10.coord chartDEF10.affine)) termsDEF10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartEFG1 : Chart := ⟨4,true,none,false,false,true⟩

def traceEFG1 : List ArcStep := [
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 5 9 false),
  .plucker ⟨2,0,4,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,2,3,9⟩ (orient 4 0 9 true),
  .plucker ⟨4,1,2,3,9⟩ (orient 4 1 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,7,true⟩]

def factorsEFG1 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,3,9) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (1,2,3) true,
  .tri (1,4,6) true,
  .tri (1,5,6) true,
  .tri (1,6,7) true,
  .tri (1,6,9) false,
  .triOne (1,3,4) 9,
  .triOne (2,3,4) 9,
  .triOne (2,5,7) 8,
  .tri (2,3,6) true,
  .tri (2,3,9) true,
  .tri (2,4,7) true,
  .tri (2,4,9) false,
  .tri (2,5,9) false,
  .tri (2,7,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,8) false,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,9) true,
  .ER,
  .occupiedEar .CDE 9,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,7,9) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
  .tri (7,8,9) false,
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
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .HABCD,
  .quadBoth (3,4,6,7),
  .UABCD,
  .UCDEF,
  .triangleCap (2,3,6) (69/100),
  .UEFGH]

private def termsEFG1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/EFG1.txt"

theorem rowEFG1_false {z : ℕ → ℝ} (hz : chartEFG1.Box z)
    (hf : ∀ f ∈ factorsEFG1, 0 ≤ (f.expr chartEFG1.coord chartEFG1.affine).eval (chartEFG1.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsEFG1.map (Factor.expr chartEFG1.coord chartEFG1.affine)) termsEFG1
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartEFG2 : Chart := ⟨4,true,none,false,true,true⟩

def traceEFG2 : List ArcStep := [
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 8 true),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 1 9 false),
  .capacity ⟨5,0,4,false⟩,
  .capacity ⟨3,6,7,true⟩,
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 false),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsEFG2 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,2,5) true,
  .tri (0,4,9) true,
  .tri (0,5,8) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,4,8) true,
  .tri (1,6,7) true,
  .tri (1,6,9) false,
  .tri (2,3,4) true,
  .triOne (3,4,6) 9,
  .triOne (3,5,7) 8,
  .tri (2,3,9) true,
  .tri (2,5,6) true,
  .tri (2,6,9) false,
  .tri (3,4,9) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,6,7) true,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
  .tri (5,7,9) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
  .tri (7,8,9) false,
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
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .BCDEF,
  .HABCD,
  .quadBoth (0,4,6,7),
  .quadBoth (3,4,6,7),
  .UABCD,
  .triangleCap (0,4,5) (69/100),
  .triangleCap (3,6,7) (69/100)]

private def termsEFG2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/EFG2.txt"

theorem rowEFG2_false {z : ℕ → ℝ} (hz : chartEFG2.Box z)
    (hf : ∀ f ∈ factorsEFG2, 0 ≤ (f.expr chartEFG2.coord chartEFG2.affine).eval (chartEFG2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsEFG2.map (Factor.expr chartEFG2.coord chartEFG2.affine)) termsEFG2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartEFG3 : Chart := ⟨4,true,none,false,true,true⟩

def traceEFG3 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .capacity ⟨3,6,7,true⟩,
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsEFG3 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,4) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,5,7) true,
  .triOne (2,5,7) 8,
  .triTwo (3,4,7),
  .triOne (3,5,7) 8,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,7,8) true,
  .EL,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (6,7,8) true,
  .tri (6,8,9) true,
  .tri (7,8,9) false,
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
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .triangleCap (0,1,5) (69/100),
  .UBR]

private def termsEFG3 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/EFG3.txt"

theorem rowEFG3_false {z : ℕ → ℝ} (hz : chartEFG3.Box z)
    (hf : ∀ f ∈ factorsEFG3, 0 ≤ (f.expr chartEFG3.coord chartEFG3.affine).eval (chartEFG3.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsEFG3.map (Factor.expr chartEFG3.coord chartEFG3.affine)) termsEFG3
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartEFG4 : Chart := ⟨4,true,none,false,false,true⟩

def traceEFG4 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 6 9 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,1,3,9⟩ (orient 5 1 9 true),
  .plucker ⟨5,0,2,3,9⟩ (orient 5 2 9 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsEFG4 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,3,5) true,
  .tri (0,4,8) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,5) true,
  .tri (1,3,6) true,
  .tri (1,5,6) true,
  .tri (1,6,7) true,
  .tri (1,6,9) false,
  .triOne (2,4,7) 9,
  .tri (2,3,4) true,
  .triOne (3,4,5) 9,
  .tri (2,3,5) true,
  .tri (2,3,9) true,
  .triOne (4,6,7) 8,
  .tri (2,4,9) true,
  .tri (2,5,8) true,
  .tri (2,7,8) false,
  .tri (3,4,9) true,
  .tri (3,5,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,8,9) true,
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
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 38,
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .DEFGH,
  .quadBoth (3,4,5,7),
  .spread (2,4,5,7) 2 5 true false,
  .spread (3,4,5,7) 3 5 true false,
  .spread (3,4,5,7) 4 7 false false,
  .spread (3,4,6,7) 4 7 false false,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (1,4,5) (69/100),
  .UBR,
  .triangleCap (2,6,7) (69/100),
  .UGHAB]

private def termsEFG4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/EFG4.txt"

theorem rowEFG4_false {z : ℕ → ℝ} (hz : chartEFG4.Box z)
    (hf : ∀ f ∈ factorsEFG4, 0 ≤ (f.expr chartEFG4.coord chartEFG4.affine).eval (chartEFG4.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsEFG4.map (Factor.expr chartEFG4.coord chartEFG4.affine)) termsEFG4
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
