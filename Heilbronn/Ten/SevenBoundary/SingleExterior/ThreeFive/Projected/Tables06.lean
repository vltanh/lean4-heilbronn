module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 26 through 30. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartCDE4 : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE4 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 4 9 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 0 9 true),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true)]

def factorsCDE4 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,8,9) false,
  .tri (1,2,9) true,
  .tri (1,3,9) false,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,7) true,
  .tri (1,6,7) true,
  .triOne (1,2,3) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,4,6) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .EP,
  .ER,
  .occupiedEar .BCD 9,
  .tri (5,6,7) true,
  .tri (5,7,8) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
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
  .UBR]

private def termsCDE4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE4.txt"

theorem rowCDE4_false {z : ℕ → ℝ} (hz : chartCDE4.Box z)
    (hf : ∀ f ∈ factorsCDE4, 0 ≤ (f.expr chartCDE4.coord chartCDE4.affine).eval (chartCDE4.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE4.map (Factor.expr chartCDE4.coord chartCDE4.affine)) termsCDE4
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE5 : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE5 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨7,0,2,3,9⟩ (orient 7 3 9 false),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsCDE5 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,8) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (1,8,9) false,
  .triOne (1,2,4) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,6,7) true,
  .tri (2,6,9) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .EL,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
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
  .spread (1,2,4,5) 2 5 false false,
  .triangleCap (0,1,4) (69/100)]

private def termsCDE5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE5.txt"

theorem rowCDE5_false {z : ℕ → ℝ} (hz : chartCDE5.Box z)
    (hf : ∀ f ∈ factorsCDE5, 0 ≤ (f.expr chartCDE5.coord chartCDE5.affine).eval (chartCDE5.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE5.map (Factor.expr chartCDE5.coord chartCDE5.affine)) termsCDE5
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE6 : Chart := ⟨2,true,none,false,true,true⟩

def traceCDE6 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsCDE6 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (1,2,4) 9,
  .triOne (2,4,5) 8,
  .triTwo (2,4,7),
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,3,7) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,7) true,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) true,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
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
  .UCDEF]

private def termsCDE6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE6.txt"

theorem rowCDE6_false {z : ℕ → ℝ} (hz : chartCDE6.Box z)
    (hf : ∀ f ∈ factorsCDE6, 0 ≤ (f.expr chartCDE6.coord chartCDE6.affine).eval (chartCDE6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE6.map (Factor.expr chartCDE6.coord chartCDE6.affine)) termsCDE6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE7 : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE7 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨0,4,5,true⟩,
  .capacity ⟨1,4,5,true⟩]

def factorsCDE7 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,3,9) true,
  .tri (0,4,9) false,
  .tri (0,5,8) false,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,6,9) false,
  .triOne (1,3,4) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,7,8) false,
  .EL,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) false,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .HABCD,
  .spread (2,4,5,7) 4 7 false false,
  .triangleCap (0,4,5) (69/100)]

private def termsCDE7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE7.txt"

theorem rowCDE7_false {z : ℕ → ℝ} (hz : chartCDE7.Box z)
    (hf : ∀ f ∈ factorsCDE7, 0 ≤ (f.expr chartCDE7.coord chartCDE7.affine).eval (chartCDE7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE7.map (Factor.expr chartCDE7.coord chartCDE7.affine)) termsCDE7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE8 : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE8 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨1,4,5,true⟩]

def factorsCDE8 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,9) false,
  .triOne (0,1,3) 9,
  .triOne (0,2,3) 9,
  .triOne (1,2,4) 9,
  .triOne (1,3,4) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (4,5,8) true,
  .tri (4,7,8) false,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) false,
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
  .quadBoth (1,3,4,5),
  .spread (0,2,4,5) 0 4 true false,
  .spread (1,2,4,5) 1 4 true false,
  .spread (1,2,4,5) 2 5 false false]

private def termsCDE8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE8.txt"

theorem rowCDE8_false {z : ℕ → ℝ} (hz : chartCDE8.Box z)
    (hf : ∀ f ∈ factorsCDE8, 0 ≤ (f.expr chartCDE8.coord chartCDE8.affine).eval (chartCDE8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE8.map (Factor.expr chartCDE8.coord chartCDE8.affine)) termsCDE8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
