module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 36 through 40. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartDEF5 : Chart := ⟨3,true,none,false,true,false⟩

def traceDEF5 : List ArcStep := [
  .plucker ⟨0,1,4,5,8⟩ (orient 0 4 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false)]

def factorsDEF5 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,2,9) true,
  .tri (0,3,5) true,
  .tri (0,5,7) true,
  .tri (0,5,8) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,9) true,
  .tri (1,6,7) true,
  .triOne (0,4,6) 8,
  .triOne (2,3,5) 9,
  .triOne (2,5,6) 8,
  .triOne (3,4,6) 8,
  .tri (2,3,6) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (2,7,8) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,5,6) true,
  .tri (3,5,7) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,7) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,8) true,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) false,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .quadBoth (2,3,5,6),
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .UGHAB]

private def termsDEF5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF5.txt"

theorem rowDEF5_false {z : ℕ → ℝ} (hz : chartDEF5.Box z)
    (hf : ∀ f ∈ factorsDEF5, 0 ≤ (f.expr chartDEF5.coord chartDEF5.affine).eval (chartDEF5.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF5.map (Factor.expr chartDEF5.coord chartDEF5.affine)) termsDEF5
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF6 : Chart := ⟨3,true,none,false,true,false⟩

def traceDEF6 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false)]

def factorsDEF6 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,2,9) true,
  .tri (0,3,8) true,
  .tri (0,3,9) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,5,6) true,
  .tri (1,5,8) true,
  .triTwo (0,3,5),
  .triOne (3,5,7) 8,
  .tri (2,3,9) true,
  .tri (2,5,9) false,
  .tri (2,6,7) true,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,5,9) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,7,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,8,9) false,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .quadBoth (0,3,4,7),
  .quadBoth (2,3,5,6),
  .spread (2,3,5,6) 2 5 true false]

private def termsDEF6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF6.txt"

theorem rowDEF6_false {z : ℕ → ℝ} (hz : chartDEF6.Box z)
    (hf : ∀ f ∈ factorsDEF6, 0 ≤ (f.expr chartDEF6.coord chartDEF6.affine).eval (chartDEF6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF6.map (Factor.expr chartDEF6.coord chartDEF6.affine)) termsDEF6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF7 : Chart := ⟨3,true,none,false,true,true⟩

def traceDEF7 : List ArcStep := [
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,3,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩,
  .capacity ⟨3,7,2,false⟩]

def factorsDEF7 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,3,8) true,
  .tri (0,3,9) false,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,7) true,
  .tri (1,2,9) true,
  .tri (1,3,8) true,
  .tri (1,5,8) true,
  .triOne (2,3,5) 9,
  .triOne (2,3,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,7) true,
  .tri (2,8,9) false,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,7) true,
  .tri (3,6,8) false,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .quadBoth (2,3,4,6),
  .spread (0,2,3,5) 0 3 true false,
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false]

private def termsDEF7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF7.txt"

theorem rowDEF7_false {z : ℕ → ℝ} (hz : chartDEF7.Box z)
    (hf : ∀ f ∈ factorsDEF7, 0 ≤ (f.expr chartDEF7.coord chartDEF7.affine).eval (chartDEF7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF7.map (Factor.expr chartDEF7.coord chartDEF7.affine)) termsDEF7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF8 : Chart := ⟨3,true,none,false,true,true⟩

def traceDEF8 : List ArcStep := [
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,0,3,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨3,6,2,false⟩]

def factorsDEF8 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,5) true,
  .tri (0,3,8) true,
  .tri (0,3,9) false,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (1,2,5) true,
  .tri (1,2,9) true,
  .tri (1,5,8) true,
  .tri (1,6,8) false,
  .tri (1,6,9) false,
  .tri (1,7,8) false,
  .triOne (0,2,3) 9,
  .triOne (2,3,5) 9,
  .triOne (3,4,6) 8,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,8,9) false,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,6,8) false,
  .tri (3,7,9) true,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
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
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .spread (2,3,5,7) 3 7 false false,
  .triangleCap (2,3,7) (69/100)]

private def termsDEF8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF8.txt"

theorem rowDEF8_false {z : ℕ → ℝ} (hz : chartDEF8.Box z)
    (hf : ∀ f ∈ factorsDEF8, 0 ≤ (f.expr chartDEF8.coord chartDEF8.affine).eval (chartDEF8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF8.map (Factor.expr chartDEF8.coord chartDEF8.affine)) termsDEF8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF9 : Chart := ⟨3,true,none,false,true,true⟩

def traceDEF9 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨3,0,7,8,9⟩ (orient 3 7 8 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩]

def factorsDEF9 : List Factor := [
  .tri (0,1,3) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,5,8) true,
  .tri (1,6,7) true,
  .triOne (1,4,6) 8,
  .triOne (2,3,5) 9,
  .triOne (3,4,6) 8,
  .triOne (3,4,7) 9,
  .triTwo (3,5,7),
  .tri (2,3,7) true,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,7) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,7,9) false,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,6,9) true,
  .tri (4,7,8) false,
  .tri (4,7,9) true,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,8,9) false,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .HABCD,
  .quadBoth (2,3,4,6),
  .quadBoth (2,3,5,6),
  .quadBoth (3,4,6,7),
  .quadBoth (3,5,6,7),
  .spread (1,3,5,6) 1 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .spread (3,4,6,7) 3 6 false false,
  .spread (3,4,6,7) 4 7 false false]

private def termsDEF9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF9.txt"

theorem rowDEF9_false {z : ℕ → ℝ} (hz : chartDEF9.Box z)
    (hf : ∀ f ∈ factorsDEF9, 0 ≤ (f.expr chartDEF9.coord chartDEF9.affine).eval (chartDEF9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF9.map (Factor.expr chartDEF9.coord chartDEF9.affine)) termsDEF9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
