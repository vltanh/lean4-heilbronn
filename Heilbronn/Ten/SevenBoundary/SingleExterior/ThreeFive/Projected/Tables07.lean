module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 31 through 35. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartCDE9 : Chart := ⟨2,true,none,false,true,true⟩

def traceCDE9 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩]

def factorsCDE9 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,4,8) false,
  .tri (0,5,6) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,2,6) true,
  .tri (1,3,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (0,2,3) 9,
  .triTwo (0,2,4),
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,8) false,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,5,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,8,9) false,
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
  .AHGFE,
  .quadBoth (0,1,2,4),
  .quadBoth (0,2,4,7),
  .spread (0,1,3,4) 0 3 true false,
  .spread (1,2,4,5) 2 5 false false,
  .SUP]

private def termsCDE9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE9.txt"

theorem rowCDE9_false {z : ℕ → ℝ} (hz : chartCDE9.Box z)
    (hf : ∀ f ∈ factorsCDE9, 0 ≤ (f.expr chartCDE9.coord chartCDE9.affine).eval (chartCDE9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE9.map (Factor.expr chartCDE9.coord chartCDE9.affine)) termsCDE9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE10 : Chart := ⟨2,true,none,false,true,true⟩

def traceCDE10 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 6 8 true),
  .capacity ⟨1,4,5,true⟩]

def factorsCDE10 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,4,8) true,
  .tri (0,6,7) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,9) false,
  .tri (1,6,7) true,
  .triOne (0,1,3) 9,
  .triOne (0,2,3) 9,
  .triOne (0,2,5) 9,
  .triOne (1,3,4) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,4,8) true,
  .tri (2,5,7) true,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,5,6) true,
  .tri (3,6,7) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,7,8) true,
  .EL,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) false,
  .tri (6,7,9) true,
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
  .AHGFE,
  .HABCD,
  .spread (1,2,4,5) 2 5 false false,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,4,5) (69/100),
  .UGHAB]

private def termsCDE10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE10.txt"

theorem rowCDE10_false {z : ℕ → ℝ} (hz : chartCDE10.Box z)
    (hf : ∀ f ∈ factorsCDE10, 0 ≤ (f.expr chartCDE10.coord chartCDE10.affine).eval (chartCDE10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE10.map (Factor.expr chartCDE10.coord chartCDE10.affine)) termsCDE10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF2 : Chart := ⟨3,true,none,false,false,false⟩

def traceDEF2 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨1,0,5,8,9⟩ (orient 1 5 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 0 8 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 0 9 true)]

def factorsDEF2 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) true,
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
  .HABCD,
  .quadBoth (2,3,5,6)]

private def termsDEF2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF2.txt"

theorem rowDEF2_false {z : ℕ → ℝ} (hz : chartDEF2.Box z)
    (hf : ∀ f ∈ factorsDEF2, 0 ≤ (f.expr chartDEF2.coord chartDEF2.affine).eval (chartDEF2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF2.map (Factor.expr chartDEF2.coord chartDEF2.affine)) termsDEF2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF3 : Chart := ⟨3,true,none,false,true,true⟩

def traceDEF3 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false)]

def factorsDEF3 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (1,4,5) true,
  .tri (1,5,8) true,
  .tri (1,6,9) false,
  .triOne (2,3,6) 9,
  .triTwo (2,5,6),
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,9) true,
  .tri (2,6,8) false,
  .tri (2,6,9) false,
  .tri (2,7,8) false,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,7) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .ER,
  .tri (5,7,8) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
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
  .DEFGH]

private def termsDEF3 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF3.txt"

theorem rowDEF3_false {z : ℕ → ℝ} (hz : chartDEF3.Box z)
    (hf : ∀ f ∈ factorsDEF3, 0 ≤ (f.expr chartDEF3.coord chartDEF3.affine).eval (chartDEF3.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF3.map (Factor.expr chartDEF3.coord chartDEF3.affine)) termsDEF3
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartDEF4 : Chart := ⟨3,true,none,false,true,false⟩

def traceDEF4 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 7 8 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨6,0,3,4,8⟩ (orient 6 3 8 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true)]

def factorsDEF4 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,5,8) true,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .triOne (4,5,6) 8,
  .tri (2,5,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,6,8) false,
  .tri (4,6,9) true,
  .tri (4,7,8) false,
  .EL,
  .ER,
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
  .ABCDE,
  .BCDEF,
  .HABCD,
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false]

private def termsDEF4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/DEF4.txt"

theorem rowDEF4_false {z : ℕ → ℝ} (hz : chartDEF4.Box z)
    (hf : ∀ f ∈ factorsDEF4, 0 ≤ (f.expr chartDEF4.coord chartDEF4.affine).eval (chartDEF4.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsDEF4.map (Factor.expr chartDEF4.coord chartDEF4.affine)) termsDEF4
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
