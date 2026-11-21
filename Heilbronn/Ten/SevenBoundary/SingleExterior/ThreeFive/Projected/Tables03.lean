module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 11 through 15. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartBCD1 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD1 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 6 8 false),
  .plucker ⟨3,0,5,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨3,1,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨5,0,1,3,8⟩ (orient 5 1 8 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 2 8 true),
  .plucker ⟨6,0,2,3,8⟩ (orient 6 2 8 true),
  .capacity ⟨1,4,0,false⟩]

def factorsBCD1 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,5) true,
  .tri (0,3,6) true,
  .tri (0,4,8) false,
  .tri (0,4,9) false,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,5,7) true,
  .tri (1,5,8) false,
  .tri (1,6,7) true,
  .tri (1,8,9) true,
  .tri (2,3,4) true,
  .triOne (3,4,5) 8,
  .tri (2,3,5) true,
  .tri (2,3,8) true,
  .tri (3,4,8) true,
  .tri (3,5,8) false,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (4,8,9) false,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .quadBoth (0,1,3,4),
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,4,5) (69/100),
  .UBR]

private def termsBCD1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD1.txt"

theorem rowBCD1_false {z : ℕ → ℝ} (hz : chartBCD1.Box z)
    (hf : ∀ f ∈ factorsBCD1, 0 ≤ (f.expr chartBCD1.coord chartBCD1.affine).eval (chartBCD1.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD1.map (Factor.expr chartBCD1.coord chartBCD1.affine)) termsBCD1
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD2 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD2 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,6,7,8⟩ (orient 3 6 8 true),
  .plucker ⟨3,1,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,1,7,8,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,0,false⟩,
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨2,1,6,7,9⟩ (orient 2 6 9 true)]

def factorsBCD2 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,3,8) true,
  .tri (0,5,7) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,5) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (1,3,7) 8,
  .triOne (2,3,7) 8,
  .tri (2,3,7) true,
  .tri (2,3,8) true,
  .tri (2,4,6) true,
  .tri (2,4,9) true,
  .tri (2,7,8) false,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,6,8) true,
  .tri (3,7,8) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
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
  .quadBoth (0,1,3,4),
  .quadBoth (0,1,3,7),
  .triangleCap (0,1,5) (69/100),
  .UBR,
  .UCDEF]

private def termsBCD2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD2.txt"

theorem rowBCD2_false {z : ℕ → ℝ} (hz : chartBCD2.Box z)
    (hf : ∀ f ∈ factorsBCD2, 0 ≤ (f.expr chartBCD2.coord chartBCD2.affine).eval (chartBCD2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD2.map (Factor.expr chartBCD2.coord chartBCD2.affine)) termsBCD2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD3a : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD3a : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .capacity ⟨1,4,0,false⟩]

def factorsBCD3a : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,3,5) true,
  .tri (0,3,9) true,
  .tri (0,4,8) false,
  .tri (0,5,7) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,2,9) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,4) 9,
  .triTwo (0,3,4),
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .tri (2,3,8) true,
  .tri (2,5,8) false,
  .tri (2,6,8) false,
  .tri (2,8,9) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,6,9) true,
  .EL,
  .tri (4,8,9) false,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .AHGFE,
  .triangleCap (2,6,7) (69/100)]

private def termsBCD3a : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD3a.txt"

theorem rowBCD3a_false {z : ℕ → ℝ} (hz : chartBCD3a.Box z)
    (hf : ∀ f ∈ factorsBCD3a, 0 ≤ (f.expr chartBCD3a.coord chartBCD3a.affine).eval (chartBCD3a.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD3a.map (Factor.expr chartBCD3a.coord chartBCD3a.affine)) termsBCD3a
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD3b : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD3b : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsBCD3b : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,3) true,
  .tri (0,2,7) true,
  .tri (0,2,8) true,
  .tri (0,2,9) true,
  .tri (0,3,9) true,
  .tri (0,4,5) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,5,6) true,
  .tri (1,8,9) true,
  .triOne (0,1,4) 9,
  .triTwo (0,3,4),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (2,7,8) false,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,5,8) true,
  .tri (3,6,7) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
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

private def termsBCD3b : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD3b.txt"

theorem rowBCD3b_false {z : ℕ → ℝ} (hz : chartBCD3b.Box z)
    (hf : ∀ f ∈ factorsBCD3b, 0 ≤ (f.expr chartBCD3b.coord chartBCD3b.affine).eval (chartBCD3b.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD3b.map (Factor.expr chartBCD3b.coord chartBCD3b.affine)) termsBCD3b
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD4 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD4 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 5 8 false),
  .plucker ⟨2,0,4,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 1 8 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true)]

def factorsBCD4 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,5) true,
  .tri (0,3,8) true,
  .tri (0,3,9) false,
  .tri (0,4,9) false,
  .tri (0,5,6) true,
  .tri (0,5,7) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,4) true,
  .tri (1,2,9) true,
  .tri (1,3,4) true,
  .tri (1,3,7) true,
  .tri (1,3,8) true,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,3) 9,
  .triOne (0,1,4) 9,
  .triOne (1,3,4) 8,
  .triOne (2,3,4) 8,
  .triOne (2,3,5) 8,
  .tri (2,3,6) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) false,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,6,7) true,
  .EP,
  .occupiedEar .CDE 8,
  .tri (5,6,7) true,
  .tri (5,7,9) true,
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
  .HABCD,
  .quadBoth (0,1,3,4),
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,4) 1 4 false false]

private def termsBCD4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD4.txt"

theorem rowBCD4_false {z : ℕ → ℝ} (hz : chartBCD4.Box z)
    (hf : ∀ f ∈ factorsBCD4, 0 ≤ (f.expr chartBCD4.coord chartBCD4.affine).eval (chartBCD4.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD4.map (Factor.expr chartBCD4.coord chartBCD4.affine)) termsBCD4
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
