module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 21 through 25. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartBCD10 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD10 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .capacity ⟨1,4,0,false⟩]

def factorsBCD10 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,7) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,5,9) true,
  .tri (1,6,9) false,
  .tri (1,7,9) false,
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .tri (4,8,9) false,
  .EP,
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
  .affine 9,
  .AHGFE,
  .quadBoth (1,2,4,6),
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,4) 1 4 false false,
  .SUP,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,1,5) (69/100),
  .UCDEF]

private def termsBCD10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD10.txt"

theorem rowBCD10_false {z : ℕ → ℝ} (hz : chartBCD10.Box z)
    (hf : ∀ f ∈ factorsBCD10, 0 ≤ (f.expr chartBCD10.coord chartBCD10.affine).eval (chartBCD10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD10.map (Factor.expr chartBCD10.coord chartBCD10.affine)) termsBCD10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE1 : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE1 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 3 9 false),
  .plucker ⟨0,1,2,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,1,6,9⟩ (orient 2 6 9 true),
  .plucker ⟨2,0,1,7,9⟩ (orient 2 7 9 true),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩]

def factorsCDE1 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,3) true,
  .tri (0,2,9) false,
  .tri (0,4,9) false,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,7) true,
  .tri (1,5,8) false,
  .tri (1,5,9) false,
  .tri (1,7,9) false,
  .tri (1,8,9) false,
  .triOne (0,1,2) 9,
  .triOne (1,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,6,7) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,6,7) true,
  .tri (3,6,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .occupiedEar .ABC 9,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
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
  .quadBoth (1,2,4,5),
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,4,5) (69/100),
  .triangleCap (2,6,7) (69/100)]

private def termsCDE1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE1.txt"

theorem rowCDE1_false {z : ℕ → ℝ} (hz : chartCDE1.Box z)
    (hf : ∀ f ∈ factorsCDE1, 0 ≤ (f.expr chartCDE1.coord chartCDE1.affine).eval (chartCDE1.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE1.map (Factor.expr chartCDE1.coord chartCDE1.affine)) termsCDE1
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE2 : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE2 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 7 9 false),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 8 false),
  .plucker ⟨3,2,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsCDE2 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,6,7) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (2,3,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,6,9) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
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
  .quadBoth (1,2,4,5)]

private def termsCDE2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE2.txt"

theorem rowCDE2_false {z : ℕ → ℝ} (hz : chartCDE2.Box z)
    (hf : ∀ f ∈ factorsCDE2, 0 ≤ (f.expr chartCDE2.coord chartCDE2.affine).eval (chartCDE2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE2.map (Factor.expr chartCDE2.coord chartCDE2.affine)) termsCDE2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE3a : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE3a : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 3 8 false),
  .capacity ⟨1,4,5,true⟩]

def factorsCDE3a : List Factor := [
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (1,2,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (1,5,9) false,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triOne (0,2,3) 9,
  .triTwo (1,2,5),
  .triOne (1,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,7,8) false,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,9) true,
  .tri (3,7,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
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
  .quadBoth (0,2,5,6),
  .UBR,
  .triangleCap (2,3,6) (69/100),
  .UEFGH]

private def termsCDE3a : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE3a.txt"

theorem rowCDE3a_false {z : ℕ → ℝ} (hz : chartCDE3a.Box z)
    (hf : ∀ f ∈ factorsCDE3a, 0 ≤ (f.expr chartCDE3a.coord chartCDE3a.affine).eval (chartCDE3a.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE3a.map (Factor.expr chartCDE3a.coord chartCDE3a.affine)) termsCDE3a
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartCDE3b : Chart := ⟨2,true,none,false,false,true⟩

def traceCDE3b : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 3 8 false),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsCDE3b : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,3) true,
  .tri (0,3,9) true,
  .tri (0,4,9) false,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (1,5,9) false,
  .tri (1,8,9) false,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,6) true,
  .tri (2,5,8) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,5,8) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,7,8) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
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
  .DEFGH,
  .HABCD,
  .triangleCap (2,3,6) (69/100)]

private def termsCDE3b : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/CDE3b.txt"

theorem rowCDE3b_false {z : ℕ → ℝ} (hz : chartCDE3b.Box z)
    (hf : ∀ f ∈ factorsCDE3b, 0 ≤ (f.expr chartCDE3b.coord chartCDE3b.affine).eval (chartCDE3b.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsCDE3b.map (Factor.expr chartCDE3b.coord chartCDE3b.affine)) termsCDE3b
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
