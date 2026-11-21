module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 91 through 93. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR91 : Chart := ⟨7,false,none,false,false,false⟩

def traceR91 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .capacity ⟨7,2,6,false⟩]

def factorsR91 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,4,9) true,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,3) 8,
  .triOne (1,2,7) 8,
  .triTwo (1,3,7),
  .tri (2,3,4) true,
  .tri (2,4,9) true,
  .tri (2,5,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,6,7) true,
  .tri (3,7,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,6,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (6,7,9) true,
  .tri (7,8,9) true,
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
  .AHGFE,
  .DEFGH,
  .quadBoth (0,1,3,7),
  .spread (0,2,3,7) 0 3 false false,
  .spread (1,2,6,7) 1 6 false false,
  .spread (1,2,6,7) 2 7 true false,
  .triangleCap (2,3,7) (69/100)]

private def termsR91 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R91.txt"

theorem rowR91_false {z : ℕ → ℝ} (hz : chartR91.Box z)
    (hf : ∀ f ∈ factorsR91, 0 ≤ (f.expr chartR91.coord chartR91.affine).eval (chartR91.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR91.map (Factor.expr chartR91.coord chartR91.affine)) termsR91
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR92 : Chart := ⟨7,false,none,true,false,false⟩

def traceR92 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .capacity ⟨4,0,1,true⟩,
  .capacity ⟨7,2,6,false⟩]

def factorsR92 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (0,4,8) false,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (1,3,8) true,
  .tri (1,4,8) true,
  .tri (1,5,8) false,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,2,3) 8,
  .triOne (1,4,5) 8,
  .triTwo (1,4,7),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) true,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,5,6) true,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,9) true,
  .EP,
  .chain ![0,1,2,3,4] false (69/100),
  .chain ![2,3,4,5,6] false (69/100),
  .chain ![3,6,0,1,2] false (69/100),
  .chain ![5,6,7,0,1] true (69/100),
  .chain ![6,2,3,4,5] true (157/250),
  .chain ![6,7,0,1,5] false (121/250),
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (6,7,9) true,
  .tri (6,8,9) false,
  .tri (7,8,9) true,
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
  .DEFGH,
  .spread (1,2,6,7) 2 7 true false,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (2,6,7) (69/100)]

private def termsR92 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R92.txt"

theorem rowR92_false {z : ℕ → ℝ} (hz : chartR92.Box z)
    (hf : ∀ f ∈ factorsR92, 0 ≤ (f.expr chartR92.coord chartR92.affine).eval (chartR92.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR92.map (Factor.expr chartR92.coord chartR92.affine)) termsR92
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR93 : Chart := ⟨7,false,none,true,false,false⟩

def traceR93 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .capacity ⟨7,2,6,false⟩]

def factorsR93 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,4,8) false,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .triOne (0,1,3) 8,
  .triOne (0,2,3) 8,
  .triOne (1,3,4) 8,
  .triOne (1,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) true,
  .tri (2,8,9) false,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,7,9) true,
  .chain ![2,6,7,0,1] true (121/250),
  .chain ![5,6,0,1,4] true (69/100),
  .tri (5,6,7) true,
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
  .AHGFE,
  .DEFGH,
  .quadBoth (0,2,6,7),
  .spread (1,2,6,7) 2 7 true false,
  .spread (1,3,4,7) 1 4 false false,
  .spread (1,3,4,7) 3 7 true false]

private def termsR93 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R93.txt"

theorem rowR93_false {z : ℕ → ℝ} (hz : chartR93.Box z)
    (hf : ∀ f ∈ factorsR93, 0 ≤ (f.expr chartR93.coord chartR93.affine).eval (chartR93.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR93.map (Factor.expr chartR93.coord chartR93.affine)) termsR93
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
