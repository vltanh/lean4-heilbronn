module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 71 through 75. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR71 : Chart := ⟨6,false,none,true,false,false⟩

def traceR71 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,2,4,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 3 8 true),
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 6 8 true),
  .capacity ⟨5,0,4,true⟩]

def factorsR71 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,8) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,5,8) true,
  .tri (1,5,9) true,
  .tri (1,6,8) false,
  .tri (1,7,8) false,
  .tri (1,8,9) false,
  .triOne (0,4,5) 8,
  .triTwo (0,4,6),
  .triTwo (1,4,6),
  .triTwo (1,5,6),
  .triTwo (1,5,7),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,6,8) true,
  .tri (3,8,9) false,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,8,9) false,
  .ER,
  .chain ![5,6,7,0,4] true (69/100),
  .tri (5,7,9) true,
  .tri (5,8,9) false,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBL,
  .ABCDE,
  .BCDEF,
  .quadBoth (0,4,5,7),
  .UABCD,
  .triangleCap (0,1,5) (69/100),
  .UEFGH]

private def termsR71 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R71.txt"

theorem rowR71_false {z : ℕ → ℝ} (hz : chartR71.Box z)
    (hf : ∀ f ∈ factorsR71, 0 ≤ (f.expr chartR71.coord chartR71.affine).eval (chartR71.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR71.map (Factor.expr chartR71.coord chartR71.affine)) termsR71
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR72 : Chart := ⟨6,false,none,true,false,false⟩

def traceR72 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,1,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false),
  .capacity ⟨4,0,1,true⟩,
  .capacity ⟨5,0,1,true⟩]

def factorsR72 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,8) false,
  .tri (0,4,9) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,5,8) true,
  .tri (1,6,8) false,
  .tri (1,8,9) false,
  .triOne (1,2,7) 8,
  .triTwo (1,5,6),
  .tri (2,3,4) true,
  .tri (2,6,8) true,
  .tri (2,6,9) false,
  .tri (2,7,8) true,
  .tri (3,4,5) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,6,9) true,
  .ER,
  .chain ![1,4,5,6,0] false (69/100),
  .chain ![2,3,4,5,1] false (121/250),
  .chain ![6,7,0,4,5] false (121/250),
  .chain ![7,1,2,5,6] true (121/250),
  .tri (5,7,8) true,
  .tri (5,7,9) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .BCDEF,
  .triangleCap (0,1,5) (69/100)]

private def termsR72 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R72.txt"

theorem rowR72_false {z : ℕ → ℝ} (hz : chartR72.Box z)
    (hf : ∀ f ∈ factorsR72, 0 ≤ (f.expr chartR72.coord chartR72.affine).eval (chartR72.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR72.map (Factor.expr chartR72.coord chartR72.affine)) termsR72
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR73 : Chart := ⟨6,false,none,true,false,false⟩

def traceR73 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,0,1,7,8⟩ (orient 2 0 8 false),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .capacity ⟨4,0,1,true⟩,
  .capacity ⟨5,0,1,true⟩]

def factorsR73 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) true,
  .tri (0,4,8) false,
  .tri (0,4,9) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,3,5) true,
  .tri (1,5,8) true,
  .tri (1,6,8) false,
  .tri (1,8,9) false,
  .triOne (0,5,6) 9,
  .triTwo (1,5,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,6,9) false,
  .tri (2,7,8) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,6,9) true,
  .tri (4,8,9) false,
  .ER,
  .chain ![1,2,3,7,0] false (121/250),
  .chain ![4,5,0,1,2] true (837/1000),
  .chain ![4,6,7,0,1] true (69/100),
  .tri (5,7,8) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBL,
  .pairBR,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .quadBoth (1,2,4,6),
  .quadBoth (1,2,5,6),
  .UGHAB]

private def termsR73 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R73.txt"

theorem rowR73_false {z : ℕ → ℝ} (hz : chartR73.Box z)
    (hf : ∀ f ∈ factorsR73, 0 ≤ (f.expr chartR73.coord chartR73.affine).eval (chartR73.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR73.map (Factor.expr chartR73.coord chartR73.affine)) termsR73
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR74 : Chart := ⟨6,false,none,false,false,false⟩

def traceR74 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨3,0,6,7,9⟩ (orient 3 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsR74 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,4,9) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,6,8) true,
  .triOne (0,1,6) 8,
  .triOne (0,5,6) 9,
  .tri (2,3,4) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,4,8) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,9) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .spread (0,1,5,6) 0 5 false false,
  .spread (0,1,5,6) 1 6 true false,
  .triangleCap (0,1,5) (69/100)]

private def termsR74 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R74.txt"

theorem rowR74_false {z : ℕ → ℝ} (hz : chartR74.Box z)
    (hf : ∀ f ∈ factorsR74, 0 ≤ (f.expr chartR74.coord chartR74.affine).eval (chartR74.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR74.map (Factor.expr chartR74.coord chartR74.affine)) termsR74
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR75 : Chart := ⟨6,false,none,true,false,false⟩

def traceR75 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,1,2,8⟩ (orient 7 2 8 false),
  .plucker ⟨7,0,1,3,8⟩ (orient 7 3 8 false),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsR75 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,3,8) true,
  .tri (0,3,9) true,
  .tri (0,4,9) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,4,8) true,
  .tri (1,6,8) true,
  .tri (1,7,8) true,
  .tri (1,8,9) false,
  .triOne (0,1,7) 8,
  .triTwo (0,3,6),
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,6,9) false,
  .tri (2,7,8) true,
  .tri (3,4,5) true,
  .tri (3,6,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,7,9) true,
  .occupiedEar .ABH 8,
  .tri (4,8,9) false,
  .ER,
  .chain ![2,3,4,5,6] false (69/100),
  .chain ![4,5,6,0,1] true (69/100),
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBR,
  .ABCDE,
  .AHGFE,
  .spread (0,2,5,7) 2 7 true false,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,1,5) (69/100)]

private def termsR75 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R75.txt"

theorem rowR75_false {z : ℕ → ℝ} (hz : chartR75.Box z)
    (hf : ∀ f ∈ factorsR75, 0 ≤ (f.expr chartR75.coord chartR75.affine).eval (chartR75.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR75.map (Factor.expr chartR75.coord chartR75.affine)) termsR75
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
