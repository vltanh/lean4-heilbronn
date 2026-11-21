module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 46 through 50. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR46 : Chart := ⟨3,false,none,false,false,false⟩

def traceR46 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false)]

def factorsR46 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (1,5,8) true,
  .tri (1,6,7) true,
  .tri (1,7,8) false,
  .triOne (2,3,6) 9,
  .triTwo (2,5,6),
  .tri (2,3,4) true,
  .triOne (3,5,7) 8,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .tri (2,5,8) true,
  .tri (2,5,9) true,
  .tri (2,6,8) false,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .DEFGH,
  .UBR]

private def termsR46 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R46.txt"

theorem rowR46_false {z : ℕ → ℝ} (hz : chartR46.Box z)
    (hf : ∀ f ∈ factorsR46, 0 ≤ (f.expr chartR46.coord chartR46.affine).eval (chartR46.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR46.map (Factor.expr chartR46.coord chartR46.affine)) termsR46
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR47 : Chart := ⟨3,false,none,false,false,false⟩

def traceR47 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 7 8 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨6,0,3,4,8⟩ (orient 6 3 8 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true)]

def factorsR47 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,5,6) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,5,8) true,
  .triOne (2,3,5) 9,
  .triOne (2,3,6) 9,
  .triOne (2,5,6) 8,
  .tri (2,3,4) true,
  .triOne (3,5,6) 8,
  .tri (2,3,9) true,
  .triOne (4,5,6) 8,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .tri (4,6,8) false,
  .tri (4,7,8) false,
  .EL,
  .EP,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .BCDEF,
  .DEFGH,
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .SUP]

private def termsR47 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R47.txt"

theorem rowR47_false {z : ℕ → ℝ} (hz : chartR47.Box z)
    (hf : ∀ f ∈ factorsR47, 0 ≤ (f.expr chartR47.coord chartR47.affine).eval (chartR47.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR47.map (Factor.expr chartR47.coord chartR47.affine)) termsR47
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR48 : Chart := ⟨3,false,none,false,false,false⟩

def traceR48 : List ArcStep := [
  .plucker ⟨0,1,4,5,8⟩ (orient 0 4 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false)]

def factorsR48 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,4,8) true,
  .tri (0,5,8) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (1,5,8) true,
  .triOne (2,3,5) 9,
  .triOne (2,3,6) 9,
  .triOne (2,4,6) 8,
  .triOne (3,5,6) 8,
  .tri (2,3,9) true,
  .tri (2,5,9) false,
  .tri (2,6,7) true,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,7) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,7,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,7,8) true,
  .tri (5,7,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .quadBoth (2,3,5,6),
  .spread (2,3,5,6) 2 5 true false,
  .UBR,
  .UCDEF,
  .triangleCap (2,3,7) (69/100)]

private def termsR48 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R48.txt"

theorem rowR48_false {z : ℕ → ℝ} (hz : chartR48.Box z)
    (hf : ∀ f ∈ factorsR48, 0 ≤ (f.expr chartR48.coord chartR48.affine).eval (chartR48.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR48.map (Factor.expr chartR48.coord chartR48.affine)) termsR48
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR49 : Chart := ⟨3,false,none,false,false,false⟩

def traceR49 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false)]

def factorsR49 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,3,9) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,5,8) true,
  .triTwo (0,3,5),
  .triOne (2,3,5) 9,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .tri (4,6,8) true,
  .tri (4,7,8) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .spread (2,3,5,6) 2 5 true false]

private def termsR49 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R49.txt"

theorem rowR49_false {z : ℕ → ℝ} (hz : chartR49.Box z)
    (hf : ∀ f ∈ factorsR49, 0 ≤ (f.expr chartR49.coord chartR49.affine).eval (chartR49.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR49.map (Factor.expr chartR49.coord chartR49.affine)) termsR49
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR50 : Chart := ⟨3,false,none,false,false,false⟩

def traceR50 : List ArcStep := [
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,3,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩,
  .capacity ⟨3,7,2,false⟩]

def factorsR50 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) false,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,8) true,
  .tri (1,2,9) true,
  .tri (1,5,8) true,
  .tri (1,6,9) false,
  .triOne (2,3,5) 9,
  .tri (2,3,4) true,
  .triOne (3,4,6) 8,
  .triOne (3,4,7) 8,
  .triOne (3,5,6) 8,
  .triOne (3,5,7) 8,
  .tri (2,3,9) true,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,5,9) true,
  .tri (3,6,8) false,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) true,
  .ER,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .spread (0,2,3,5) 0 3 true false,
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (2,3,7) (69/100)]

private def termsR50 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R50.txt"

theorem rowR50_false {z : ℕ → ℝ} (hz : chartR50.Box z)
    (hf : ∀ f ∈ factorsR50, 0 ≤ (f.expr chartR50.coord chartR50.affine).eval (chartR50.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR50.map (Factor.expr chartR50.coord chartR50.affine)) termsR50
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
