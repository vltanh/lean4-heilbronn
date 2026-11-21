module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 61 through 65. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR61 : Chart := ⟨4,false,none,true,false,false⟩

def traceR61 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 6 9 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,2,3,9⟩ (orient 5 2 9 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsR61 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,4,9) false,
  .tri (2,3,4) true,
  .triOne (3,4,5) 9,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .tri (2,4,9) true,
  .tri (3,4,9) true,
  .tri (3,5,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,6,9) true,
  .tri (4,7,8) false,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .affine 0,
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
  .pairBL,
  .ABCDE,
  .AHGFE]

private def termsR61 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R61.txt"

theorem rowR61_false {z : ℕ → ℝ} (hz : chartR61.Box z)
    (hf : ∀ f ∈ factorsR61, 0 ≤ (f.expr chartR61.coord chartR61.affine).eval (chartR61.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR61.map (Factor.expr chartR61.coord chartR61.affine)) termsR61
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR62 : Chart := ⟨4,false,none,false,false,false⟩

def traceR62 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .capacity ⟨3,6,7,true⟩,
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsR62 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,7) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .triOne (3,6,7) 8,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,4,9) true,
  .tri (2,5,9) true,
  .tri (2,7,9) false,
  .tri (3,5,9) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .EL,
  .tri (4,8,9) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
  .tri (5,8,9) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .spread (3,4,6,7) 4 7 false false,
  .UBR,
  .UEFGH]

private def termsR62 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R62.txt"

theorem rowR62_false {z : ℕ → ℝ} (hz : chartR62.Box z)
    (hf : ∀ f ∈ factorsR62, 0 ≤ (f.expr chartR62.coord chartR62.affine).eval (chartR62.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR62.map (Factor.expr chartR62.coord chartR62.affine)) termsR62
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR63 : Chart := ⟨4,false,none,false,false,false⟩

def traceR63 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨6,0,1,3,8⟩ (orient 6 0 8 true),
  .capacity ⟨3,6,7,true⟩,
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsR63 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,9) true,
  .tri (1,6,8) false,
  .tri (1,8,9) false,
  .triTwo (1,4,6),
  .tri (2,3,4) true,
  .triOne (3,4,6) 9,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,8) false,
  .tri (4,8,9) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .BCDEF,
  .quadBoth (1,3,5,6),
  .quadBoth (1,4,5,6)]

private def termsR63 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R63.txt"

theorem rowR63_false {z : ℕ → ℝ} (hz : chartR63.Box z)
    (hf : ∀ f ∈ factorsR63, 0 ≤ (f.expr chartR63.coord chartR63.affine).eval (chartR63.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR63.map (Factor.expr chartR63.coord chartR63.affine)) termsR63
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR64 : Chart := ⟨4,false,none,false,false,false⟩

def traceR64 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,5,6,8⟩ (orient 1 5 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨6,1,2,3,8⟩ (orient 6 2 8 false),
  .capacity ⟨2,6,7,true⟩,
  .capacity ⟨3,6,7,true⟩]

def factorsR64 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,9) false,
  .tri (0,5,6) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,9) true,
  .tri (1,6,8) true,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .triTwo (3,5,7),
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,5,9) true,
  .tri (2,6,8) true,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
  .ER,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .BCDEF,
  .DEFGH,
  .quadBoth (3,5,6,7),
  .spread (1,4,6,7) 1 6 true false,
  .spread (3,4,6,7) 3 6 true false,
  .spread (3,4,6,7) 4 7 false false,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (2,6,7) (69/100),
  .triangleCap (3,6,7) (69/100),
  .UGHAB]

private def termsR64 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R64.txt"

theorem rowR64_false {z : ℕ → ℝ} (hz : chartR64.Box z)
    (hf : ∀ f ∈ factorsR64, 0 ≤ (f.expr chartR64.coord chartR64.affine).eval (chartR64.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR64.map (Factor.expr chartR64.coord chartR64.affine)) termsR64
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR65 : Chart := ⟨4,false,none,false,false,false⟩

def traceR65 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,5,6,8⟩ (orient 1 5 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨6,1,2,3,8⟩ (orient 6 2 8 false),
  .capacity ⟨3,6,7,true⟩]

def factorsR65 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,5,8) true,
  .tri (1,6,8) true,
  .tri (1,7,8) false,
  .tri (1,7,9) false,
  .triOne (2,3,5) 9,
  .triOne (3,5,6) 9,
  .triTwo (3,5,7),
  .tri (2,3,9) true,
  .triOne (4,6,7) 8,
  .tri (2,4,9) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) true,
  .tri (2,8,9) false,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,7,8) false,
  .EL,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
  .tri (5,7,9) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .HABCD,
  .quadBoth (0,3,5,7),
  .quadBoth (3,5,6,7),
  .spread (2,4,5,7) 2 5 true false,
  .spread (2,4,5,7) 4 7 false false,
  .spread (2,4,6,7) 2 6 true false,
  .spread (3,4,6,7) 3 6 true false,
  .spread (3,4,6,7) 4 7 false false]

private def termsR65 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R65.txt"

theorem rowR65_false {z : ℕ → ℝ} (hz : chartR65.Box z)
    (hf : ∀ f ∈ factorsR65, 0 ≤ (f.expr chartR65.coord chartR65.affine).eval (chartR65.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR65.map (Factor.expr chartR65.coord chartR65.affine)) termsR65
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
