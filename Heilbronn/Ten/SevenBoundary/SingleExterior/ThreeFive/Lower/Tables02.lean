module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 6 through 10. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR6 : Chart := ⟨0,false,none,false,false,false⟩

def traceR6 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,7,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 6 9 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .plucker ⟨7,0,1,2,9⟩ (orient 7 2 9 false)]

def factorsR6 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,3,9) true,
  .tri (0,4,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,7,9) true,
  .triOne (0,1,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) false,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .occupiedEar .ABH 9,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
  .tri (6,7,9) true,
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
  .triangleCap (2,3,7) (69/100)]

private def termsR6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R6.txt"

theorem rowR6_false {z : ℕ → ℝ} (hz : chartR6.Box z)
    (hf : ∀ f ∈ factorsR6, 0 ≤ (f.expr chartR6.coord chartR6.affine).eval (chartR6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR6.map (Factor.expr chartR6.coord chartR6.affine)) termsR6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR7 : Chart := ⟨0,false,none,false,false,false⟩

def traceR7 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 false),
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsR7 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,2,9) true,
  .tri (0,3,8) false,
  .tri (0,3,9) true,
  .tri (0,4,9) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,6,9) false,
  .tri (1,7,9) false,
  .triOne (0,2,3) 8,
  .triOne (0,2,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,6,7) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (5,6,7) true,
  .tri (6,7,9) true,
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
  .spread (0,2,3,7) 0 3 false false,
  .triangleCap (2,3,7) (69/100)]

private def termsR7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R7.txt"

theorem rowR7_false {z : ℕ → ℝ} (hz : chartR7.Box z)
    (hf : ∀ f ∈ factorsR7, 0 ≤ (f.expr chartR7.coord chartR7.affine).eval (chartR7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR7.map (Factor.expr chartR7.coord chartR7.affine)) termsR7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR8 : Chart := ⟨0,false,none,false,false,false⟩

def traceR8 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsR8 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,6,9) false,
  .tri (1,7,9) false,
  .triTwo (0,2,5),
  .triOne (1,2,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (4,5,6) true,
  .EP,
  .tri (5,6,7) true,
  .tri (6,7,9) true,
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
  .triangleCap (2,3,7) (69/100)]

private def termsR8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R8.txt"

theorem rowR8_false {z : ℕ → ℝ} (hz : chartR8.Box z)
    (hf : ∀ f ∈ factorsR8, 0 ≤ (f.expr chartR8.coord chartR8.affine).eval (chartR8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR8.map (Factor.expr chartR8.coord chartR8.affine)) termsR8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR9 : Chart := ⟨0,false,none,false,false,false⟩

def traceR9 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .capacity ⟨6,2,3,true⟩,
  .capacity ⟨7,2,3,true⟩]

def factorsR9 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,6,9) false,
  .tri (1,7,9) false,
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,7,9) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .triangleCap (2,3,7) (69/100)]

private def termsR9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R9.txt"

theorem rowR9_false {z : ℕ → ℝ} (hz : chartR9.Box z)
    (hf : ∀ f ∈ factorsR9, 0 ≤ (f.expr chartR9.coord chartR9.affine).eval (chartR9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR9.map (Factor.expr chartR9.coord chartR9.affine)) termsR9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR10 : Chart := ⟨0,false,none,false,false,false⟩

def traceR10 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨7,2,3,true⟩]

def factorsR10 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,8) true,
  .tri (1,6,9) true,
  .tri (1,7,9) false,
  .triOne (0,1,6) 9,
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) false,
  .tri (2,6,8) false,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .EL,
  .EP,
  .tri (5,6,7) true,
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
  .DEFGH,
  .spread (0,2,3,6) 2 6 false false,
  .spread (0,2,3,7) 0 3 false false,
  .spread (0,2,3,7) 2 7 false false,
  .triangleCap (2,3,7) (69/100)]

private def termsR10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R10.txt"

theorem rowR10_false {z : ℕ → ℝ} (hz : chartR10.Box z)
    (hf : ∀ f ∈ factorsR10, 0 ≤ (f.expr chartR10.coord chartR10.affine).eval (chartR10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR10.map (Factor.expr chartR10.coord chartR10.affine)) termsR10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
