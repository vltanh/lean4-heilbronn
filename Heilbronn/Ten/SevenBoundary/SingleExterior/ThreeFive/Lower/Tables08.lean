module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 36 through 40. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR36 : Chart := ⟨2,false,none,true,false,false⟩

def traceR36 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 4 9 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 0 9 true),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true)]

def factorsR36 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,6,7) true,
  .tri (1,2,9) true,
  .tri (1,3,9) false,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (1,2,3) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .occupiedEar .BCD 9,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) false,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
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
  .spread (1,2,4,5) 2 5 false false,
  .triangleCap (2,3,7) (69/100)]

private def termsR36 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R36.txt"

theorem rowR36_false {z : ℕ → ℝ} (hz : chartR36.Box z)
    (hf : ∀ f ∈ factorsR36, 0 ≤ (f.expr chartR36.coord chartR36.affine).eval (chartR36.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR36.map (Factor.expr chartR36.coord chartR36.affine)) termsR36
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR37 : Chart := ⟨2,false,none,true,false,false⟩

def traceR37 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 4 9 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 0 9 true),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨3,7,2,false⟩]

def factorsR37 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,6,8) false,
  .tri (1,2,9) true,
  .tri (1,3,9) false,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (1,2,3) 9,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .EL,
  .tri (4,8,9) true,
  .occupiedEar .BCD 9,
  .chain ![4,5,6,7,1] false (69/100),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBL,
  .AHGFE,
  .DEFGH,
  .spread (1,2,4,5) 2 5 false false,
  .UBR]

private def termsR37 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R37.txt"

theorem rowR37_false {z : ℕ → ℝ} (hz : chartR37.Box z)
    (hf : ∀ f ∈ factorsR37, 0 ≤ (f.expr chartR37.coord chartR37.affine).eval (chartR37.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR37.map (Factor.expr chartR37.coord chartR37.affine)) termsR37
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR38 : Chart := ⟨2,false,none,false,false,false⟩

def traceR38 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨7,0,2,3,9⟩ (orient 7 3 9 false),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsR38 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE]

private def termsR38 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R38.txt"

theorem rowR38_false {z : ℕ → ℝ} (hz : chartR38.Box z)
    (hf : ∀ f ∈ factorsR38, 0 ≤ (f.expr chartR38.coord chartR38.affine).eval (chartR38.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR38.map (Factor.expr chartR38.coord chartR38.affine)) termsR38
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR39 : Chart := ⟨2,false,none,true,false,false⟩

def traceR39 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsR39 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (2,3,5) 8,
  .triTwo (2,4,7),
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,7,8) true,
  .EL,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,8,9) false,
  .tri (6,8,9) false,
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
  .pairBL,
  .AHGFE,
  .HABCD,
  .triangleCap (1,4,5) (69/100)]

private def termsR39 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R39.txt"

theorem rowR39_false {z : ℕ → ℝ} (hz : chartR39.Box z)
    (hf : ∀ f ∈ factorsR39, 0 ≤ (f.expr chartR39.coord chartR39.affine).eval (chartR39.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR39.map (Factor.expr chartR39.coord chartR39.affine)) termsR39
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR40 : Chart := ⟨2,false,none,true,false,false⟩

def traceR40 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,5,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsR40 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triTwo (2,4,7),
  .tri (2,3,4) true,
  .triOne (3,4,5) 8,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,4,9) true,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (3,5,8) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) false,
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
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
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
  .SUP]

private def termsR40 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R40.txt"

theorem rowR40_false {z : ℕ → ℝ} (hz : chartR40.Box z)
    (hf : ∀ f ∈ factorsR40, 0 ≤ (f.expr chartR40.coord chartR40.affine).eval (chartR40.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR40.map (Factor.expr chartR40.coord chartR40.affine)) termsR40
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
