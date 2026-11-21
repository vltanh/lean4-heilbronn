module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 21 through 25. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR21 : Chart := ⟨1,false,none,true,false,false⟩

def traceR21 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,1,4,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,1,6,9⟩ (orient 2 6 9 true),
  .plucker ⟨2,0,1,7,9⟩ (orient 2 7 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨6,0,2,3,8⟩ (orient 6 2 8 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsR21 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) false,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,2) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (3,6,8) false,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,7,9) true,
  .occupiedEar .ABC 9,
  .tri (4,8,9) false,
  .EP,
  .chain ![4,6,7,0,1] true (69/100),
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
  .DEFGH,
  .spread (0,1,2,4) 0 2 true false]

private def termsR21 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R21.txt"

theorem rowR21_false {z : ℕ → ℝ} (hz : chartR21.Box z)
    (hf : ∀ f ∈ factorsR21, 0 ≤ (f.expr chartR21.coord chartR21.affine).eval (chartR21.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR21.map (Factor.expr chartR21.coord chartR21.affine)) termsR21
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR22 : Chart := ⟨1,false,none,false,false,false⟩

def traceR22 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsR22 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,6,9) false,
  .tri (1,8,9) true,
  .triTwo (1,3,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (3,4,8) true,
  .tri (3,6,8) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .EL,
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
  .HABCD,
  .spread (0,1,3,4) 0 3 true false]

private def termsR22 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R22.txt"

theorem rowR22_false {z : ℕ → ℝ} (hz : chartR22.Box z)
    (hf : ∀ f ∈ factorsR22, 0 ≤ (f.expr chartR22.coord chartR22.affine).eval (chartR22.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR22.map (Factor.expr chartR22.coord chartR22.affine)) termsR22
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR23 : Chart := ⟨1,false,none,true,false,false⟩

def traceR23 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨1,4,0,false⟩,
  .capacity ⟨1,5,0,false⟩]

def factorsR23 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,5,8) false,
  .tri (1,5,9) true,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,3) 9,
  .triOne (0,2,3) 9,
  .triOne (1,3,4) 8,
  .triOne (1,3,6) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,9) true,
  .tri (2,5,8) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,6,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,8,9) false,
  .EP,
  .chain ![5,6,0,3,4] false (157/250),
  .chain ![7,1,2,5,6] true (121/250),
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
  .pairBL,
  .ABCDE,
  .AHGFE,
  .DEFGH,
  .quadBoth (0,1,3,6),
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,6) 1 6 false false,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,1,5) (69/100)]

private def termsR23 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R23.txt"

theorem rowR23_false {z : ℕ → ℝ} (hz : chartR23.Box z)
    (hf : ∀ f ∈ factorsR23, 0 ≤ (f.expr chartR23.coord chartR23.affine).eval (chartR23.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR23.map (Factor.expr chartR23.coord chartR23.affine)) termsR23
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR24 : Chart := ⟨1,false,none,true,false,false⟩

def traceR24 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,1,4,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,1,6,9⟩ (orient 2 6 9 true),
  .plucker ⟨2,0,1,7,9⟩ (orient 2 7 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,0,false⟩,
  .capacity ⟨1,5,0,false⟩]

def factorsR24 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) false,
  .tri (0,3,8) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,4,5) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,2) 9,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,6,8) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,6,9) true,
  .occupiedEar .ABC 9,
  .tri (4,8,9) false,
  .EP,
  .chain ![0,1,2,5,7] true (822649/1000000),
  .chain ![2,3,4,0,1] true (121/250),
  .chain ![3,5,6,7,2] true (69/100),
  .chain ![4,5,6,0,1] true (69/100),
  .chain ![7,0,1,4,6] true (93/125),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBL,
  .BCDEF,
  .spread (0,1,2,5) 0 2 true false,
  .spread (0,1,3,6) 0 3 true false,
  .spread (0,1,3,6) 1 6 false false,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,1,5) (69/100),
  .UBR]

private def termsR24 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R24.txt"

theorem rowR24_false {z : ℕ → ℝ} (hz : chartR24.Box z)
    (hf : ∀ f ∈ factorsR24, 0 ≤ (f.expr chartR24.coord chartR24.affine).eval (chartR24.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR24.map (Factor.expr chartR24.coord chartR24.affine)) termsR24
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR25 : Chart := ⟨1,false,none,false,false,false⟩

def traceR25 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨1,4,0,false⟩]

def factorsR25 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) false,
  .tri (1,5,9) true,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (2,3,5) 8,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,8,9) false,
  .EP,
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
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,4) 1 4 false false,
  .spread (0,1,3,5) 1 5 false false]

private def termsR25 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R25.txt"

theorem rowR25_false {z : ℕ → ℝ} (hz : chartR25.Box z)
    (hf : ∀ f ∈ factorsR25, 0 ≤ (f.expr chartR25.coord chartR25.affine).eval (chartR25.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR25.map (Factor.expr chartR25.coord chartR25.affine)) termsR25
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
