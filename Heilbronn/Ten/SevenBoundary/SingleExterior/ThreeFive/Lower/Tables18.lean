module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 86 through 90. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR86 : Chart := ⟨7,false,none,false,false,false⟩

def traceR86 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 3 8 false),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,2,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,2,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨2,0,1,7,8⟩ (orient 2 7 8 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true)]

def factorsR86 : List Factor := [
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,3) true,
  .tri (0,2,5) true,
  .tri (0,2,8) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .triOne (0,1,2) 8,
  .triOne (1,5,7) 9,
  .triOne (2,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,9) false,
  .tri (3,4,5) true,
  .tri (4,5,6) true,
  .tri (4,6,9) true,
  .occupiedEar .ABC 8,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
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
  .HABCD,
  .spread (1,2,6,7) 2 7 true false]

private def termsR86 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R86.txt"

theorem rowR86_false {z : ℕ → ℝ} (hz : chartR86.Box z)
    (hf : ∀ f ∈ factorsR86, 0 ≤ (f.expr chartR86.coord chartR86.affine).eval (chartR86.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR86.map (Factor.expr chartR86.coord chartR86.affine)) termsR86
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR87 : Chart := ⟨7,false,none,false,false,false⟩

def traceR87 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 0 8 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR87 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,3,8) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,4,8) false,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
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
  .quadBoth (1,2,5,7),
  .spread (1,2,6,7) 1 6 false false,
  .spread (1,2,6,7) 2 7 true false,
  .triangleCap (1,4,5) (69/100),
  .triangleCap (3,6,7) (69/100)]

private def termsR87 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R87.txt"

theorem rowR87_false {z : ℕ → ℝ} (hz : chartR87.Box z)
    (hf : ∀ f ∈ factorsR87, 0 ≤ (f.expr chartR87.coord chartR87.affine).eval (chartR87.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR87.map (Factor.expr chartR87.coord chartR87.affine)) termsR87
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR88 : Chart := ⟨7,false,none,false,false,false⟩

def traceR88 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR88 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,3,8) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,4,8) true,
  .tri (1,5,8) false,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (1,4,5) 8,
  .triTwo (1,4,7),
  .tri (2,3,4) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,6,8) true,
  .tri (4,5,6) true,
  .tri (4,7,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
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
  .spread (1,2,6,7) 2 7 true false]

private def termsR88 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R88.txt"

theorem rowR88_false {z : ℕ → ℝ} (hz : chartR88.Box z)
    (hf : ∀ f ∈ factorsR88, 0 ≤ (f.expr chartR88.coord chartR88.affine).eval (chartR88.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR88.map (Factor.expr chartR88.coord chartR88.affine)) termsR88
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR89 : Chart := ⟨7,false,none,false,false,false⟩

def traceR89 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨7,2,6,false⟩,
  .capacity ⟨7,3,6,false⟩]

def factorsR89 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,6) true,
  .tri (0,2,8) true,
  .tri (0,3,5) true,
  .tri (0,3,8) true,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,5,8) false,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,7,8) false,
  .tri (1,8,9) true,
  .tri (2,3,4) true,
  .tri (2,3,7) true,
  .triOne (4,6,7) 9,
  .tri (2,4,7) true,
  .tri (2,6,8) true,
  .tri (2,7,8) true,
  .tri (2,8,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,9) true,
  .tri (4,7,8) true,
  .tri (4,7,9) false,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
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
  .HABCD,
  .quadBoth (1,2,5,7),
  .quadBoth (1,2,6,7),
  .spread (1,3,5,7) 3 7 true false,
  .spread (1,4,5,7) 4 7 true false,
  .spread (1,4,6,7) 4 7 true false,
  .triangleCap (3,6,7) (69/100)]

private def termsR89 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R89.txt"

theorem rowR89_false {z : ℕ → ℝ} (hz : chartR89.Box z)
    (hf : ∀ f ∈ factorsR89, 0 ≤ (f.expr chartR89.coord chartR89.affine).eval (chartR89.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR89.map (Factor.expr chartR89.coord chartR89.affine)) termsR89
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR90 : Chart := ⟨7,false,none,false,false,false⟩

def traceR90 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨7,2,6,false⟩]

def factorsR90 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (0,6,8) false,
  .tri (0,7,9) false,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,5,8) false,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,7,8) false,
  .triOne (0,1,3) 8,
  .triOne (0,2,3) 8,
  .triOne (0,2,7) 8,
  .triOne (1,5,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .triOne (4,5,7) 9,
  .triOne (4,6,7) 9,
  .tri (2,4,8) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (3,5,6) true,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,7,9) false,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .DEFGH,
  .spread (1,2,5,7) 1 5 false false,
  .spread (1,2,5,7) 2 7 true false,
  .spread (1,2,6,7) 2 7 true false,
  .spread (1,3,6,7) 3 7 true false,
  .triangleCap (1,4,5) (69/100),
  .triangleCap (2,3,6) (69/100),
  .triangleCap (2,6,7) (69/100)]

private def termsR90 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R90.txt"

theorem rowR90_false {z : ℕ → ℝ} (hz : chartR90.Box z)
    (hf : ∀ f ∈ factorsR90, 0 ≤ (f.expr chartR90.coord chartR90.affine).eval (chartR90.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR90.map (Factor.expr chartR90.coord chartR90.affine)) termsR90
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
