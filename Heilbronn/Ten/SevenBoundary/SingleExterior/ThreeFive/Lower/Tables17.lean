module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 81 through 85. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR81 : Chart := ⟨7,false,none,true,false,false⟩

def traceR81 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 4 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,3,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,2,8⟩ (orient 3 0 8 true),
  .plucker ⟨3,0,2,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 0 8 true),
  .capacity ⟨7,2,6,false⟩]

def factorsR81 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,5,8) false,
  .tri (0,7,9) false,
  .tri (1,2,8) true,
  .tri (1,3,8) false,
  .tri (1,4,8) false,
  .tri (1,5,9) true,
  .tri (1,6,9) true,
  .triOne (1,2,3) 8,
  .triOne (1,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) true,
  .tri (2,5,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .occupiedEar .BCD 8,
  .chain ![0,1,2,6,7] false (121/250),
  .chain ![3,4,0,1,2] true (121/250),
  .chain ![5,7,0,1,4] true (69/100),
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
  .spread (1,2,6,7) 1 6 false false,
  .triangleCap (1,4,5) (69/100),
  .UBR,
  .UCDEF,
  .triangleCap (3,6,7) (69/100)]

private def termsR81 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R81.txt"

theorem rowR81_false {z : ℕ → ℝ} (hz : chartR81.Box z)
    (hf : ∀ f ∈ factorsR81, 0 ≤ (f.expr chartR81.coord chartR81.affine).eval (chartR81.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR81.map (Factor.expr chartR81.coord chartR81.affine)) termsR81
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR82 : Chart := ⟨7,false,none,true,false,false⟩

def traceR82 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 4 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,3,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨3,0,1,2,8⟩ (orient 3 0 8 true),
  .plucker ⟨3,0,2,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 0 8 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 0 9 true),
  .capacity ⟨7,2,6,false⟩]

def factorsR82 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (1,2,8) true,
  .tri (1,3,8) false,
  .tri (1,6,8) false,
  .tri (1,6,9) false,
  .triOne (1,2,3) 8,
  .triTwo (1,2,6),
  .triOne (2,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,6,8) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,5,9) true,
  .tri (3,7,8) true,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .chain ![0,1,2,5,6] false (93/125),
  .chain ![2,3,4,5,6] false (69/100),
  .chain ![7,1,2,4,6] true (93/125),
  .chain ![7,3,4,5,6] false (69/100),
  .tri (5,6,7) true,
  .tri (5,6,9) true,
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
  .BCDEF,
  .DEFGH,
  .quadBoth (1,2,4,6),
  .triangleCap (1,4,5) (69/100),
  .UBR]

private def termsR82 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R82.txt"

theorem rowR82_false {z : ℕ → ℝ} (hz : chartR82.Box z)
    (hf : ∀ f ∈ factorsR82, 0 ≤ (f.expr chartR82.coord chartR82.affine).eval (chartR82.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR82.map (Factor.expr chartR82.coord chartR82.affine)) termsR82
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR83 : Chart := ⟨7,false,none,false,false,false⟩

def traceR83 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,4,5,8⟩ (orient 1 4 8 true),
  .plucker ⟨1,0,5,8,9⟩ (orient 1 5 9 true),
  .capacity ⟨5,0,1,true⟩,
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR83 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,5,8) true,
  .tri (1,6,8) false,
  .tri (1,7,8) false,
  .tri (1,8,9) true,
  .triOne (0,1,5) 8,
  .triOne (1,2,7) 8,
  .triTwo (1,5,7),
  .tri (2,3,4) true,
  .tri (2,4,5) true,
  .tri (2,4,6) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,8,9) false,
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
  .ABCDE,
  .BCDEF,
  .quadBoth (1,2,6,7),
  .quadBoth (1,4,5,7)]

private def termsR83 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R83.txt"

theorem rowR83_false {z : ℕ → ℝ} (hz : chartR83.Box z)
    (hf : ∀ f ∈ factorsR83, 0 ≤ (f.expr chartR83.coord chartR83.affine).eval (chartR83.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR83.map (Factor.expr chartR83.coord chartR83.affine)) termsR83
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR84 : Chart := ⟨7,false,none,true,false,false⟩

def traceR84 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 false),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 0 9 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR84 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,5,8) false,
  .tri (1,5,9) true,
  .tri (1,6,9) false,
  .tri (1,7,8) false,
  .tri (1,8,9) true,
  .triOne (0,5,6) 9,
  .triOne (0,5,7) 9,
  .triTwo (1,2,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,6) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .chain ![3,7,0,1,2] false (69/100),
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
  .AHGFE]

private def termsR84 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R84.txt"

theorem rowR84_false {z : ℕ → ℝ} (hz : chartR84.Box z)
    (hf : ∀ f ∈ factorsR84, 0 ≤ (f.expr chartR84.coord chartR84.affine).eval (chartR84.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR84.map (Factor.expr chartR84.coord chartR84.affine)) termsR84
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR85 : Chart := ⟨7,false,none,true,false,false⟩

def traceR85 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR85 : List Factor := [
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,6,9) false,
  .tri (1,8,9) true,
  .triTwo (1,2,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,8) true,
  .tri (3,5,6) true,
  .tri (4,5,6) true,
  .EL,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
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
  .HABCD,
  .triangleCap (0,4,5) (69/100)]

private def termsR85 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R85.txt"

theorem rowR85_false {z : ℕ → ℝ} (hz : chartR85.Box z)
    (hf : ∀ f ∈ factorsR85, 0 ≤ (f.expr chartR85.coord chartR85.affine).eval (chartR85.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR85.map (Factor.expr chartR85.coord chartR85.affine)) termsR85
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
