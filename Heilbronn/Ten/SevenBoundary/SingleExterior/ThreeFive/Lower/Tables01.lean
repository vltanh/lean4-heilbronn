module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 1 through 5. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR1 : Chart := ⟨0,false,(some false),false,false,false⟩

def traceR1 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 4 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 5 9 true),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 false),
  .plucker ⟨6,0,1,3,9⟩ (orient 6 1 9 false),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 false),
  .capacity ⟨7,2,3,true⟩]

def factorsR1 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,4,9) true,
  .tri (0,6,9) true,
  .tri (0,7,9) false,
  .tri (1,2,8) true,
  .tri (1,4,5) true,
  .tri (1,4,6) true,
  .tri (1,8,9) true,
  .triOne (2,3,7) 8,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .tri (2,3,8) true,
  .tri (2,5,7) true,
  .tri (2,6,9) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,6,8) true,
  .tri (3,7,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .tri (4,7,9) true,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,8) true,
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
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .UABCD]

private def termsR1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R1.txt"

theorem rowR1_false {z : ℕ → ℝ} (hz : chartR1.Box z)
    (hf : ∀ f ∈ factorsR1, 0 ≤ (f.expr chartR1.coord chartR1.affine).eval (chartR1.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR1.map (Factor.expr chartR1.coord chartR1.affine)) termsR1
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR2 : Chart := ⟨0,false,none,true,false,false⟩

def traceR2 : List ArcStep := [
  .plucker ⟨0,1,4,5,9⟩ (orient 0 5 9 false),
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .capacity ⟨1,4,0,false⟩,
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsR2 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,3,9) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,4,8) false,
  .tri (1,5,8) false,
  .tri (1,8,9) true,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (5,6,7) true,
  .tri (7,8,9) false,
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
  .pairBR,
  .AHGFE,
  .quadBoth (0,1,3,4),
  .quadBoth (0,2,3,7),
  .triangleCap (0,1,4) (69/100)]

private def termsR2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R2.txt"

theorem rowR2_false {z : ℕ → ℝ} (hz : chartR2.Box z)
    (hf : ∀ f ∈ factorsR2, 0 ≤ (f.expr chartR2.coord chartR2.affine).eval (chartR2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR2.map (Factor.expr chartR2.coord chartR2.affine)) termsR2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR3 : Chart := ⟨0,false,none,true,false,false⟩

def traceR3 : List ArcStep := [
  .plucker ⟨0,1,4,5,9⟩ (orient 0 5 9 false),
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 4 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,3,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨1,0,3,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,2,8⟩ (orient 3 0 8 true),
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsR3 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,3,9) true,
  .tri (0,4,9) false,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,8) true,
  .tri (1,3,8) false,
  .tri (1,4,9) true,
  .triOne (0,1,4) 9,
  .triOne (1,2,3) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,5) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,6,7) true,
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
  .UBR,
  .triangleCap (2,3,7) (69/100)]

private def termsR3 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R3.txt"

theorem rowR3_false {z : ℕ → ℝ} (hz : chartR3.Box z)
    (hf : ∀ f ∈ factorsR3, 0 ≤ (f.expr chartR3.coord chartR3.affine).eval (chartR3.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR3.map (Factor.expr chartR3.coord chartR3.affine)) termsR3
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR4 : Chart := ⟨0,false,none,true,false,false⟩

def traceR4 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨4,1,2,3,8⟩ (orient 4 2 8 false),
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsR4 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,3,8) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) true,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,8,9) true,
  .triTwo (0,3,7),
  .tri (2,3,4) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .triangleCap (0,6,7) (121/250),
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .chain ![0,1,2,4,5] false (69/100),
  .chain ![3,4,5,6,7] true (69/100),
  .chain ![3,5,6,7,2] true (69/100),
  .chain ![4,5,6,7,0] false (69/100),
  .chain ![5,0,1,2,4] true (93/125),
  .tri (5,6,7) true,
  .tri (5,6,9) true,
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
  .ABCDE,
  .AHGFE,
  .DEFGH,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (2,3,7) (69/100)]

private def termsR4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R4.txt"

theorem rowR4_false {z : ℕ → ℝ} (hz : chartR4.Box z)
    (hf : ∀ f ∈ factorsR4, 0 ≤ (f.expr chartR4.coord chartR4.affine).eval (chartR4.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR4.map (Factor.expr chartR4.coord chartR4.affine)) termsR4
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR5 : Chart := ⟨0,false,none,true,false,false⟩

def traceR5 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨1,0,4,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,2,8⟩ (orient 3 1 8 false),
  .plucker ⟨4,0,1,3,8⟩ (orient 4 0 8 true),
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsR5 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,8) true,
  .tri (0,4,9) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,4,8) false,
  .triTwo (0,3,7),
  .triOne (2,3,7) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,6,8) true,
  .tri (3,7,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .EP,
  .chain ![0,1,2,5,6] false (93/125),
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
  .ABCDE,
  .triangleCap (1,4,5) (69/100),
  .triangleCap (3,6,7) (69/100)]

private def termsR5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R5.txt"

theorem rowR5_false {z : ℕ → ℝ} (hz : chartR5.Box z)
    (hf : ∀ f ∈ factorsR5, 0 ≤ (f.expr chartR5.coord chartR5.affine).eval (chartR5.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR5.map (Factor.expr chartR5.coord chartR5.affine)) termsR5
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
