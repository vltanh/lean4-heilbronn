module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 11 through 15. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR11 : Chart := ⟨0,false,none,false,false,false⟩

def traceR11 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 9 true),
  .capacity ⟨7,2,6,true⟩]

def factorsR11 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,4) true,
  .tri (1,5,7) true,
  .tri (1,6,9) true,
  .tri (1,7,8) false,
  .tri (1,7,9) false,
  .tri (1,8,9) true,
  .triOne (0,1,6) 9,
  .triOne (0,2,3) 8,
  .triTwo (0,2,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,9) true,
  .tri (2,6,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,6) true,
  .tri (3,6,8) true,
  .tri (4,5,6) true,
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
  .quadBoth (0,2,6,7),
  .spread (0,2,3,7) 0 3 false false,
  .spread (1,2,6,7) 1 6 false false,
  .triangleCap (0,4,5) (69/100),
  .triangleCap (2,3,6) (69/100),
  .triangleCap (2,3,7) (69/100)]

private def termsR11 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R11.txt"

theorem rowR11_false {z : ℕ → ℝ} (hz : chartR11.Box z)
    (hf : ∀ f ∈ factorsR11, 0 ≤ (f.expr chartR11.coord chartR11.affine).eval (chartR11.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR11.map (Factor.expr chartR11.coord chartR11.affine)) termsR11
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR12 : Chart := ⟨0,false,none,true,false,false⟩

def traceR12 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨7,2,3,true⟩]

def factorsR12 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,5) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,9) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,6,9) true,
  .tri (1,7,9) false,
  .triOne (0,1,6) 9,
  .triOne (1,2,7) 9,
  .triOne (1,6,7) 9,
  .triOne (2,3,6) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (2,6,8) false,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,6,8) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .chain ![0,1,2,6,7] false (121/250),
  .chain ![1,2,3,4,0] true (69/100),
  .chain ![5,6,0,2,4] false (157/250),
  .chain ![6,7,0,1,2] false (69/100),
  .chain ![6,7,0,3,4] false (93/125),
  .chain ![6,7,0,3,5] false (121/250),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .spread (0,2,3,7) 2 7 false false,
  .spread (0,2,5,6) 0 5 false false,
  .spread (0,2,5,6) 2 6 false false,
  .spread (0,2,5,7) 0 5 false false,
  .UBR]

private def termsR12 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R12.txt"

theorem rowR12_false {z : ℕ → ℝ} (hz : chartR12.Box z)
    (hf : ∀ f ∈ factorsR12, 0 ≤ (f.expr chartR12.coord chartR12.affine).eval (chartR12.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR12.map (Factor.expr chartR12.coord chartR12.affine)) termsR12
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR13 : Chart := ⟨0,false,none,true,false,false⟩

def traceR13 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨1,5,0,false⟩,
  .capacity ⟨7,2,3,true⟩]

def factorsR13 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,2,9) true,
  .tri (0,3,8) false,
  .tri (0,3,9) true,
  .tri (0,4,9) true,
  .tri (0,5,8) false,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .tri (1,7,9) false,
  .triOne (0,1,6) 9,
  .triOne (0,2,7) 9,
  .triOne (0,4,5) 9,
  .triOne (1,2,7) 9,
  .triOne (2,5,6) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) true,
  .tri (2,6,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,6) true,
  .tri (3,5,8) true,
  .tri (4,5,9) true,
  .ER,
  .chain ![2,3,4,5,6] false (69/100),
  .chain ![5,0,1,3,4] true (157/250),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBR,
  .ABCDE,
  .DEFGH,
  .spread (0,2,3,7) 2 7 false false,
  .spread (1,2,5,7) 1 5 false false,
  .UGHAB]

private def termsR13 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R13.txt"

theorem rowR13_false {z : ℕ → ℝ} (hz : chartR13.Box z)
    (hf : ∀ f ∈ factorsR13, 0 ≤ (f.expr chartR13.coord chartR13.affine).eval (chartR13.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR13.map (Factor.expr chartR13.coord chartR13.affine)) termsR13
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR14 : Chart := ⟨1,false,none,true,false,false⟩

def traceR14 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 6 8 false),
  .plucker ⟨3,0,5,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨3,1,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨5,0,1,3,8⟩ (orient 5 1 8 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 2 8 true),
  .plucker ⟨6,0,2,3,8⟩ (orient 6 2 8 true),
  .capacity ⟨1,4,0,false⟩]

def factorsR14 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,9) true,
  .tri (0,4,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,8,9) true,
  .triOne (0,1,4) 9,
  .tri (2,3,4) true,
  .triOne (3,4,5) 8,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (3,4,8) true,
  .tri (3,5,8) false,
  .tri (4,5,8) true,
  .tri (4,8,9) false,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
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
  .affine 38,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE]

private def termsR14 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R14.txt"

theorem rowR14_false {z : ℕ → ℝ} (hz : chartR14.Box z)
    (hf : ∀ f ∈ factorsR14, 0 ≤ (f.expr chartR14.coord chartR14.affine).eval (chartR14.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR14.map (Factor.expr chartR14.coord chartR14.affine)) termsR14
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR15 : Chart := ⟨1,false,none,true,false,false⟩

def traceR15 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 5 8 false),
  .plucker ⟨2,0,4,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 6 8 false),
  .plucker ⟨3,0,5,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨3,1,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 1 8 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true)]

def factorsR15 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,3) true,
  .tri (0,4,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,9) true,
  .tri (1,5,8) false,
  .tri (1,8,9) true,
  .triOne (0,1,4) 9,
  .triOne (2,3,4) 8,
  .triOne (3,4,5) 8,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) false,
  .tri (2,5,8) false,
  .tri (2,6,8) false,
  .tri (2,7,8) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,5,8) false,
  .tri (3,6,8) false,
  .tri (3,8,9) true,
  .triangleCap (0,1,7) (121/250),
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .occupiedEar .CDE 8,
  .chain ![0,1,2,4,7] false (121/250),
  .chain ![2,3,4,0,1] false (121/250),
  .chain ![4,5,6,0,1] true (69/100),
  .chain ![5,6,7,0,1] true (69/100),
  .chain ![6,0,1,4,5] false (822649/1000000),
  .chain ![6,7,0,3,4] false (93/125),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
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
  .AHGFE,
  .HABCD,
  .UCDEF]

private def termsR15 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R15.txt"

theorem rowR15_false {z : ℕ → ℝ} (hz : chartR15.Box z)
    (hf : ∀ f ∈ factorsR15, 0 ≤ (f.expr chartR15.coord chartR15.affine).eval (chartR15.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR15.map (Factor.expr chartR15.coord chartR15.affine)) termsR15
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
