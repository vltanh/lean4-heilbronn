module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 56 through 60. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR56 : Chart := ⟨4,false,none,true,false,false⟩

def traceR56 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨6,0,2,3,8⟩ (orient 6 0 8 true),
  .plucker ⟨6,1,2,3,8⟩ (orient 6 1 8 true),
  .capacity ⟨3,6,2,true⟩]

def factorsR56 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .triOne (2,3,6) 8,
  .triTwo (2,4,6),
  .triTwo (3,4,7),
  .triOne (3,6,7) 8,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,6,8) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,7,8) true,
  .EL,
  .tri (4,8,9) true,
  .chain ![2,3,4,0,1] false (121/250),
  .tri (5,6,7) true,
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
  .AHGFE,
  .HABCD,
  .UBR]

private def termsR56 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R56.txt"

theorem rowR56_false {z : ℕ → ℝ} (hz : chartR56.Box z)
    (hf : ∀ f ∈ factorsR56, 0 ≤ (f.expr chartR56.coord chartR56.affine).eval (chartR56.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR56.map (Factor.expr chartR56.coord chartR56.affine)) termsR56
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR57 : Chart := ⟨4,false,none,true,false,false⟩

def traceR57 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨5,0,2,3,9⟩ (orient 5 3 9 false),
  .capacity ⟨2,6,7,true⟩,
  .capacity ⟨3,6,7,true⟩]

def factorsR57 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,9) true,
  .tri (2,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,8) false,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,8) true,
  .tri (4,8,9) true,
  .ER,
  .chain ![0,1,2,3,5] false (69/100),
  .chain ![0,1,2,3,7] false (121/250),
  .tri (5,6,7) true,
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
  .pairBL,
  .AHGFE,
  .DEFGH,
  .HABCD]

private def termsR57 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R57.txt"

theorem rowR57_false {z : ℕ → ℝ} (hz : chartR57.Box z)
    (hf : ∀ f ∈ factorsR57, 0 ≤ (f.expr chartR57.coord chartR57.affine).eval (chartR57.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR57.map (Factor.expr chartR57.coord chartR57.affine)) termsR57
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR58 : Chart := ⟨4,false,none,true,false,false⟩

def traceR58 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,7,true⟩]

def factorsR58 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,5,6) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,5,9) false,
  .triOne (2,3,5) 9,
  .triTwo (3,4,7),
  .triOne (3,5,6) 9,
  .triTwo (3,5,7),
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,9) false,
  .tri (2,6,8) true,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,7,8) true,
  .EL,
  .tri (4,8,9) true,
  .chain ![2,3,4,0,1] false (121/250),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .quadBoth (3,5,6,7)]

private def termsR58 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R58.txt"

theorem rowR58_false {z : ℕ → ℝ} (hz : chartR58.Box z)
    (hf : ∀ f ∈ factorsR58, 0 ≤ (f.expr chartR58.coord chartR58.affine).eval (chartR58.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR58.map (Factor.expr chartR58.coord chartR58.affine)) termsR58
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR59 : Chart := ⟨4,false,none,true,false,false⟩

def traceR59 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 6 9 false),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true)]

def factorsR59 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,9) false,
  .tri (0,5,6) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,5,6) true,
  .triOne (2,4,5) 9,
  .tri (2,3,4) true,
  .triOne (3,4,5) 9,
  .triTwo (3,4,7),
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) true,
  .tri (3,4,9) true,
  .tri (3,5,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .AHGFE,
  .DEFGH,
  .quadBoth (3,4,5,7),
  .triangleCap (1,4,5) (69/100),
  .triangleCap (2,6,7) (69/100)]

private def termsR59 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R59.txt"

theorem rowR59_false {z : ℕ → ℝ} (hz : chartR59.Box z)
    (hf : ∀ f ∈ factorsR59, 0 ≤ (f.expr chartR59.coord chartR59.affine).eval (chartR59.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR59.map (Factor.expr chartR59.coord chartR59.affine)) termsR59
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR60 : Chart := ⟨4,false,none,true,false,false⟩

def traceR60 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 6 9 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,1,3,9⟩ (orient 5 1 9 true),
  .plucker ⟨5,0,2,3,9⟩ (orient 5 2 9 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true),
  .capacity ⟨5,1,4,false⟩]

def factorsR60 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,4,9) true,
  .tri (1,5,8) true,
  .tri (2,3,4) true,
  .triOne (3,4,5) 9,
  .triOne (3,4,6) 9,
  .triOne (4,5,7) 8,
  .tri (2,4,9) true,
  .tri (2,5,9) false,
  .tri (3,4,9) true,
  .tri (3,5,9) false,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,8) false,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
  .EP,
  .ER,
  .chain ![0,2,3,6,7] false (822649/1000000),
  .chain ![1,2,3,6,7] true (93/125),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .pairBL,
  .AHGFE,
  .quadBoth (3,4,6,7),
  .spread (1,4,5,7) 1 5 true false,
  .spread (3,4,5,7) 4 7 false false,
  .SUP,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,1,5) (69/100),
  .triangleCap (3,6,7) (69/100)]

private def termsR60 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R60.txt"

theorem rowR60_false {z : ℕ → ℝ} (hz : chartR60.Box z)
    (hf : ∀ f ∈ factorsR60, 0 ≤ (f.expr chartR60.coord chartR60.affine).eval (chartR60.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR60.map (Factor.expr chartR60.coord chartR60.affine)) termsR60
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
