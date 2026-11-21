module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 66 through 70. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartHAB5 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB5 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 0 8 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsHAB5 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,4) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,3) true,
  .tri (0,3,8) true,
  .tri (0,3,9) true,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,4,8) false,
  .tri (1,5,7) true,
  .tri (1,5,8) false,
  .tri (1,6,7) true,
  .tri (1,6,9) true,
  .triOne (1,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,6,8) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,6) true,
  .tri (3,5,7) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,9) true,
  .tri (5,6,7) true,
  .tri (5,7,8) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .spread (1,2,6,7) 1 6 false false,
  .triangleCap (1,4,5) (69/100),
  .UEFGH]

private def termsHAB5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB5.txt"

theorem rowHAB5_false {z : ℕ → ℝ} (hz : chartHAB5.Box z)
    (hf : ∀ f ∈ factorsHAB5, 0 ≤ (f.expr chartHAB5.coord chartHAB5.affine).eval (chartHAB5.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB5.map (Factor.expr chartHAB5.coord chartHAB5.affine)) termsHAB5
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB6 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB6 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsHAB6 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,3) true,
  .tri (0,3,8) true,
  .tri (0,5,6) true,
  .tri (1,2,3) true,
  .tri (1,4,7) true,
  .tri (1,4,8) true,
  .tri (1,4,9) true,
  .tri (1,5,8) false,
  .tri (1,6,7) true,
  .tri (1,6,9) true,
  .triOne (0,2,6) 8,
  .triOne (1,4,5) 8,
  .triTwo (1,4,7),
  .triOne (2,5,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,5,6) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,5,6) true,
  .tri (3,6,9) true,
  .tri (4,7,9) true,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (6,7,9) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .BCDEF,
  .DEFGH,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (0,4,5) (69/100)]

private def termsHAB6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB6.txt"

theorem rowHAB6_false {z : ℕ → ℝ} (hz : chartHAB6.Box z)
    (hf : ∀ f ∈ factorsHAB6, 0 ≤ (f.expr chartHAB6.coord chartHAB6.affine).eval (chartHAB6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB6.map (Factor.expr chartHAB6.coord chartHAB6.affine)) termsHAB6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB7 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB7 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨7,2,6,false⟩,
  .capacity ⟨7,3,6,false⟩]

def factorsHAB7 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,3,8) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,5,8) false,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,7,8) false,
  .tri (1,8,9) true,
  .triOne (2,5,7) 9,
  .triOne (2,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) true,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,5,9) true,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,7,9) false,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
  .tri (6,7,9) true,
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
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .BCDEF,
  .spread (1,4,5,7) 4 7 true false]

private def termsHAB7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB7.txt"

theorem rowHAB7_false {z : ℕ → ℝ} (hz : chartHAB7.Box z)
    (hf : ∀ f ∈ factorsHAB7, 0 ≤ (f.expr chartHAB7.coord chartHAB7.affine).eval (chartHAB7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB7.map (Factor.expr chartHAB7.coord chartHAB7.affine)) termsHAB7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB8 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB8 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨7,2,6,false⟩]

def factorsHAB8 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,6) true,
  .tri (0,2,7) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (1,2,8) true,
  .tri (1,3,7) true,
  .tri (1,3,8) true,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,3) 8,
  .triOne (0,2,3) 8,
  .triOne (1,6,7) 9,
  .triOne (2,5,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,9) true,
  .tri (2,7,8) true,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,5,9) true,
  .tri (3,7,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,7,9) false,
  .ER,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .BCDEF,
  .DEFGH,
  .quadBoth (0,2,6,7),
  .spread (1,2,6,7) 2 7 true false,
  .triangleCap (1,4,5) (69/100),
  .UBR]

private def termsHAB8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB8.txt"

theorem rowHAB8_false {z : ℕ → ℝ} (hz : chartHAB8.Box z)
    (hf : ∀ f ∈ factorsHAB8, 0 ≤ (f.expr chartHAB8.coord chartHAB8.affine).eval (chartHAB8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB8.map (Factor.expr chartHAB8.coord chartHAB8.affine)) termsHAB8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB9 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB9 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .capacity ⟨7,2,6,false⟩]

def factorsHAB9 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,2,9) true,
  .tri (0,3,6) true,
  .tri (0,3,8) false,
  .tri (0,6,7) true,
  .tri (1,3,5) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .tri (1,7,8) false,
  .tri (1,8,9) true,
  .triOne (0,1,3) 8,
  .triOne (0,2,3) 8,
  .triTwo (1,3,7),
  .triOne (1,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,4,5) true,
  .tri (2,4,6) true,
  .tri (2,5,7) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,6) true,
  .tri (3,5,9) true,
  .tri (3,7,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (6,7,9) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .DEFGH,
  .spread (0,2,3,7) 0 3 false false,
  .spread (1,2,6,7) 1 6 false false,
  .UBR]

private def termsHAB9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB9.txt"

theorem rowHAB9_false {z : ℕ → ℝ} (hz : chartHAB9.Box z)
    (hf : ∀ f ∈ factorsHAB9, 0 ≤ (f.expr chartHAB9.coord chartHAB9.affine).eval (chartHAB9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB9.map (Factor.expr chartHAB9.coord chartHAB9.affine)) termsHAB9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
