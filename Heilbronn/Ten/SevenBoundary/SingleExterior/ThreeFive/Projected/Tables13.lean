module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 61 through 65. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartGHA10 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA10 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsGHA10 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,3,8) true,
  .tri (0,4,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,5,8) true,
  .tri (1,6,8) true,
  .triOne (2,5,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .triOne (4,5,7) 9,
  .triOne (4,6,7) 9,
  .tri (2,5,8) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (4,6,9) true,
  .tri (4,7,9) false,
  .ER,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .spread (0,1,4,6) 0 4 false false,
  .spread (0,1,5,6) 1 6 true false,
  .spread (0,2,4,6) 2 6 true false,
  .triangleCap (2,6,7) (69/100),
  .UGHAB]

private def termsGHA10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA10.txt"

theorem rowGHA10_false {z : ℕ → ℝ} (hz : chartGHA10.Box z)
    (hf : ∀ f ∈ factorsGHA10, 0 ≤ (f.expr chartGHA10.coord chartGHA10.affine).eval (chartGHA10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA10.map (Factor.expr chartGHA10.coord chartGHA10.affine)) termsGHA10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB1 : Chart := ⟨7,true,none,false,true,false⟩

def traceHAB1 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 4 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,3,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨3,0,1,2,8⟩ (orient 3 0 8 true),
  .plucker ⟨3,0,2,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 0 8 true),
  .capacity ⟨7,2,6,false⟩]

def factorsHAB1 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (1,2,8) true,
  .tri (1,3,8) false,
  .tri (1,4,5) true,
  .tri (1,4,8) false,
  .triOne (1,2,3) 8,
  .tri (2,3,4) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (2,6,8) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,6,7) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (5,6,7) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .DEFGH,
  .UABCD,
  .triangleCap (0,4,5) (69/100),
  .UBR]

private def termsHAB1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB1.txt"

theorem rowHAB1_false {z : ℕ → ℝ} (hz : chartHAB1.Box z)
    (hf : ∀ f ∈ factorsHAB1, 0 ≤ (f.expr chartHAB1.coord chartHAB1.affine).eval (chartHAB1.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB1.map (Factor.expr chartHAB1.coord chartHAB1.affine)) termsHAB1
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB2 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB2 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,4,5,8⟩ (orient 1 4 8 true),
  .plucker ⟨1,0,5,8,9⟩ (orient 1 5 9 true),
  .capacity ⟨5,0,1,true⟩,
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsHAB2 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,2,3) true,
  .tri (0,3,6) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,9) true,
  .tri (1,4,6) true,
  .tri (1,4,8) true,
  .tri (1,5,8) true,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,7,8) false,
  .tri (1,7,9) false,
  .tri (1,8,9) true,
  .triTwo (1,5,7),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,6,7) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (3,4,5) true,
  .tri (3,5,7) true,
  .tri (3,5,9) true,
  .tri (3,8,9) false,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (5,6,7) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .DEFGH,
  .quadBoth (1,2,6,7)]

private def termsHAB2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB2.txt"

theorem rowHAB2_false {z : ℕ → ℝ} (hz : chartHAB2.Box z)
    (hf : ∀ f ∈ factorsHAB2, 0 ≤ (f.expr chartHAB2.coord chartHAB2.affine).eval (chartHAB2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB2.map (Factor.expr chartHAB2.coord chartHAB2.affine)) termsHAB2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB3 : Chart := ⟨7,true,none,false,true,false⟩

def traceHAB3 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 0 9 true),
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsHAB3 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (1,3,8) true,
  .tri (1,5,8) false,
  .tri (1,6,9) false,
  .tri (1,8,9) true,
  .triTwo (1,2,6),
  .triTwo (1,3,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,8,9) false,
  .tri (5,6,7) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE]

private def termsHAB3 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB3.txt"

theorem rowHAB3_false {z : ℕ → ℝ} (hz : chartHAB3.Box z)
    (hf : ∀ f ∈ factorsHAB3, 0 ≤ (f.expr chartHAB3.coord chartHAB3.affine).eval (chartHAB3.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB3.map (Factor.expr chartHAB3.coord chartHAB3.affine)) termsHAB3
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartHAB4 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB4 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 3 8 false),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,2,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,2,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨2,0,1,7,8⟩ (orient 2 7 8 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true)]

def factorsHAB4 : List Factor := [
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,5) true,
  .tri (0,2,6) true,
  .tri (0,2,8) false,
  .tri (0,3,4) true,
  .tri (0,3,5) true,
  .tri (0,3,8) false,
  .tri (0,4,6) true,
  .tri (0,6,8) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,5,6) true,
  .tri (1,5,8) false,
  .tri (1,6,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,2) 8,
  .triOne (1,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,6,7) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,6) true,
  .tri (3,6,8) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,9) true,
  .tri (4,7,8) true,
  .occupiedEar .ABC 8,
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
  .AHGFE]

private def termsHAB4 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB4.txt"

theorem rowHAB4_false {z : ℕ → ℝ} (hz : chartHAB4.Box z)
    (hf : ∀ f ∈ factorsHAB4, 0 ≤ (f.expr chartHAB4.coord chartHAB4.affine).eval (chartHAB4.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB4.map (Factor.expr chartHAB4.coord chartHAB4.affine)) termsHAB4
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
