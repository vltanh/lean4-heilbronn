module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 56 through 60. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartGHA5 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA5 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨3,0,6,7,9⟩ (orient 3 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsGHA5 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,4) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,6,8) true,
  .tri (1,7,9) false,
  .triOne (0,1,6) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,6,9) false,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,6,9) true,
  .tri (4,7,9) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .DEFGH,
  .spread (0,1,5,6) 1 6 true false,
  .triangleCap (2,3,7) (69/100)]

private def termsGHA5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA5.txt"

theorem rowGHA5_false {z : ℕ → ℝ} (hz : chartGHA5.Box z)
    (hf : ∀ f ∈ factorsGHA5, 0 ≤ (f.expr chartGHA5.coord chartGHA5.affine).eval (chartGHA5.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA5.map (Factor.expr chartGHA5.coord chartGHA5.affine)) termsGHA5
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA6 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA6 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsGHA6 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,5) true,
  .tri (0,1,8) true,
  .tri (0,3,7) true,
  .tri (0,3,8) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,4,5) true,
  .tri (1,6,8) true,
  .triTwo (0,3,6),
  .triOne (2,4,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,3,9) true,
  .tri (2,4,6) true,
  .tri (2,4,8) true,
  .tri (2,4,9) true,
  .tri (2,6,8) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (3,4,5) true,
  .tri (3,5,6) true,
  .tri (3,6,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,7,9) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .DEFGH]

private def termsGHA6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA6.txt"

theorem rowGHA6_false {z : ℕ → ℝ} (hz : chartGHA6.Box z)
    (hf : ∀ f ∈ factorsGHA6, 0 ≤ (f.expr chartGHA6.coord chartGHA6.affine).eval (chartGHA6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA6.map (Factor.expr chartGHA6.coord chartGHA6.affine)) termsGHA6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA7 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA7 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .capacity ⟨4,0,1,true⟩,
  .capacity ⟨5,0,1,true⟩]

def factorsGHA7 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,2,5) true,
  .tri (0,2,7) true,
  .tri (0,3,5) true,
  .tri (0,3,8) false,
  .tri (0,3,9) true,
  .tri (0,4,8) false,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,8) true,
  .tri (1,3,4) true,
  .tri (1,4,9) true,
  .tri (1,6,8) true,
  .tri (1,8,9) false,
  .triOne (0,1,6) 8,
  .triOne (0,5,7) 9,
  .tri (2,3,4) true,
  .tri (2,4,5) true,
  .tri (2,5,7) true,
  .tri (2,6,8) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (3,4,5) true,
  .tri (3,4,6) true,
  .tri (3,6,9) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,7,9) true,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (6,8,9) true,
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
  .spread (0,1,3,6) 0 3 false false]

private def termsGHA7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA7.txt"

theorem rowGHA7_false {z : ℕ → ℝ} (hz : chartGHA7.Box z)
    (hf : ∀ f ∈ factorsGHA7, 0 ≤ (f.expr chartGHA7.coord chartGHA7.affine).eval (chartGHA7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA7.map (Factor.expr chartGHA7.coord chartGHA7.affine)) termsGHA7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA8 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA8 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsGHA8 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,8) true,
  .tri (0,3,8) false,
  .tri (0,3,9) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,6,8) true,
  .triOne (0,1,3) 8,
  .triOne (0,1,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,3,6) true,
  .tri (2,3,9) true,
  .triOne (4,6,7) 9,
  .tri (2,5,7) true,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,4,6) true,
  .tri (3,5,9) true,
  .tri (3,6,7) true,
  .tri (3,7,8) true,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,7,9) false,
  .tri (4,8,9) false,
  .ER,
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
  .BCDEF,
  .quadBoth (0,1,5,7),
  .spread (0,1,5,6) 0 5 false false]

private def termsGHA8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA8.txt"

theorem rowGHA8_false {z : ℕ → ℝ} (hz : chartGHA8.Box z)
    (hf : ∀ f ∈ factorsGHA8, 0 ≤ (f.expr chartGHA8.coord chartGHA8.affine).eval (chartGHA8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA8.map (Factor.expr chartGHA8.coord chartGHA8.affine)) termsGHA8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA9 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA9 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,4,true⟩]

def factorsGHA9 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,4,8) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,8,9) true,
  .tri (1,2,8) true,
  .tri (1,3,7) true,
  .tri (1,4,8) true,
  .tri (1,5,8) true,
  .tri (1,6,7) true,
  .tri (1,6,8) true,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triTwo (0,4,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .triOne (4,6,7) 9,
  .tri (2,5,7) true,
  .tri (2,5,8) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,5,7) true,
  .tri (3,5,9) true,
  .tri (3,6,8) true,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,7,9) false,
  .tri (4,8,9) false,
  .ER,
  .tri (5,6,7) true,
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
  .spread (0,1,5,6) 1 6 true false,
  .spread (0,4,5,7) 4 7 true false,
  .triangleCap (2,6,7) (69/100)]

private def termsGHA9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA9.txt"

theorem rowGHA9_false {z : ℕ → ℝ} (hz : chartGHA9.Box z)
    (hf : ∀ f ∈ factorsGHA9, 0 ≤ (f.expr chartGHA9.coord chartGHA9.affine).eval (chartGHA9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA9.map (Factor.expr chartGHA9.coord chartGHA9.affine)) termsGHA9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
