module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 51 through 55. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartEFG10 : Chart := ⟨4,true,none,false,false,true⟩

def traceEFG10 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 0 8 true),
  .capacity ⟨3,6,7,true⟩]

def factorsEFG10 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,6,8) false,
  .tri (1,7,9) false,
  .triOne (2,3,5) 9,
  .tri (2,3,4) true,
  .triOne (3,5,6) 9,
  .triTwo (3,5,7),
  .triOne (4,6,7) 8,
  .tri (2,4,9) true,
  .tri (2,5,9) false,
  .tri (2,6,8) true,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (4,7,8) false,
  .tri (4,7,9) true,
  .tri (4,8,9) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .HABCD,
  .quadBoth (3,4,5,7),
  .quadBoth (3,4,6,7),
  .spread (2,4,5,7) 2 5 true false,
  .spread (2,4,6,7) 2 6 true false,
  .spread (3,4,6,7) 3 6 true false,
  .spread (3,4,6,7) 4 7 false false,
  .triangleCap (2,3,6) (69/100)]

private def termsEFG10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/EFG10.txt"

theorem rowEFG10_false {z : ℕ → ℝ} (hz : chartEFG10.Box z)
    (hf : ∀ f ∈ factorsEFG10, 0 ≤ (f.expr chartEFG10.coord chartEFG10.affine).eval (chartEFG10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsEFG10.map (Factor.expr chartEFG10.coord chartEFG10.affine)) termsEFG10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA1 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA1 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,1,6,9⟩ (orient 4 0 9 false),
  .plucker ⟨4,0,6,7,9⟩ (orient 4 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,2,4,9⟩ (orient 6 2 9 true),
  .plucker ⟨6,0,3,4,9⟩ (orient 6 3 9 true),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsGHA1 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,5,8) true,
  .tri (1,5,9) true,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triOne (0,1,5) 8,
  .tri (2,3,4) true,
  .triOne (4,5,6) 9,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (4,6,7) true,
  .tri (4,6,9) false,
  .tri (4,7,9) false,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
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
  .HABCD,
  .quadBoth (0,1,5,6),
  .triangleCap (0,1,5) (69/100),
  .triangleCap (1,4,5) (69/100)]

private def termsGHA1 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA1.txt"

theorem rowGHA1_false {z : ℕ → ℝ} (hz : chartGHA1.Box z)
    (hf : ∀ f ∈ factorsGHA1, 0 ≤ (f.expr chartGHA1.coord chartGHA1.affine).eval (chartGHA1.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA1.map (Factor.expr chartGHA1.coord chartGHA1.affine)) termsGHA1
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA2 : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA2 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,1,6,8,9⟩ (orient 2 6 8 true),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 3 9 false),
  .capacity ⟨5,0,1,true⟩,
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsGHA2 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,2,5) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,3,6) true,
  .tri (1,3,9) true,
  .tri (1,4,7) true,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triOne (1,4,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,5,6) true,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,7,8) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .AHGFE,
  .quadBoth (0,1,4,6),
  .quadBoth (0,1,5,6),
  .quadBoth (0,1,5,7)]

private def termsGHA2 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA2.txt"

theorem rowGHA2_false {z : ℕ → ℝ} (hz : chartGHA2.Box z)
    (hf : ∀ f ∈ factorsGHA2, 0 ≤ (f.expr chartGHA2.coord chartGHA2.affine).eval (chartGHA2.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA2.map (Factor.expr chartGHA2.coord chartGHA2.affine)) termsGHA2
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA3a : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA3a : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsGHA3a : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,4,5) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,5,7) true,
  .tri (1,5,8) true,
  .tri (1,5,9) true,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,8,9) false,
  .triOne (1,4,7) 8,
  .triTwo (1,5,6),
  .triTwo (1,5,7),
  .tri (2,3,4) true,
  .tri (2,3,7) true,
  .tri (2,3,9) true,
  .triOne (4,6,7) 9,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (3,4,5) true,
  .tri (3,5,7) true,
  .tri (3,6,8) true,
  .tri (4,6,9) true,
  .tri (4,7,9) false,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
  .tri (5,8,9) false,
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
  .ABCDE,
  .BCDEF,
  .quadBoth (1,2,5,7),
  .quadBoth (1,4,5,6),
  .quadBoth (1,4,5,7),
  .quadBoth (1,4,6,7),
  .UEFGH]

private def termsGHA3a : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA3a.txt"

theorem rowGHA3a_false {z : ℕ → ℝ} (hz : chartGHA3a.Box z)
    (hf : ∀ f ∈ factorsGHA3a, 0 ≤ (f.expr chartGHA3a.coord chartGHA3a.affine).eval (chartGHA3a.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA3a.map (Factor.expr chartGHA3a.coord chartGHA3a.affine)) termsGHA3a
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartGHA3b : Chart := ⟨6,true,none,false,true,true⟩

def traceGHA3b : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsGHA3b : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,2,9) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,4,8) true,
  .tri (1,5,9) true,
  .tri (1,6,7) true,
  .tri (1,6,8) false,
  .tri (1,7,8) false,
  .tri (1,8,9) false,
  .triTwo (1,5,6),
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (3,4,5) true,
  .tri (3,6,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,7,9) true,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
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
  .DEFGH,
  .quadBoth (1,3,5,7)]

private def termsGHA3b : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/GHA3b.txt"

theorem rowGHA3b_false {z : ℕ → ℝ} (hz : chartGHA3b.Box z)
    (hf : ∀ f ∈ factorsGHA3b, 0 ≤ (f.expr chartGHA3b.coord chartGHA3b.affine).eval (chartGHA3b.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsGHA3b.map (Factor.expr chartGHA3b.coord chartGHA3b.affine)) termsGHA3b
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
