module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 41 through 45. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR41 : Chart := ⟨2,false,none,false,false,false⟩

def traceR41 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨0,4,5,true⟩,
  .capacity ⟨1,4,5,true⟩]

def factorsR41 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,9) false,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (4,5,8) true,
  .tri (4,7,8) false,
  .EL,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .HABCD,
  .SUP]

private def termsR41 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R41.txt"

theorem rowR41_false {z : ℕ → ℝ} (hz : chartR41.Box z)
    (hf : ∀ f ∈ factorsR41, 0 ≤ (f.expr chartR41.coord chartR41.affine).eval (chartR41.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR41.map (Factor.expr chartR41.coord chartR41.affine)) termsR41
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR42 : Chart := ⟨2,false,none,false,false,false⟩

def traceR42 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨1,4,5,true⟩]

def factorsR42 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (0,1,3) 9,
  .triOne (0,2,3) 9,
  .triOne (1,3,4) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (4,5,8) true,
  .tri (4,7,8) false,
  .EL,
  .EP,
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
  .spread (0,2,4,5) 0 4 true false,
  .spread (1,2,4,5) 1 4 true false,
  .SUP]

private def termsR42 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R42.txt"

theorem rowR42_false {z : ℕ → ℝ} (hz : chartR42.Box z)
    (hf : ∀ f ∈ factorsR42, 0 ≤ (f.expr chartR42.coord chartR42.affine).eval (chartR42.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR42.map (Factor.expr chartR42.coord chartR42.affine)) termsR42
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR43 : Chart := ⟨2,false,none,false,false,false⟩

def traceR43 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩]

def factorsR43 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,4,8) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (0,2,3) 9,
  .triTwo (0,2,4),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .quadBoth (0,1,2,4),
  .spread (0,1,3,4) 0 3 true false,
  .spread (1,2,4,5) 2 5 false false,
  .triangleCap (0,1,4) (69/100)]

private def termsR43 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R43.txt"

theorem rowR43_false {z : ℕ → ℝ} (hz : chartR43.Box z)
    (hf : ∀ f ∈ factorsR43, 0 ≤ (f.expr chartR43.coord chartR43.affine).eval (chartR43.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR43.map (Factor.expr chartR43.coord chartR43.affine)) termsR43
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR44 : Chart := ⟨2,false,none,false,false,false⟩

def traceR44 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 6 8 true),
  .capacity ⟨1,4,5,true⟩]

def factorsR44 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,4,8) true,
  .tri (0,6,7) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (0,1,3) 9,
  .triOne (0,2,3) 9,
  .triOne (1,2,4) 9,
  .triOne (1,3,4) 9,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,7,8) true,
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
  .spread (1,2,4,5) 2 5 false false,
  .SUP]

private def termsR44 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R44.txt"

theorem rowR44_false {z : ℕ → ℝ} (hz : chartR44.Box z)
    (hf : ∀ f ∈ factorsR44, 0 ≤ (f.expr chartR44.coord chartR44.affine).eval (chartR44.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR44.map (Factor.expr chartR44.coord chartR44.affine)) termsR44
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR45 : Chart := ⟨3,false,none,false,false,false⟩

def traceR45 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨1,0,5,8,9⟩ (orient 1 5 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 0 8 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨3,0,6,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 0 9 true)]

def factorsR45 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,6,7) true,
  .tri (1,5,8) false,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,5,9) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .EL,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) true,
  .tri (6,8,9) false,
  .affine 0,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .AHGFE,
  .quadBoth (2,3,5,6)]

private def termsR45 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R45.txt"

theorem rowR45_false {z : ℕ → ℝ} (hz : chartR45.Box z)
    (hf : ∀ f ∈ factorsR45, 0 ≤ (f.expr chartR45.coord chartR45.affine).eval (chartR45.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR45.map (Factor.expr chartR45.coord chartR45.affine)) termsR45
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
