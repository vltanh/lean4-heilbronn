module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 51 through 55. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR51 : Chart := ⟨3,false,none,false,false,false⟩

def traceR51 : List ArcStep := [
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,0,3,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨3,6,2,false⟩]

def factorsR51 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,9) true,
  .tri (1,3,4) true,
  .tri (1,5,8) true,
  .triOne (2,3,5) 9,
  .tri (2,3,4) true,
  .triOne (3,4,6) 8,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,6,8) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .EL,
  .tri (4,8,9) true,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (6,7,8) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .quadBoth (2,3,4,6),
  .quadBoth (2,3,5,6),
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .spread (2,3,5,7) 3 7 false false,
  .triangleCap (0,1,4) (69/100)]

private def termsR51 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R51.txt"

theorem rowR51_false {z : ℕ → ℝ} (hz : chartR51.Box z)
    (hf : ∀ f ∈ factorsR51, 0 ≤ (f.expr chartR51.coord chartR51.affine).eval (chartR51.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR51.map (Factor.expr chartR51.coord chartR51.affine)) termsR51
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR52 : Chart := ⟨3,false,none,false,false,false⟩

def traceR52 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨3,0,7,8,9⟩ (orient 3 7 8 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,2,false⟩]

def factorsR52 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,3) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (1,2,3) true,
  .tri (1,2,7) true,
  .tri (1,3,9) true,
  .tri (1,5,8) true,
  .triOne (2,3,5) 9,
  .tri (2,3,4) true,
  .triTwo (3,5,7),
  .tri (2,3,7) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,5,8) true,
  .tri (3,6,8) false,
  .tri (3,6,9) true,
  .tri (3,7,9) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .tri (4,7,9) true,
  .EL,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .HABCD,
  .quadBoth (2,3,5,6),
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .spread (3,4,6,7) 4 7 false false,
  .triangleCap (3,6,7) (69/100)]

private def termsR52 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R52.txt"

theorem rowR52_false {z : ℕ → ℝ} (hz : chartR52.Box z)
    (hf : ∀ f ∈ factorsR52, 0 ≤ (f.expr chartR52.coord chartR52.affine).eval (chartR52.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR52.map (Factor.expr chartR52.coord chartR52.affine)) termsR52
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR53 : Chart := ⟨3,false,none,false,false,false⟩

def traceR53 : List ArcStep := [
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨4,3,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨7,0,3,4,8⟩ (orient 7 3 8 true),
  .capacity ⟨3,6,2,false⟩]

def factorsR53 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,5,8) true,
  .tri (1,7,9) false,
  .triOne (2,3,5) 9,
  .triOne (2,5,6) 8,
  .triOne (3,4,6) 8,
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (3,4,9) true,
  .tri (3,5,8) true,
  .tri (3,6,8) false,
  .tri (3,7,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,6,8) true,
  .tri (4,7,8) false,
  .EL,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .HABCD,
  .spread (1,3,5,7) 3 7 false false,
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 false false,
  .spread (2,3,5,7) 3 7 false false]

private def termsR53 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R53.txt"

theorem rowR53_false {z : ℕ → ℝ} (hz : chartR53.Box z)
    (hf : ∀ f ∈ factorsR53, 0 ≤ (f.expr chartR53.coord chartR53.affine).eval (chartR53.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR53.map (Factor.expr chartR53.coord chartR53.affine)) termsR53
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR54 : Chart := ⟨4,false,none,false,false,false⟩

def traceR54 : List ArcStep := [
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 5 9 false),
  .plucker ⟨2,0,4,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,2,3,9⟩ (orient 4 0 9 true),
  .plucker ⟨4,1,2,3,9⟩ (orient 4 1 9 true),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .capacity ⟨3,6,7,true⟩]

def factorsR54 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,4,9) false,
  .tri (1,6,7) true,
  .triOne (2,3,4) 9,
  .triOne (3,6,7) 8,
  .tri (2,3,9) true,
  .tri (2,4,9) false,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,7,8) false,
  .tri (3,4,9) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,8) false,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .occupiedEar .CDE 9,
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
  .AHGFE,
  .HABCD,
  .UBR,
  .UCDEF]

private def termsR54 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R54.txt"

theorem rowR54_false {z : ℕ → ℝ} (hz : chartR54.Box z)
    (hf : ∀ f ∈ factorsR54, 0 ≤ (f.expr chartR54.coord chartR54.affine).eval (chartR54.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR54.map (Factor.expr chartR54.coord chartR54.affine)) termsR54
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR55 : Chart := ⟨4,false,none,false,false,false⟩

def traceR55 : List ArcStep := [
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 8 true),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 1 9 false),
  .capacity ⟨5,0,4,false⟩,
  .capacity ⟨3,6,7,true⟩,
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 false),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true)]

def factorsR55 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,9) true,
  .tri (0,5,8) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,5,8) true,
  .triOne (0,5,7) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (3,4,9) true,
  .tri (3,6,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,7,9) true,
  .EL,
  .tri (4,8,9) true,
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
  .DEFGH,
  .quadBoth (0,4,5,7),
  .quadBoth (3,4,6,7)]

private def termsR55 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R55.txt"

theorem rowR55_false {z : ℕ → ℝ} (hz : chartR55.Box z)
    (hf : ∀ f ∈ factorsR55, 0 ≤ (f.expr chartR55.coord chartR55.affine).eval (chartR55.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR55.map (Factor.expr chartR55.coord chartR55.affine)) termsR55
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
