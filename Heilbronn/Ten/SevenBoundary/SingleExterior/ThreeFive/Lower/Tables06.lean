module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 26 through 30. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR26 : Chart := ⟨1,false,none,false,false,false⟩

def traceR26 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨1,0,5,8,9⟩ (orient 1 5 8 false),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,5,false⟩]

def factorsR26 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,3,9) false,
  .tri (0,4,8) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,5,9) false,
  .tri (1,7,9) false,
  .tri (1,8,9) true,
  .triTwo (1,3,5),
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,8,9) false,
  .EP,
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
  .AHGFE,
  .quadBoth (0,1,3,4),
  .spread (0,1,3,4) 0 3 true false,
  .spread (1,2,4,5) 2 5 false false,
  .SUP]

private def termsR26 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R26.txt"

theorem rowR26_false {z : ℕ → ℝ} (hz : chartR26.Box z)
    (hf : ∀ f ∈ factorsR26, 0 ≤ (f.expr chartR26.coord chartR26.affine).eval (chartR26.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR26.map (Factor.expr chartR26.coord chartR26.affine)) termsR26
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR27 : Chart := ⟨1,false,none,false,false,false⟩

def traceR27 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .capacity ⟨1,4,0,false⟩]

def factorsR27 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) false,
  .tri (1,5,9) true,
  .tri (1,6,9) false,
  .tri (1,8,9) true,
  .triOne (0,1,3) 9,
  .triOne (2,3,5) 8,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,8,9) false,
  .EP,
  .tri (5,6,7) true,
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
  .AHGFE,
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,4) 1 4 false false,
  .spread (1,3,5,7) 1 5 false false,
  .SUP]

private def termsR27 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R27.txt"

theorem rowR27_false {z : ℕ → ℝ} (hz : chartR27.Box z)
    (hf : ∀ f ∈ factorsR27, 0 ≤ (f.expr chartR27.coord chartR27.affine).eval (chartR27.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR27.map (Factor.expr chartR27.coord chartR27.affine)) termsR27
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR28 : Chart := ⟨2,false,none,false,false,false⟩

def traceR28 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 3 9 false),
  .plucker ⟨0,1,2,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,1,6,9⟩ (orient 2 6 9 true),
  .plucker ⟨2,0,1,7,9⟩ (orient 2 7 9 true),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩]

def factorsR28 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) false,
  .tri (0,3,8) true,
  .tri (0,5,6) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (1,5,9) false,
  .tri (1,8,9) false,
  .triOne (0,1,2) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,6,7) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .occupiedEar .ABC 9,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
  .tri (5,8,9) false,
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
  .AHGFE,
  .HABCD,
  .SUP,
  .UABCD]

private def termsR28 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R28.txt"

theorem rowR28_false {z : ℕ → ℝ} (hz : chartR28.Box z)
    (hf : ∀ f ∈ factorsR28, 0 ≤ (f.expr chartR28.coord chartR28.affine).eval (chartR28.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR28.map (Factor.expr chartR28.coord chartR28.affine)) termsR28
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR29 : Chart := ⟨2,false,none,true,false,false⟩

def traceR29 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 7 9 false),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,2,7,9⟩ (orient 3 0 9 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,7,8,9⟩ (orient 3 7 8 false),
  .plucker ⟨3,1,2,7,9⟩ (orient 3 1 9 false),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsR29 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,6,7) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triOne (2,3,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,8,9) true,
  .tri (3,6,9) true,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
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
  .HABCD,
  .quadBoth (2,4,5,6)]

private def termsR29 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R29.txt"

theorem rowR29_false {z : ℕ → ℝ} (hz : chartR29.Box z)
    (hf : ∀ f ∈ factorsR29, 0 ≤ (f.expr chartR29.coord chartR29.affine).eval (chartR29.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR29.map (Factor.expr chartR29.coord chartR29.affine)) termsR29
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR30 : Chart := ⟨2,false,none,true,false,false⟩

def traceR30 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 7 9 false),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .capacity ⟨3,7,2,false⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsR30 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .triTwo (0,3,5),
  .triTwo (1,3,5),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .EL,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) false,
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
  .AHGFE,
  .quadBoth (2,3,5,6),
  .quadBoth (2,4,5,6)]

private def termsR30 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R30.txt"

theorem rowR30_false {z : ℕ → ℝ} (hz : chartR30.Box z)
    (hf : ∀ f ∈ factorsR30, 0 ≤ (f.expr chartR30.coord chartR30.affine).eval (chartR30.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR30.map (Factor.expr chartR30.coord chartR30.affine)) termsR30
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
