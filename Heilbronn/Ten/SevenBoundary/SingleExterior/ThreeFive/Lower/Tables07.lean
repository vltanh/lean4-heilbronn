module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 31 through 35. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR31 : Chart := ⟨2,false,none,true,false,false⟩

def traceR31 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 7 9 false),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,1,2,9⟩ (orient 3 1 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,5,7,8⟩ (orient 3 7 8 false),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 2 8 true),
  .capacity ⟨1,4,5,true⟩,
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true)]

def factorsR31 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .triOne (2,3,7) 9,
  .tri (2,3,4) true,
  .triOne (3,4,5) 8,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,5,8) false,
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
  .affine 39,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .quadBoth (2,4,5,6),
  .spread (1,3,4,5) 1 4 true false]

private def termsR31 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R31.txt"

theorem rowR31_false {z : ℕ → ℝ} (hz : chartR31.Box z)
    (hf : ∀ f ∈ factorsR31, 0 ≤ (f.expr chartR31.coord chartR31.affine).eval (chartR31.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR31.map (Factor.expr chartR31.coord chartR31.affine)) termsR31
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR32 : Chart := ⟨2,false,none,true,false,false⟩

def traceR32 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 7 9 false),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .capacity ⟨3,7,2,false⟩]

def factorsR32 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) false,
  .tri (0,4,8) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,9) false,
  .tri (1,8,9) false,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,6,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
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
  .pairBL,
  .AHGFE]

private def termsR32 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R32.txt"

theorem rowR32_false {z : ℕ → ℝ} (hz : chartR32.Box z)
    (hf : ∀ f ∈ factorsR32, 0 ≤ (f.expr chartR32.coord chartR32.affine).eval (chartR32.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR32.map (Factor.expr chartR32.coord chartR32.affine)) termsR32
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR33 : Chart := ⟨2,false,none,true,false,false⟩

def traceR33 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,3,4,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨2,0,6,7,9⟩ (orient 2 7 9 false),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,2,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 7 8 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .capacity ⟨1,4,5,true⟩,
  .capacity ⟨3,6,2,false⟩,
  .capacity ⟨3,7,2,false⟩]

def factorsR33 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,3,9) false,
  .tri (0,4,8) false,
  .tri (0,6,7) true,
  .tri (1,2,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triOne (2,3,6) 9,
  .triTwo (2,4,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,9) true,
  .tri (2,6,9) false,
  .tri (2,7,9) false,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,4,9) true,
  .tri (3,6,8) false,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,7,8) true,
  .EL,
  .tri (4,8,9) true,
  .EP,
  .ER,
  .chain ![5,6,7,0,1] true (69/100),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBL,
  .AHGFE,
  .DEFGH,
  .quadBoth (1,2,4,5)]

private def termsR33 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R33.txt"

theorem rowR33_false {z : ℕ → ℝ} (hz : chartR33.Box z)
    (hf : ∀ f ∈ factorsR33, 0 ≤ (f.expr chartR33.coord chartR33.affine).eval (chartR33.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR33.map (Factor.expr chartR33.coord chartR33.affine)) termsR33
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR34 : Chart := ⟨2,false,none,true,false,false⟩

def traceR34 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨3,2,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,2,6,7,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 3 8 false),
  .capacity ⟨0,4,5,true⟩,
  .capacity ⟨1,4,5,true⟩]

def factorsR34 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,4,8) true,
  .tri (0,6,7) true,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triTwo (1,2,5),
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,8,9) true,
  .tri (3,5,8) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .chain ![5,6,0,2,4] true (93/125),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,7,8) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .UBR]

private def termsR34 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R34.txt"

theorem rowR34_false {z : ℕ → ℝ} (hz : chartR34.Box z)
    (hf : ∀ f ∈ factorsR34, 0 ≤ (f.expr chartR34.coord chartR34.affine).eval (chartR34.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR34.map (Factor.expr chartR34.coord chartR34.affine)) termsR34
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR35 : Chart := ⟨2,false,none,true,false,false⟩

def traceR35 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 9 false),
  .plucker ⟨1,0,3,4,8⟩ (orient 1 3 8 true),
  .plucker ⟨3,2,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 7 8 true),
  .plucker ⟨4,0,2,6,9⟩ (orient 4 6 9 true),
  .plucker ⟨5,0,2,3,8⟩ (orient 5 3 8 false),
  .capacity ⟨1,4,5,true⟩]

def factorsR35 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,4,8) false,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,5,8) false,
  .tri (1,8,9) false,
  .triTwo (1,2,5),
  .triOne (1,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,8,9) true,
  .tri (3,5,8) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) true,
  .EP,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
  .tri (6,7,9) true,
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
  .AHGFE]

private def termsR35 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R35.txt"

theorem rowR35_false {z : ℕ → ℝ} (hz : chartR35.Box z)
    (hf : ∀ f ∈ factorsR35, 0 ≤ (f.expr chartR35.coord chartR35.affine).eval (chartR35.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR35.map (Factor.expr chartR35.coord chartR35.affine)) termsR35
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
