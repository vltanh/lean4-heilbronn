module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 76 through 80. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR76 : Chart := ⟨6,false,none,true,false,false⟩

def traceR76 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsR76 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,5,9) true,
  .tri (1,6,7) true,
  .tri (1,6,8) true,
  .tri (1,7,8) false,
  .triTwo (0,3,6),
  .triOne (0,4,7) 9,
  .triTwo (1,5,7),
  .triOne (1,6,7) 8,
  .tri (2,3,4) true,
  .tri (2,6,8) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,4,5) true,
  .tri (3,6,9) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,7,9) true,
  .tri (4,8,9) false,
  .ER,
  .chain ![3,5,0,1,2] true (121/250),
  .chain ![5,1,2,3,4] true (157/250),
  .chain ![7,2,3,5,6] false (69/100),
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBR,
  .ABCDE,
  .AHGFE,
  .quadBoth (0,1,3,6),
  .quadBoth (0,1,4,7),
  .quadBoth (0,3,6,7),
  .quadBoth (1,5,6,7),
  .spread (0,1,5,6) 1 6 true false,
  .triangleCap (0,1,5) (69/100),
  .triangleCap (2,3,7) (69/100),
  .UGHAB]

private def termsR76 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R76.txt"

theorem rowR76_false {z : ℕ → ℝ} (hz : chartR76.Box z)
    (hf : ∀ f ∈ factorsR76, 0 ≤ (f.expr chartR76.coord chartR76.affine).eval (chartR76.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR76.map (Factor.expr chartR76.coord chartR76.affine)) termsR76
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR77 : Chart := ⟨6,false,none,false,false,false⟩

def traceR77 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .capacity ⟨4,0,1,true⟩,
  .capacity ⟨5,0,1,true⟩]

def factorsR77 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,6,8) true,
  .tri (1,8,9) false,
  .triOne (0,4,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (3,6,9) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,7,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .spread (0,1,3,6) 0 3 false false,
  .spread (0,1,5,6) 0 5 false false,
  .spread (0,1,5,6) 1 6 true false,
  .triangleCap (2,3,7) (69/100)]

private def termsR77 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R77.txt"

theorem rowR77_false {z : ℕ → ℝ} (hz : chartR77.Box z)
    (hf : ∀ f ∈ factorsR77, 0 ≤ (f.expr chartR77.coord chartR77.affine).eval (chartR77.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR77.map (Factor.expr chartR77.coord chartR77.affine)) termsR77
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR78 : Chart := ⟨6,false,none,false,false,false⟩

def traceR78 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsR78 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,3,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,3,7) true,
  .tri (1,3,8) true,
  .tri (1,5,8) true,
  .tri (1,5,9) true,
  .tri (1,6,8) true,
  .tri (1,6,9) false,
  .triOne (0,1,3) 8,
  .triOne (2,4,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .triOne (4,5,7) 9,
  .triOne (4,6,7) 9,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,4,9) true,
  .tri (4,5,6) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .BCDEF,
  .DEFGH,
  .quadBoth (0,1,5,6),
  .spread (0,1,4,6) 0 4 false false,
  .spread (0,1,5,6) 0 5 false false,
  .spread (0,1,5,6) 1 6 true false]

private def termsR78 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R78.txt"

theorem rowR78_false {z : ℕ → ℝ} (hz : chartR78.Box z)
    (hf : ∀ f ∈ factorsR78, 0 ≤ (f.expr chartR78.coord chartR78.affine).eval (chartR78.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR78.map (Factor.expr chartR78.coord chartR78.affine)) termsR78
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR79 : Chart := ⟨6,false,none,false,false,false⟩

def traceR79 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,4,8,9⟩ (orient 0 4 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,4,true⟩]

def factorsR79 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,3,8) true,
  .tri (0,4,6) true,
  .tri (0,4,8) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,5,9) true,
  .tri (1,6,8) true,
  .tri (1,8,9) false,
  .triOne (0,1,5) 8,
  .triTwo (0,4,6),
  .triOne (0,5,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .triOne (4,5,7) 9,
  .triOne (4,6,7) 9,
  .tri (2,5,7) true,
  .tri (2,6,9) false,
  .tri (2,8,9) false,
  .tri (3,5,9) true,
  .tri (3,6,7) true,
  .tri (4,6,9) true,
  .tri (4,7,8) true,
  .tri (4,7,9) false,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .quadBoth (0,1,5,6),
  .quadBoth (0,1,5,7),
  .quadBoth (0,4,5,7),
  .spread (0,1,5,6) 1 6 true false,
  .spread (0,2,5,6) 2 6 true false,
  .spread (0,4,5,7) 4 7 true false,
  .UGHAB]

private def termsR79 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R79.txt"

theorem rowR79_false {z : ℕ → ℝ} (hz : chartR79.Box z)
    (hf : ∀ f ∈ factorsR79, 0 ≤ (f.expr chartR79.coord chartR79.affine).eval (chartR79.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR79.map (Factor.expr chartR79.coord chartR79.affine)) termsR79
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR80 : Chart := ⟨6,false,none,false,false,false⟩

def traceR80 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,1,6,8⟩ (orient 4 6 8 true),
  .plucker ⟨4,0,1,7,9⟩ (orient 4 0 9 false),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 2 8 false),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsR80 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,3,8) true,
  .tri (0,4,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,5,8) true,
  .tri (1,6,8) true,
  .tri (1,6,9) false,
  .tri (1,8,9) false,
  .triOne (0,5,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .triOne (4,5,7) 9,
  .triOne (4,6,7) 9,
  .tri (2,6,9) false,
  .tri (3,4,5) true,
  .tri (3,8,9) false,
  .tri (4,5,9) true,
  .tri (4,6,9) true,
  .tri (4,7,9) false,
  .ER,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .BCDEF,
  .DEFGH,
  .quadBoth (0,1,5,7),
  .spread (0,1,4,6) 0 4 false false,
  .spread (0,1,5,6) 0 5 false false,
  .spread (0,1,5,6) 1 6 true false,
  .triangleCap (0,1,4) (69/100),
  .UCDEF,
  .triangleCap (2,3,6) (69/100)]

private def termsR80 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R80.txt"

theorem rowR80_false {z : ℕ → ℝ} (hz : chartR80.Box z)
    (hf : ∀ f ∈ factorsR80, 0 ≤ (f.expr chartR80.coord chartR80.affine).eval (chartR80.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR80.map (Factor.expr chartR80.coord chartR80.affine)) termsR80
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
