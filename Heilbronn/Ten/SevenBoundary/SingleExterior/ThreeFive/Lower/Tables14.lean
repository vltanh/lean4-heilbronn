module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 66 through 70. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR66 : Chart := ⟨4,false,none,false,false,false⟩

def traceR66 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨6,0,1,3,8⟩ (orient 6 0 8 true),
  .capacity ⟨3,6,2,true⟩]

def factorsR66 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,9) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (1,4,8) true,
  .tri (1,5,7) true,
  .tri (1,8,9) false,
  .triOne (0,3,6) 8,
  .triOne (2,3,5) 9,
  .triTwo (2,4,6),
  .triTwo (3,5,7),
  .tri (2,3,9) true,
  .triOne (4,5,7) 8,
  .triOne (4,6,7) 8,
  .tri (2,4,9) true,
  .tri (2,5,8) true,
  .tri (2,5,9) false,
  .tri (2,6,8) false,
  .tri (2,8,9) false,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,8) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,7,8) false,
  .EL,
  .tri (4,8,9) true,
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
  .quadBoth (2,4,5,6),
  .spread (2,3,5,6) 2 5 true false,
  .spread (2,3,5,6) 3 6 true false,
  .spread (2,4,5,7) 4 7 false false,
  .spread (3,4,6,7) 4 7 false false,
  .UBR,
  .UCDEF,
  .triangleCap (3,6,7) (69/100)]

private def termsR66 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R66.txt"

theorem rowR66_false {z : ℕ → ℝ} (hz : chartR66.Box z)
    (hf : ∀ f ∈ factorsR66, 0 ≤ (f.expr chartR66.coord chartR66.affine).eval (chartR66.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR66.map (Factor.expr chartR66.coord chartR66.affine)) termsR66
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR67 : Chart := ⟨4,false,none,false,false,false⟩

def traceR67 : List ArcStep := [
  .plucker ⟨0,1,4,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,7,8⟩ (orient 4 0 8 false),
  .plucker ⟨5,0,1,2,9⟩ (orient 5 1 9 true),
  .plucker ⟨6,0,1,2,8⟩ (orient 6 0 8 true),
  .capacity ⟨3,6,7,true⟩]

def factorsR67 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,6,8) false,
  .triOne (2,3,5) 9,
  .triOne (3,5,6) 9,
  .triTwo (3,5,7),
  .tri (2,3,9) true,
  .tri (2,4,9) true,
  .tri (2,5,9) false,
  .tri (2,6,8) true,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,7,8) false,
  .EL,
  .tri (4,8,9) true,
  .EP,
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
  .HABCD,
  .spread (2,4,5,7) 2 5 true false,
  .spread (3,4,6,7) 4 7 false false,
  .UCDEF]

private def termsR67 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R67.txt"

theorem rowR67_false {z : ℕ → ℝ} (hz : chartR67.Box z)
    (hf : ∀ f ∈ factorsR67, 0 ≤ (f.expr chartR67.coord chartR67.affine).eval (chartR67.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR67.map (Factor.expr chartR67.coord chartR67.affine)) termsR67
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR68 : Chart := ⟨6,false,none,false,false,false⟩

def traceR68 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨4,0,1,6,9⟩ (orient 4 0 9 false),
  .plucker ⟨4,0,6,7,9⟩ (orient 4 7 9 false),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,2,4,9⟩ (orient 6 2 9 true),
  .plucker ⟨6,0,3,4,9⟩ (orient 6 3 9 true),
  .plucker ⟨7,0,3,4,9⟩ (orient 7 3 9 true),
  .capacity ⟨5,0,1,true⟩]

def factorsR68 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,8) true,
  .tri (0,4,6) true,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,5,9) true,
  .tri (1,8,9) false,
  .triOne (0,1,5) 8,
  .triOne (2,5,6) 9,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .triOne (4,5,6) 9,
  .triOne (4,5,7) 9,
  .tri (3,4,5) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,6,9) false,
  .tri (4,7,9) false,
  .ER,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .HABCD,
  .quadBoth (0,1,5,6),
  .quadBoth (0,1,5,7)]

private def termsR68 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R68.txt"

theorem rowR68_false {z : ℕ → ℝ} (hz : chartR68.Box z)
    (hf : ∀ f ∈ factorsR68, 0 ≤ (f.expr chartR68.coord chartR68.affine).eval (chartR68.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR68.map (Factor.expr chartR68.coord chartR68.affine)) termsR68
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR69 : Chart := ⟨6,false,none,true,false,false⟩

def traceR69 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 6 8 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,1,6,8,9⟩ (orient 2 6 8 true),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 3 9 false),
  .plucker ⟨7,0,1,2,8⟩ (orient 7 2 8 false),
  .plucker ⟨7,0,1,3,8⟩ (orient 7 3 8 false),
  .capacity ⟨5,0,1,true⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true)]

def factorsR69 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,8) true,
  .tri (0,4,9) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,2,9) true,
  .tri (1,4,9) true,
  .tri (1,5,9) true,
  .tri (1,6,7) true,
  .tri (1,6,8) true,
  .tri (1,6,9) false,
  .tri (1,7,8) true,
  .tri (1,8,9) false,
  .triOne (0,1,7) 8,
  .triOne (2,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,6) true,
  .tri (2,6,9) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,7,8) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .occupiedEar .ABH 8,
  .tri (4,8,9) false,
  .chain ![0,1,2,3,5] false (69/100),
  .chain ![1,5,6,7,0] true (121/250),
  .chain ![3,6,7,0,2] false (69/100),
  .chain ![4,5,0,1,2] false (93/125),
  .chain ![4,6,0,2,3] false (837/1000),
  .chain ![6,7,0,2,3] false (69/100),
  .chain ![7,1,2,4,6] true (93/125),
  .tri (5,6,7) true,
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
  .pairBL,
  .AHGFE,
  .quadBoth (0,1,2,6),
  .spread (0,1,5,6) 0 5 false false,
  .triangleCap (0,1,4) (69/100)]

private def termsR69 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R69.txt"

theorem rowR69_false {z : ℕ → ℝ} (hz : chartR69.Box z)
    (hf : ∀ f ∈ factorsR69, 0 ≤ (f.expr chartR69.coord chartR69.affine).eval (chartR69.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR69.map (Factor.expr chartR69.coord chartR69.affine)) termsR69
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR70 : Chart := ⟨6,false,none,true,false,false⟩

def traceR70 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,1,6,8,9⟩ (orient 2 6 8 true),
  .plucker ⟨4,1,6,7,8⟩ (orient 4 6 8 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 3 9 false),
  .capacity ⟨5,0,1,true⟩,
  .capacity ⟨7,2,6,false⟩,
  .plucker ⟨0,1,4,5,9⟩ (orient 0 4 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR70 : List Factor := [
  .tri (0,1,8) true,
  .tri (0,5,8) false,
  .tri (0,5,9) true,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,5,8) true,
  .tri (1,6,9) false,
  .tri (1,7,8) false,
  .tri (1,8,9) false,
  .triOne (0,5,7) 9,
  .triOne (1,2,7) 8,
  .triTwo (1,5,7),
  .tri (2,3,4) true,
  .tri (2,6,9) true,
  .tri (2,7,8) true,
  .tri (3,4,5) true,
  .tri (3,6,9) true,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,6,9) true,
  .tri (4,8,9) false,
  .chain ![2,3,4,5,6] false (69/100),
  .chain ![5,6,7,0,4] true (69/100),
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,7,9) true,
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
  .DEFGH,
  .quadBoth (0,1,5,6),
  .quadBoth (1,2,5,7),
  .triangleCap (0,1,4) (69/100),
  .triangleCap (3,6,7) (69/100),
  .UGHAB]

private def termsR70 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R70.txt"

theorem rowR70_false {z : ℕ → ℝ} (hz : chartR70.Box z)
    (hf : ∀ f ∈ factorsR70, 0 ≤ (f.expr chartR70.coord chartR70.affine).eval (chartR70.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR70.map (Factor.expr chartR70.coord chartR70.affine)) termsR70
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
