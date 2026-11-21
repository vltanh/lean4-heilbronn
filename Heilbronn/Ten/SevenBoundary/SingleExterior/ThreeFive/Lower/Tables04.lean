module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 16 through 20. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartR16 : Chart := ⟨1,false,none,false,false,false⟩

def traceR16 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,6,7,8⟩ (orient 3 6 8 true),
  .plucker ⟨3,1,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,1,7,8,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,0,false⟩,
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false),
  .plucker ⟨2,1,6,7,9⟩ (orient 2 6 9 true)]

def factorsR16 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,9) true,
  .tri (0,3,8) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,8) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (2,3,7) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (3,4,8) true,
  .tri (3,7,8) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) false,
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
  .affine 35,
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
  .quadBoth (0,1,3,7)]

private def termsR16 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R16.txt"

theorem rowR16_false {z : ℕ → ℝ} (hz : chartR16.Box z)
    (hf : ∀ f ∈ factorsR16, 0 ≤ (f.expr chartR16.coord chartR16.affine).eval (chartR16.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR16.map (Factor.expr chartR16.coord chartR16.affine)) termsR16
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR17 : Chart := ⟨1,false,none,true,false,false⟩

def traceR17 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsR17 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,4,8) false,
  .tri (0,4,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triTwo (0,3,4),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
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
  .pairBL,
  .AHGFE,
  .SUP]

private def termsR17 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R17.txt"

theorem rowR17_false {z : ℕ → ℝ} (hz : chartR17.Box z)
    (hf : ∀ f ∈ factorsR17, 0 ≤ (f.expr chartR17.coord chartR17.affine).eval (chartR17.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR17.map (Factor.expr chartR17.coord chartR17.affine)) termsR17
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR18 : Chart := ⟨1,false,none,true,false,false⟩

def traceR18 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .capacity ⟨1,4,0,false⟩]

def factorsR18 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) true,
  .tri (0,4,8) false,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,4) 9,
  .triTwo (0,3,4),
  .triOne (2,3,5) 8,
  .tri (2,3,8) true,
  .tri (2,5,8) false,
  .tri (3,5,8) true,
  .tri (3,8,9) true,
  .tri (4,5,8) true,
  .tri (4,6,7) true,
  .tri (4,7,8) true,
  .tri (4,8,9) false,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 14,
  .affine 15,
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

private def termsR18 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R18.txt"

theorem rowR18_false {z : ℕ → ℝ} (hz : chartR18.Box z)
    (hf : ∀ f ∈ factorsR18, 0 ≤ (f.expr chartR18.coord chartR18.affine).eval (chartR18.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR18.map (Factor.expr chartR18.coord chartR18.affine)) termsR18
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR19 : Chart := ⟨1,false,none,false,false,false⟩

def traceR19 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 5 8 false),
  .plucker ⟨2,0,4,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨4,0,1,2,8⟩ (orient 4 1 8 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true)]

def factorsR19 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,3) true,
  .tri (0,3,8) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .triOne (0,1,4) 9,
  .triOne (2,3,4) 8,
  .triOne (2,3,5) 8,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) false,
  .tri (2,5,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,6,7) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,6,7) true,
  .EL,
  .EP,
  .occupiedEar .CDE 8,
  .tri (5,6,7) true,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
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
  .quadBoth (0,1,3,4),
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,4) 1 4 false false,
  .SUP,
  .UCDEF,
  .UGHAB]

private def termsR19 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R19.txt"

theorem rowR19_false {z : ℕ → ℝ} (hz : chartR19.Box z)
    (hf : ∀ f ∈ factorsR19, 0 ≤ (f.expr chartR19.coord chartR19.affine).eval (chartR19.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR19.map (Factor.expr chartR19.coord chartR19.affine)) termsR19
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartR20 : Chart := ⟨1,false,none,true,false,false⟩

def traceR20 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨6,0,2,3,8⟩ (orient 6 2 8 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsR20 : List Factor := [
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,2,9) true,
  .tri (0,3,9) false,
  .tri (0,5,7) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,3) 9,
  .triOne (0,2,3) 9,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,7,8) false,
  .tri (2,8,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,6,8) false,
  .tri (3,7,8) false,
  .tri (3,7,9) true,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .tri (4,5,9) true,
  .tri (4,6,7) true,
  .tri (4,8,9) false,
  .chain ![2,3,4,5,1] false (121/250),
  .chain ![4,5,0,2,3] true (121/250),
  .chain ![4,6,7,0,1] true (69/100),
  .chain ![5,6,7,0,1] true (69/100),
  .chain ![7,1,2,4,6] false (93/125),
  .tri (5,6,7) true,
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
  .pairBL,
  .ABCDE,
  .AHGFE,
  .DEFGH,
  .spread (0,1,3,4) 0 3 true false]

private def termsR20 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Lower/R20.txt"

theorem rowR20_false {z : ℕ → ℝ} (hz : chartR20.Box z)
    (hf : ∀ f ∈ factorsR20, 0 ≤ (f.expr chartR20.coord chartR20.affine).eval (chartR20.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsR20.map (Factor.expr chartR20.coord chartR20.affine)) termsR20
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
