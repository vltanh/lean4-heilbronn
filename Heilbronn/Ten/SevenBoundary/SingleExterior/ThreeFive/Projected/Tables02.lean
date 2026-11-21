module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 6 through 10. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartABC6 : Chart := ⟨0,true,none,false,true,true⟩

def traceABC6 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .capacity ⟨7,2,3,true⟩,
  .plucker ⟨2,0,6,7,9⟩ (orient 2 6 9 true)]

def factorsABC6 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,3) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,8,9) true,
  .tri (1,6,9) false,
  .tri (1,7,9) false,
  .triTwo (0,2,5),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (5,6,7) true,
  .tri (6,7,9) true,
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
  .AHGFE,
  .triangleCap (1,4,5) (69/100),
  .triangleCap (2,3,7) (69/100)]

private def termsABC6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/ABC6.txt"

theorem rowABC6_false {z : ℕ → ℝ} (hz : chartABC6.Box z)
    (hf : ∀ f ∈ factorsABC6, 0 ≤ (f.expr chartABC6.coord chartABC6.affine).eval (chartABC6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsABC6.map (Factor.expr chartABC6.coord chartABC6.affine)) termsABC6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartABC7 : Chart := ⟨0,true,none,false,true,true⟩

def traceABC7 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .capacity ⟨6,2,3,true⟩,
  .capacity ⟨7,2,3,true⟩]

def factorsABC7 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,6) true,
  .tri (0,5,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,8) true,
  .tri (1,3,9) true,
  .tri (1,6,9) false,
  .tri (1,7,9) false,
  .tri (1,8,9) true,
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,7) true,
  .tri (2,5,8) false,
  .tri (2,7,9) true,
  .tri (3,4,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (5,6,7) true,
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
  .AHGFE,
  .spread (0,2,3,5) 0 3 false false,
  .spread (0,2,3,7) 2 7 false false]

private def termsABC7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/ABC7.txt"

theorem rowABC7_false {z : ℕ → ℝ} (hz : chartABC7.Box z)
    (hf : ∀ f ∈ factorsABC7, 0 ≤ (f.expr chartABC7.coord chartABC7.affine).eval (chartABC7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsABC7.map (Factor.expr chartABC7.coord chartABC7.affine)) termsABC7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartABC8 : Chart := ⟨0,true,none,false,true,true⟩

def traceABC8 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨7,2,3,true⟩]

def factorsABC8 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,4) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (0,8,9) true,
  .tri (1,2,8) true,
  .tri (1,5,9) true,
  .tri (1,6,9) true,
  .tri (1,7,9) false,
  .triOne (0,1,6) 9,
  .triOne (1,2,7) 9,
  .triOne (1,6,7) 9,
  .triOne (2,3,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) false,
  .tri (2,6,9) true,
  .tri (2,7,9) true,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) true,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,6,9) true,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (6,7,8) true,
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
  .AHGFE,
  .DEFGH,
  .spread (0,2,3,6) 0 3 false false,
  .spread (0,2,3,6) 2 6 false false,
  .spread (0,2,3,7) 2 7 false false,
  .UCDEF,
  .triangleCap (2,3,7) (69/100),
  .UEFGH]

private def termsABC8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/ABC8.txt"

theorem rowABC8_false {z : ℕ → ℝ} (hz : chartABC8.Box z)
    (hf : ∀ f ∈ factorsABC8, 0 ≤ (f.expr chartABC8.coord chartABC8.affine).eval (chartABC8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsABC8.map (Factor.expr chartABC8.coord chartABC8.affine)) termsABC8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartABC9 : Chart := ⟨0,true,none,false,true,true⟩

def traceABC9 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,6,8,9⟩ (orient 2 6 9 true),
  .capacity ⟨7,2,6,true⟩]

def factorsABC9 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,6) true,
  .tri (0,3,5) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,5,7) true,
  .tri (0,6,9) false,
  .tri (0,7,8) false,
  .tri (0,8,9) true,
  .tri (1,3,5) true,
  .tri (1,4,9) true,
  .tri (1,6,9) true,
  .tri (1,7,9) false,
  .tri (1,8,9) true,
  .triOne (0,1,6) 9,
  .triTwo (0,2,6),
  .triOne (2,3,7) 8,
  .tri (2,3,4) true,
  .tri (2,4,5) true,
  .tri (2,4,7) true,
  .tri (2,6,8) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (2,8,9) true,
  .tri (3,4,8) true,
  .tri (4,5,6) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (6,7,9) true,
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
  .DEFGH,
  .quadBoth (0,2,3,6),
  .spread (0,2,3,7) 0 3 false false,
  .spread (1,2,6,7) 1 6 false false,
  .triangleCap (2,3,7) (69/100),
  .triangleCap (2,6,7) (69/100)]

private def termsABC9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/ABC9.txt"

theorem rowABC9_false {z : ℕ → ℝ} (hz : chartABC9.Box z)
    (hf : ∀ f ∈ factorsABC9, 0 ≤ (f.expr chartABC9.coord chartABC9.affine).eval (chartABC9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsABC9.map (Factor.expr chartABC9.coord chartABC9.affine)) termsABC9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartABC10 : Chart := ⟨0,true,none,false,true,true⟩

def traceABC10 : List ArcStep := [
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨7,2,3,true⟩]

def factorsABC10 : List Factor := [
  .tri (0,1,3) true,
  .tri (0,1,5) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,3,8) false,
  .tri (0,4,9) true,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,8) true,
  .tri (1,6,9) true,
  .tri (1,7,9) false,
  .tri (1,8,9) true,
  .triOne (0,1,6) 9,
  .triOne (1,6,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,4,9) true,
  .tri (2,5,8) true,
  .tri (2,6,8) false,
  .tri (2,6,9) true,
  .tri (2,7,8) false,
  .tri (2,7,9) true,
  .tri (3,4,5) true,
  .tri (3,4,8) true,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (5,6,7) true,
  .tri (5,8,9) false,
  .tri (6,7,8) true,
  .tri (6,7,9) true,
  .tri (7,8,9) false,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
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
  .ABCDE,
  .DEFGH,
  .spread (0,2,3,6) 2 6 false false,
  .spread (0,2,3,7) 0 3 false false,
  .UEFGH]

private def termsABC10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/ABC10.txt"

theorem rowABC10_false {z : ℕ → ℝ} (hz : chartABC10.Box z)
    (hf : ∀ f ∈ factorsABC10, 0 ≤ (f.expr chartABC10.coord chartABC10.affine).eval (chartABC10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsABC10.map (Factor.expr chartABC10.coord chartABC10.affine)) termsABC10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
