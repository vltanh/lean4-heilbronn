module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 16 through 20. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartBCD5 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD5 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨6,0,2,3,8⟩ (orient 6 2 8 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsBCD5 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,4,8) false,
  .tri (0,6,7) true,
  .tri (0,6,9) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,7,8) false,
  .tri (1,8,9) true,
  .triOne (0,1,3) 9,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,8) true,
  .tri (2,6,8) false,
  .tri (3,4,5) true,
  .tri (3,6,8) false,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,5,8) true,
  .EL,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (6,7,8) true,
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
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,4) 1 4 false false,
  .UABCD,
  .triangleCap (0,1,4) (69/100)]

private def termsBCD5 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD5.txt"

theorem rowBCD5_false {z : ℕ → ℝ} (hz : chartBCD5.Box z)
    (hf : ∀ f ∈ factorsBCD5, 0 ≤ (f.expr chartBCD5.coord chartBCD5.affine).eval (chartBCD5.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD5.map (Factor.expr chartBCD5.coord chartBCD5.affine)) termsBCD5
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD6 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD6 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,0,false⟩,
  .plucker ⟨1,0,4,5,8⟩ (orient 1 5 8 false)]

def factorsBCD6 : List Factor := [
  .tri (0,1,6) true,
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,6,8) false,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,5) true,
  .tri (1,2,8) true,
  .tri (1,3,5) true,
  .tri (1,3,7) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,6,9) false,
  .tri (1,8,9) true,
  .triOne (0,2,5) 8,
  .triTwo (1,3,6),
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,5,8) true,
  .tri (3,6,8) true,
  .tri (3,7,8) false,
  .tri (3,8,9) true,
  .tri (4,5,6) true,
  .tri (4,8,9) false,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
  .tri (5,6,9) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .quadBoth (1,3,4,7),
  .spread (0,1,3,4) 1 4 false false]

private def termsBCD6 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD6.txt"

theorem rowBCD6_false {z : ℕ → ℝ} (hz : chartBCD6.Box z)
    (hf : ∀ f ∈ factorsBCD6, 0 ≤ (f.expr chartBCD6.coord chartBCD6.affine).eval (chartBCD6.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD6.map (Factor.expr chartBCD6.coord chartBCD6.affine)) termsBCD6
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD7 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD7 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨1,4,0,false⟩,
  .capacity ⟨1,5,0,false⟩]

def factorsBCD7 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,2,8) true,
  .tri (0,3,4) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,3,8) true,
  .tri (1,4,8) false,
  .tri (1,5,9) true,
  .tri (1,6,9) true,
  .triOne (0,1,6) 9,
  .triOne (1,2,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .tri (2,4,8) true,
  .tri (2,5,8) true,
  .tri (3,6,8) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,6,8) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .spread (0,1,3,4) 0 3 true false,
  .spread (0,1,3,5) 1 5 false false,
  .spread (0,1,3,6) 1 6 false false,
  .UABCD,
  .triangleCap (0,1,4) (69/100),
  .triangleCap (0,1,5) (69/100),
  .UBR,
  .UGHAB]

private def termsBCD7 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD7.txt"

theorem rowBCD7_false {z : ℕ → ℝ} (hz : chartBCD7.Box z)
    (hf : ∀ f ∈ factorsBCD7, 0 ≤ (f.expr chartBCD7.coord chartBCD7.affine).eval (chartBCD7.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD7.map (Factor.expr chartBCD7.coord chartBCD7.affine)) termsBCD7
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD8 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD8 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 true),
  .plucker ⟨6,0,1,2,9⟩ (orient 6 2 9 false),
  .capacity ⟨1,4,0,false⟩]

def factorsBCD8 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,4,5) true,
  .tri (0,5,6) true,
  .tri (0,6,7) true,
  .tri (0,7,9) false,
  .tri (1,2,3) true,
  .tri (1,2,9) true,
  .tri (1,3,9) true,
  .tri (1,4,8) false,
  .tri (1,6,9) true,
  .triOne (0,1,6) 9,
  .triOne (1,2,4) 8,
  .triOne (2,3,5) 8,
  .triOne (2,4,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (3,4,8) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (4,5,6) true,
  .tri (4,6,8) true,
  .EP,
  .tri (5,6,7) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .DEFGH,
  .quadBoth (0,1,2,4),
  .quadBoth (0,1,3,5),
  .spread (0,1,3,4) 1 4 false false]

private def termsBCD8 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD8.txt"

theorem rowBCD8_false {z : ℕ → ℝ} (hz : chartBCD8.Box z)
    (hf : ∀ f ∈ factorsBCD8, 0 ≤ (f.expr chartBCD8.coord chartBCD8.affine).eval (chartBCD8.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD8.map (Factor.expr chartBCD8.coord chartBCD8.affine)) termsBCD8
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def chartBCD9 : Chart := ⟨1,true,none,false,true,true⟩

def traceBCD9 : List ArcStep := [
  .plucker ⟨0,1,2,3,8⟩ (orient 0 2 8 true),
  .plucker ⟨1,0,5,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨1,0,5,8,9⟩ (orient 1 5 8 false),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,5,6,8⟩ (orient 2 6 8 false),
  .plucker ⟨2,1,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨3,0,1,5,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,1,7,9⟩ (orient 3 7 9 true),
  .capacity ⟨1,4,5,false⟩]

def factorsBCD9 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,9) true,
  .tri (0,3,9) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) false,
  .tri (1,4,9) true,
  .tri (1,5,9) false,
  .tri (1,8,9) true,
  .triTwo (1,3,5),
  .triOne (2,3,5) 8,
  .tri (2,3,6) true,
  .tri (2,3,8) true,
  .tri (2,4,8) true,
  .tri (2,5,8) false,
  .tri (2,6,7) true,
  .tri (3,5,8) true,
  .tri (3,7,8) false,
  .tri (4,6,9) true,
  .tri (4,8,9) false,
  .EP,
  .tri (5,6,7) true,
  .tri (5,6,8) true,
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
  .affine 40,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .spread (0,1,3,4) 0 3 true false,
  .spread (1,2,4,5) 2 5 false false,
  .SUP]

private def termsBCD9 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/BCD9.txt"

theorem rowBCD9_false {z : ℕ → ℝ} (hz : chartBCD9.Box z)
    (hf : ∀ f ∈ factorsBCD9, 0 ≤ (f.expr chartBCD9.coord chartBCD9.affine).eval (chartBCD9.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsBCD9.map (Factor.expr chartBCD9.coord chartBCD9.affine)) termsBCD9
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
