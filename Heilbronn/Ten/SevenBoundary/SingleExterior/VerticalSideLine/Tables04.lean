module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed sums from the AH/DE line class, rows 16 through 20. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open ArcFactors (Factor)
open Cover SignTrace

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def traceR16 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨1,0,4,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 0 9 true),
  .plucker ⟨5,0,2,3,9⟩ (orient 5 2 9 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR16 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,8) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,9) false,
  .tri (1,5,8) true,
  .triOne (0,1,5) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,7,8) true,
  .tri (3,4,9) true,
  .tri (3,5,9) false,
  .tri (4,5,6) true,
  .tri (4,8,9) true,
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
  .affine 39,
  .affine 4,
  .affine 40,
  .affine 41,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .spread (0,3,4,5) 3 5 true false]

private def termsR16 : List (ℤ × List ℕ) := term_rows% "../../../Data/VerticalSideLine/R16.txt"

theorem rowR16_false {z : ℕ → ℝ} (hz : Box false z)
    (hf : ∀ f ∈ factorsR16, 0 ≤ (f.expr (coord false) (affine false)).eval (unitCoordinates false z)) : False := by
  apply TableCertificate.row_false (factorsR16.map (Factor.expr (coord false) (affine false))) termsR16
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def traceR17 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨1,0,4,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 0 9 true),
  .plucker ⟨6,0,2,3,9⟩ (orient 6 2 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR17 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,4,8) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,9) false,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,7,8) true,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,9) false,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (6,7,8) true,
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
  .affine 41,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .quadOne (1,2,3,4) 9,
  .quadOne (2,3,5,6) 9]

private def termsR17 : List (ℤ × List ℕ) := term_rows% "../../../Data/VerticalSideLine/R17.txt"

theorem rowR17_false {z : ℕ → ℝ} (hz : Box false z)
    (hf : ∀ f ∈ factorsR17, 0 ≤ (f.expr (coord false) (affine false)).eval (unitCoordinates false z)) : False := by
  apply TableCertificate.row_false (factorsR17.map (Factor.expr (coord false) (affine false))) termsR17
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def traceR18 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨1,0,4,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨1,0,6,7,8⟩ (orient 1 7 8 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 0 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR18 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,3,8) true,
  .tri (0,5,8) false,
  .tri (0,6,7) true,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,8) true,
  .tri (1,4,9) false,
  .tri (1,6,8) false,
  .tri (1,7,8) false,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,7,8) true,
  .tri (3,4,9) true,
  .tri (3,5,6) true,
  .tri (3,5,9) true,
  .tri (3,6,9) true,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,8,9) true,
  .chain ![3,5,6,7,2] true (69/100),
  .chain ![6,7,0,4,5] true (157/250),
  .tri (5,6,7) true,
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
  .affine 40,
  .affine 41,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .spread (1,3,4,7) 1 4 true false,
  .triangleCap (2,3,6) (69/100)]

private def termsR18 : List (ℤ × List ℕ) := term_rows% "../../../Data/VerticalSideLine/R18.txt"

theorem rowR18_false {z : ℕ → ℝ} (hz : Box false z)
    (hf : ∀ f ∈ factorsR18, 0 ≤ (f.expr (coord false) (affine false)).eval (unitCoordinates false z)) : False := by
  apply TableCertificate.row_false (factorsR18.map (Factor.expr (coord false) (affine false))) termsR18
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def traceR19 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨1,0,4,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨1,0,5,6,8⟩ (orient 1 5 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,5,6,9⟩ (orient 2 6 9 false),
  .plucker ⟨2,0,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 0 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR19 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,8) true,
  .tri (0,5,8) false,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,4,9) false,
  .tri (1,6,8) true,
  .triOne (0,1,6) 8,
  .triOne (2,3,5) 9,
  .tri (2,3,8) true,
  .tri (2,3,9) true,
  .tri (2,5,9) false,
  .tri (2,7,8) true,
  .tri (3,4,9) true,
  .tri (3,5,9) true,
  .tri (3,6,9) true,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .triangleCap (5,6,7) (121/250),
  .tri (4,5,6) true,
  .tri (4,8,9) true,
  .chain ![2,4,5,0,1] true (121/250),
  .chain ![4,5,6,7,1] false (69/100),
  .chain ![5,6,7,0,4] true (69/100),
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
  .affine 41,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .HABCD,
  .quadOne (0,1,2,7) 8,
  .quadOne (0,1,5,6) 8,
  .quadOne (1,2,3,4) 9,
  .quadOne (2,3,5,6) 9,
  .quadOne (3,4,6,7) 9,
  .quadOne (3,4,6,8) 9]

private def termsR19 : List (ℤ × List ℕ) := term_rows% "../../../Data/VerticalSideLine/R19.txt"

theorem rowR19_false {z : ℕ → ℝ} (hz : Box false z)
    (hf : ∀ f ∈ factorsR19, 0 ≤ (f.expr (coord false) (affine false)).eval (unitCoordinates false z)) : False := by
  apply TableCertificate.row_false (factorsR19.map (Factor.expr (coord false) (affine false))) termsR19
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

def traceR20 : List ArcStep := [
  .plucker ⟨0,1,5,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,4,5,9⟩ (orient 1 5 9 false),
  .plucker ⟨1,0,4,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨1,0,5,6,8⟩ (orient 1 5 8 true),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,4,5,9⟩ (orient 2 4 9 true),
  .plucker ⟨2,0,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,6,9⟩ (orient 3 5 9 true),
  .plucker ⟨4,0,1,2,9⟩ (orient 4 0 9 true),
  .plucker ⟨7,0,2,3,8⟩ (orient 7 3 8 false)]

def factorsR20 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,5,8) false,
  .tri (0,6,8) false,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,3,9) true,
  .tri (1,4,9) false,
  .tri (1,5,8) true,
  .tri (1,6,8) true,
  .triOne (0,1,6) 8,
  .tri (2,3,4) true,
  .tri (2,3,9) true,
  .tri (2,5,9) true,
  .tri (2,7,8) true,
  .tri (3,6,9) true,
  .tri (3,7,9) false,
  .tri (3,8,9) false,
  .tri (4,5,6) true,
  .tri (4,5,9) true,
  .tri (4,8,9) true,
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (6,7,8) true,
  .tri (7,8,9) true,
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
  .affine 40,
  .affine 41,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .quadOne (0,1,2,7) 8]

private def termsR20 : List (ℤ × List ℕ) := term_rows% "../../../Data/VerticalSideLine/R20.txt"

theorem rowR20_false {z : ℕ → ℝ} (hz : Box false z)
    (hf : ∀ f ∈ factorsR20, 0 ≤ (f.expr (coord false) (affine false)).eval (unitCoordinates false z)) : False := by
  apply TableCertificate.row_false (factorsR20.map (Factor.expr (coord false) (affine false))) termsR20
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
