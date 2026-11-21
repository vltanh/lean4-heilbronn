module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors
meta import Heilbronn.Common.DataReader

/-! The exact coordinate endpoints and fixed sums in the four rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsRTTm : List Factor := [
  .affine 0,
  .affine 1,
  .affine 17,
  .affine 3,
  .affine 4,
  .affine 10,
  .affine 27,
  .barycentric false true 8 9,
  .affine 6,
  .affine 8,
  .affine 25,
  .affine 31,
  .top true false 9 [8],
  .affine 18,
  .affine 32,
  .barycentric true true 8 9,
  .affine 30,
  .affine 24,
  .barycentric true false 8 9,
  .affine 35,
  .triangle (0,2,4) true [],
  .affine 2,
  .affine 36,
  .top true false 8 [],
  .affine 9,
  .affine 21,
  .affine 13,
  .affine 16,
  .side false true 7,
  .affine 5,
  .affine 12,
  .barycentric false false 8 9,
  .top false false 9 [8],
  .affine 20,
  .affine 23,
  .affine 28,
  .affine 34,
  .top false false 8 [],
  .affine 33,
  .side false false 7,
  .affine 22,
  .affine 14,
  .affine 19,
  .affine 7,
  .drop false 7 6,
  .affine 26,
  .affine 15,
  .triangle (0,2,4) true [5],
  .triangle (0,1,3) false [],
  .affine 29,
  .affine 11,
  .lower,
  .fan,
  .triangle (0,1,4) false [],
  .triangle (0,5,6) true [],
  .triangle (2,4,5) true [],
  .triangle (0,1,6) false [],
  .triangle (1,4,6) false [],
  .triangle (0,2,7) true [],
  .triangle (0,1,3) false [6],
  .triangle (1,4,7) false [],
  .triangle (2,3,7) false [],
  .triangle (2,5,7) false [],
  .triangle (3,5,7) true [],
  .triangle (1,4,8) false [],
  .triangle (3,4,8) false [],
  .triangle (1,2,9) true [],
  .triangle (1,4,9) false [],
  .triangle (0,8,9) true [],
  .triangle (3,7,9) false [],
  .triangle (0,3,6) true [],
  .triangle (3,8,9) false [],
  .triangle (2,7,8) true [],
  .triangle (2,7,9) true [],
  .top false true 9 [8],
  .top true true 9 [8],
  .quad (0,2,3,1) [5,6],
  .quad (1,3,9,4) [8]]

private def termsRTTm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSideTop/RTTm.txt"

def factorsRTTp : List Factor := [
  .affine 0,
  .affine 25,
  .affine 3,
  .top false false 8 [9],
  .affine 5,
  .affine 6,
  .barycentric false true 9 8,
  .affine 17,
  .side false true 7,
  .top true false 8 [9],
  .affine 18,
  .affine 23,
  .affine 21,
  .barycentric true true 9 8,
  .affine 1,
  .affine 2,
  .affine 4,
  .affine 26,
  .side false false 7,
  .affine 29,
  .top false false 9 [],
  .barycentric false false 9 8,
  .affine 7,
  .drop false 7 6,
  .triangle (0,1,3) false [],
  .barycentric true false 9 8,
  .affine 22,
  .affine 27,
  .top true false 9 [],
  .affine 16,
  .affine 24,
  .affine 28,
  .triangle (0,2,4) true [5],
  .triangle (0,1,3) false [6],
  .lower,
  .topCount,
  .triangle (0,1,4) false [],
  .triangle (0,2,7) true [],
  .triangle (2,3,7) false [],
  .triangle (1,4,8) false [],
  .triangle (1,4,9) false [],
  .triangle (0,2,4) true [],
  .triangle (2,3,9) true [],
  .triangle (3,4,9) false [],
  .triangle (0,8,9) true [],
  .triangle (3,7,8) false [],
  .triangle (3,8,9) true [],
  .triangle (4,8,9) false [],
  .triangle (3,4,8) false [9],
  .top false true 8 [9],
  .quad (1,3,8,4) [9]]

private def termsRTTp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSideTop/RTTp.txt"

def factorsTTLm : List Factor := [
  .affine 0,
  .affine 4,
  .top false false 7 [],
  .affine 1,
  .affine 6,
  .affine 2,
  .barycentric false true 7 8,
  .triangle (0,1,3) false [6],
  .top true false 8 [7],
  .affine 3,
  .affine 21,
  .affine 7,
  .barycentric true false 7 8,
  .affine 17,
  .affine 24,
  .affine 19,
  .affine 20,
  .affine 28,
  .drop true 9 5,
  .side true true 9,
  .triangle (0,2,4) true [],
  .affine 23,
  .top false false 8 [7],
  .affine 27,
  .affine 5,
  .affine 16,
  .top true false 7 [],
  .barycentric false false 7 8,
  .barycentric true true 7 8,
  .affine 18,
  .affine 8,
  .affine 31,
  .affine 22,
  .affine 26,
  .affine 29,
  .affine 25,
  .lower,
  .triangle (0,2,3) true [],
  .triangle (1,4,7) false [],
  .triangle (2,3,7) true [],
  .triangle (3,4,7) false [],
  .triangle (1,3,7) true [],
  .triangle (2,3,8) true [],
  .triangle (0,1,9) false [],
  .triangle (1,4,9) true [],
  .triangle (0,7,8) true [],
  .triangle (4,8,9) false [],
  .triangle (3,7,8) false [],
  .triangle (4,7,8) true [],
  .triangle (3,4,8) false [7],
  .top true true 8 [7],
  .quad (2,3,8,4) [7]]

private def termsTTLm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSideTop/TTLm.txt"

def factorsTTLp : List Factor := [
  .affine 0,
  .affine 3,
  .affine 4,
  .affine 19,
  .top false false 7 [8],
  .affine 6,
  .top true false 7 [8],
  .affine 17,
  .side true true 9,
  .affine 24,
  .affine 29,
  .barycentric true true 8 7,
  .barycentric false false 8 7,
  .side true false 9,
  .affine 1,
  .affine 7,
  .affine 2,
  .affine 8,
  .affine 9,
  .affine 16,
  .drop true 9 5,
  .affine 18,
  .affine 20,
  .top true false 8 [],
  .affine 27,
  .top false false 8 [],
  .affine 23,
  .affine 21,
  .triangle (0,1,3) false [6],
  .barycentric false true 8 7,
  .affine 5,
  .triangle (0,1,3) false [],
  .affine 22,
  .barycentric true false 8 7,
  .affine 25,
  .affine 28,
  .triangle (0,2,4) true [5],
  .triangle (0,2,4) true [],
  .lower,
  .affine 26,
  .triangle (0,2,3) true [],
  .triangle (2,3,7) true [],
  .triangle (2,3,8) true [],
  .triangle (3,4,8) false [],
  .triangle (1,3,8) true [],
  .triangle (0,1,9) false [],
  .triangle (1,4,9) true [],
  .triangle (1,3,9) true [],
  .triangle (0,7,8) true [],
  .triangle (4,7,9) false [],
  .triangle (4,8,9) false [],
  .triangle (4,7,8) false [],
  .triangle (1,8,9) true [],
  .triangle (2,7,8) true [],
  .top false true 7 [8],
  .top true true 7 [8],
  .quad (0,3,9,1) [6],
  .quad (2,3,7,4) [8],
  .quad (3,7,4,9) [8],
  .leftSupport]

private def termsTTLp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerSideTop/TTLp.txt"

def boundList : Row → List (ℚ × ℚ)
  | .RTTm => [(33/40,1), (347/500,841/1000), (437/1000,693/1000), (93/1000,63/125), (279/1000,131/200), (11/100,279/500), (93/1000,469/1000), (11/100,779/1000), (207/250,1), (11/100,39/100), (129/500,1), (27/50,1), (589/1000,1), (149/200,1)]
  | .RTTp => [(33/40,1), (347/500,841/1000), (437/1000,693/1000), (93/1000,63/125), (279/1000,131/200), (11/100,279/500), (93/1000,469/1000), (11/100,779/1000), (207/250,1), (11/100,39/100), (589/1000,1), (149/200,1), (129/500,1), (27/50,1)]
  | .TTLm => [(347/500,841/1000), (2063/2500,1), (93/1000,5037/10000), (4379/10000,1731/2500), (3317/10000,7789/10000), (93/1000,469/1000), (221/2000,5577/10000), (93/1000,131/200), (1351/2500,1), (323/1250,1), (1491/2000,1), (5893/10000,1), (221/2000,3891/10000), (8281/10000,1)]
  | .TTLp => [(347/500,841/1000), (33/40,1), (93/1000,63/125), (437/1000,693/1000), (331/1000,779/1000), (93/1000,469/1000), (11/100,279/500), (93/1000,131/200), (149/200,1), (589/1000,1), (27/50,1), (129/500,1), (11/100,39/100), (207/250,1)]

def bounds (r : Row) (i : ℕ) : ℚ × ℚ := (boundList r)[i]?.getD (0,1)

theorem width (r : Row) (i : ℕ) : (bounds r i).1 < (bounds r i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> cases r <;> decide +kernel
  · have hn : (boundList r)[i]? = none := List.getElem?_eq_none (by
      have h : (boundList r).length = 14 := by cases r <;> rfl
      rw [h]
      omega)
    simp [bounds,hn]

def factors : Row → List Factor
  | .RTTm => factorsRTTm
  | .RTTp => factorsRTTp
  | .TTLm => factorsTTLm
  | .TTLp => factorsTTLp

private def terms : Row → List (ℤ × List ℕ)
  | .RTTm => termsRTTm
  | .RTTp => termsRTTp
  | .TTLm => termsTTLm
  | .TTLp => termsTTLp

theorem row_false (r : Row) {z : ℕ → ℝ} (hb : Box (bounds r) z)
    (hn : ∀ f ∈ factors r, 0 ≤ (f.expr (bounds r)).eval (unitCoordinates (bounds r) z)) : False := by
  apply TableCertificate.row_false ((factors r).map (Factor.expr (bounds r))) (terms r)
    (by cases r <;> decide +kernel) (unitCoordinates (bounds r) z) (unit_mem hb (width r))
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
