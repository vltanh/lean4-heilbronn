module

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Factors
meta import Heilbronn.Common.DataReader

/-! The two fixed contradictions and their sign traces. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Cert Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def traceR1 : List (Plucker × SFact) := [
  (⟨2,0,1,4,9⟩, orient 2 0 9 false),
  (⟨2,0,1,6,8⟩, orient 2 0 8 false),
  (⟨2,0,4,5,9⟩, orient 2 5 9 false),
  (⟨2,0,4,6,9⟩, orient 2 6 9 false),
  (⟨2,0,4,8,9⟩, orient 2 8 9 false),
  (⟨2,1,4,7,6⟩, orient 2 4 7 true),
  (⟨2,1,4,7,9⟩, orient 2 7 9 false),
  (⟨2,1,5,7,6⟩, orient 2 5 7 true),
  (⟨2,1,7,6,8⟩, orient 2 7 8 false),
  (⟨4,0,2,3,9⟩, orient 4 0 9 true),
  (⟨4,0,3,6,9⟩, orient 4 6 9 true),
  (⟨4,1,2,3,9⟩, orient 4 1 9 true),
  (⟨4,2,3,7,9⟩, orient 4 7 9 true),
  (⟨4,2,3,8,9⟩, orient 4 8 9 true),
  (⟨5,0,2,3,9⟩, orient 5 0 9 true),
  (⟨5,1,2,3,9⟩, orient 5 1 9 true),
  (⟨5,2,3,4,7⟩, orient 5 3 7 false),
  (⟨5,2,3,7,9⟩, orient 5 7 9 true),
  (⟨7,2,3,5,6⟩, orient 7 3 6 true),
  (⟨7,2,4,5,6⟩, orient 7 4 6 true),
  (⟨7,2,4,6,9⟩, orient 7 6 9 false),
  (⟨6,0,1,2,8⟩, orient 6 1 8 true),
  (⟨6,0,1,2,9⟩, orient 6 1 9 true),
  (⟨6,0,2,7,8⟩, orient 6 7 8 true)]

def factorsR1 : List Factor := [
  .triangle (0,1,2) true,
  .triangle (0,1,7) true,
  .triangle (0,1,6) true,
  .triangle (1,2,3) true,
  .triangle (1,2,9) true,
  .earArea,
  .triangle (2,3,9) true,
  .triangle (2,4,9) false,
  .triangle (2,7,6) false,
  .triangle (3,4,9) true,
  .triangle (3,5,9) true,
  .triangle (4,5,6) true,
  .earLower,
  .earRight,
  .affine 0,
  .affine 10,
  .affine 11,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 2,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9]

private def termsR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/HeptagonOneEar/R1.txt"

theorem rowR1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ f ∈ factorsR1, 0 ≤ f.expr.eval z) : False := by
  apply TableCertificate.row_false (factorsR1.map Factor.expr) termsR1 (by decide +kernel) z hz
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def traceR2 : List (Plucker × SFact) := [
  (⟨2,0,1,4,9⟩, orient 2 0 9 false),
  (⟨2,0,1,6,8⟩, orient 2 0 8 false),
  (⟨2,0,4,5,9⟩, orient 2 5 9 false),
  (⟨2,0,4,6,9⟩, orient 2 6 9 false),
  (⟨2,0,4,8,9⟩, orient 2 8 9 false),
  (⟨2,1,4,7,6⟩, orient 2 4 7 true),
  (⟨2,1,4,7,9⟩, orient 2 7 9 false),
  (⟨2,1,5,7,6⟩, orient 2 5 7 true),
  (⟨2,1,7,6,8⟩, orient 2 7 8 false),
  (⟨3,0,2,5,9⟩, orient 3 0 9 false),
  (⟨3,0,5,6,9⟩, orient 3 6 9 false),
  (⟨3,1,2,5,9⟩, orient 3 1 9 false),
  (⟨4,0,2,3,9⟩, orient 4 0 9 true),
  (⟨4,0,3,6,9⟩, orient 4 6 9 true),
  (⟨4,1,2,3,9⟩, orient 4 1 9 true),
  (⟨4,2,3,7,9⟩, orient 4 7 9 true),
  (⟨4,2,3,8,9⟩, orient 4 8 9 true),
  (⟨5,0,2,4,9⟩, orient 5 0 9 true),
  (⟨5,1,2,4,9⟩, orient 5 1 9 true),
  (⟨5,2,3,4,7⟩, orient 5 3 7 false),
  (⟨5,2,4,7,9⟩, orient 5 7 9 true),
  (⟨7,2,3,5,6⟩, orient 7 3 6 true),
  (⟨7,2,4,5,6⟩, orient 7 4 6 true),
  (⟨7,2,4,6,9⟩, orient 7 6 9 false),
  (⟨6,0,1,2,8⟩, orient 6 1 8 true),
  (⟨6,0,1,2,9⟩, orient 6 1 9 true),
  (⟨6,0,2,7,8⟩, orient 6 7 8 true),
  (⟨9,2,3,5,7⟩, orient 9 3 7 false)]

def factorsR2 : List Factor := [
  .triangle (0,1,2) true,
  .triangle (0,1,7) true,
  .triangle (0,1,6) true,
  .triangle (0,6,8) false,
  .triangle (1,2,3) true,
  .triangle (1,2,7) true,
  .triangle (1,2,9) true,
  .triangle (1,5,6) true,
  .earArea,
  .triangle (2,3,7) true,
  .triangle (2,3,9) true,
  .triangle (2,4,9) false,
  .triangle (2,7,6) false,
  .triangle (2,7,8) false,
  .triangle (2,6,8) false,
  .triangle (3,4,9) true,
  .triangle (3,5,9) false,
  .triangle (3,6,9) false,
  .triangle (4,5,6) true,
  .triangle (4,5,8) true,
  .earLower,
  .earRight,
  .extra,
  .triangle (5,7,6) false,
  .triangle (7,6,8) false,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .quad 5,
  .quad 7,
  .quad 8]

private def termsR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/HeptagonOneEar/R2.txt"

theorem rowR2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ f ∈ factorsR2, 0 ≤ f.expr.eval z) : False := by
  apply TableCertificate.row_false (factorsR2.map Factor.expr) termsR2 (by decide +kernel) z hz
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
