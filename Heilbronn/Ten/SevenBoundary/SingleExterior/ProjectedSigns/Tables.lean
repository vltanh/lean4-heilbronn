module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns.Factors
meta import Heilbronn.Common.DataReader

/-! The two fixed projected-chamber sums from `N7_PROJECTED_SIGNS.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def extraSigns : List SFact := [
  orient 0 1 8 true,
  orient 0 1 9 true,
  orient 1 2 8 true,
  orient 1 2 9 true,
  orient 2 3 8 true,
  orient 2 3 9 true,
  orient 3 4 8 true,
  orient 3 4 9 true,
  orient 4 5 8 true,
  orient 4 5 9 true,
  orient 5 6 8 true,
  orient 5 6 9 true,
  orient 6 7 8 true,
  orient 6 7 9 true,
  orient 7 0 8 true,
  orient 7 0 9 true,
  orient 1 4 8 true,
  orient 4 0 8 true,
  orient 1 5 8 true,
  orient 5 0 8 true,
  orient 0 4 9 true,
  orient 5 0 9 true,
  orient 1 4 9 true,
  orient 5 1 9 true,
  orient 0 3 8 true,
  orient 2 5 9 true,
  orient 4 7 9 true,
  orient 5 7 8 true,
  orient 5 7 9 true,
  orient 1 6 8 false]

def trace : List (Plucker × SFact) := [
  (⟨0,1,2,3,8⟩, orient 0 2 8 true),
  (⟨0,1,2,4,9⟩, orient 0 2 9 true),
  (⟨0,1,3,4,9⟩, orient 0 3 9 true),
  (⟨0,1,4,6,8⟩, orient 0 6 8 false),
  (⟨0,1,5,6,9⟩, orient 0 6 9 false),
  (⟨1,0,3,4,8⟩, orient 1 3 8 true),
  (⟨1,0,3,4,9⟩, orient 1 3 9 true),
  (⟨1,0,5,6,9⟩, orient 1 6 9 false),
  (⟨1,0,5,7,9⟩, orient 1 7 9 false),
  (⟨1,0,6,7,8⟩, orient 1 7 8 false),
  (⟨2,0,4,5,9⟩, orient 2 4 9 true),
  (⟨2,0,4,8,9⟩, orient 2 4 8 true),
  (⟨2,0,5,8,9⟩, orient 2 5 8 true),
  (⟨4,0,1,6,8⟩, orient 4 6 8 true),
  (⟨4,0,1,7,8⟩, orient 4 7 8 true),
  (⟨4,0,6,7,9⟩, orient 4 6 9 true),
  (⟨5,0,1,3,8⟩, orient 5 3 8 false),
  (⟨5,0,2,3,9⟩, orient 5 3 9 false)]

def factorsHLE : List Factor := [
  .triangle (0,1,2) true,
  .triangle (0,1,7) true,
  .triangle (0,3,8) true,
  .triangle (0,4,8) false,
  .triangle (0,6,7) true,
  .triangle (0,7,8) false,
  .triangle (0,8,9) true,
  .triangle (1,2,3) true,
  .triangle (1,2,8) true,
  .triangle (1,6,8) false,
  .triangle (1,8,9) false,
  .triangle (2,3,4) true,
  .triangle (2,5,9) true,
  .triangle (3,5,9) true,
  .triangle (4,5,6) true,
  .triangle (4,5,9) true,
  .triangle (4,7,9) true,
  .triangle (4,8,9) false,
  .triangle (5,6,7) true,
  .triangle (5,6,9) true,
  .triangle (5,8,9) true,
  .triangle (6,7,9) true,
  .triangle (6,8,9) true,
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
  .affine 8,
  .affine 9]

private def termsHLE : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/ProjectedSigns/HLE.txt"

theorem rowHLE_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsHLE, 0 ≤ (f.expr false).eval z) : False := by
  apply TableCertificate.row_false (factorsHLE.map (Factor.expr false)) termsHLE (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsHGE : List Factor := [
  .triangle (0,1,2) true,
  .triangle (0,1,3) true,
  .triangle (0,1,6) true,
  .triangle (0,1,8) true,
  .triangle (0,3,8) true,
  .triangle (0,4,8) false,
  .triangle (0,4,9) true,
  .triangle (0,5,6) true,
  .triangle (0,5,8) false,
  .triangle (0,6,7) true,
  .triangle (0,6,9) false,
  .triangle (0,8,9) true,
  .triangle (1,2,3) true,
  .triangle (1,2,8) true,
  .triangle (1,5,9) false,
  .triangle (1,6,8) false,
  .triangle (1,6,9) false,
  .triangle (1,8,9) false,
  .triangle (2,3,4) true,
  .triangle (2,3,6) true,
  .triangle (2,5,9) true,
  .triangle (4,5,9) true,
  .triangle (4,6,7) true,
  .triangle (4,7,9) true,
  .triangle (4,8,9) false,
  .triangle (5,6,7) true,
  .triangle (5,6,8) true,
  .triangle (5,8,9) true,
  .triangle (6,8,9) true,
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
  .affine 42,
  .affine 43,
  .affine 44,
  .affine 45,
  .affine 46,
  .affine 47,
  .affine 48,
  .affine 49,
  .affine 5,
  .affine 6,
  .affine 8,
  .affine 9,
  .spreadAE]

private def termsHGE : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/ProjectedSigns/HGE.txt"

theorem rowHGE_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsHGE, 0 ≤ (f.expr true).eval z) : False := by
  apply TableCertificate.row_false (factorsHGE.map (Factor.expr true)) termsHGE (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns
