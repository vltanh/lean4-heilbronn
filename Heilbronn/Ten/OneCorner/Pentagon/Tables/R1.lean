module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR1mp : List Factor := [
  .ear .HCD_dmin,
  .drop 10 (0,1,8) [5,6,9],
  .triangle (1,3,5) false [9],
  .triangle (1,7,8) true [5,9],
  .quad (0,8,3,1) true [5,6,9],
  .quad (0,8,4,1) true [5,6,9],
  .quad (0,8,3,4) true [5],
  .quad (0,8,3,6) true [5],
  .quad (1,6,8,3) true [9],
  .quad (1,6,5,8) true [9],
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
  .affine 21,
  .affine 22,
  .affine 23,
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
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .triangle (1,4,5) false [],
  .triangle (1,4,6) false [],
  .triangle (1,5,7) false [],
  .triangle (0,3,8) false [],
  .triangle (0,4,5) false [],
  .triangle (0,1,4) false [],
  .triangle (0,1,6) false [],
  .triangle (0,5,8) false [],
  .triangle (0,5,7) false [],
  .triangle (5,6,8) false [],
  .triangle (2,3,8) true [],
  .triangle (2,5,6) true [],
  .triangle (3,4,8) true [],
  .triangle (3,5,8) true [],
  .triangle (3,6,7) true [],
  .triangle (1,3,4) true [],
  .triangle (1,6,7) true [],
  .triangle (0,2,7) true []]

private def termsR1mp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R1mp.txt"

theorem rowR1mp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR1mp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR1mp.map Factor.expr) termsR1mp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR1p : List Factor := [
  .triangle (1,3,5) false [8,9],
  .affine 1,
  .affine 29,
  .affine 30,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 5,
  .affine 9,
  .global .M3,
  .triangle (0,4,5) false [],
  .triangle (0,1,5) false [],
  .triangle (2,4,5) true [],
  .triangle (1,3,4) true []]

private def termsR1p : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R1p.txt"

theorem rowR1p_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR1p, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR1p.map Factor.expr) termsR1p (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
