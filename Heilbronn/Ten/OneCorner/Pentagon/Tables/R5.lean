module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR5m : List Factor := [
  .quad (0,2,9,1) true [5,6,7],
  .triangle (0,1,9) false [5,6],
  .drop 10 (0,1,8) [5,6],
  .drop 12 (0,1,9) [5,6],
  .spread (0,2,8,1) true 5 9 0 8 true (1457/250),
  .quad (0,2,8,5) true [7,9],
  .quad (0,9,8,4) true [5],
  .quad (2,3,4,5) true [8,9],
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 3,
  .affine 31,
  .affine 34,
  .affine 35,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle (2,5,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (0,8,9) false [],
  .triangle (0,5,8) false [],
  .triangle (5,8,9) false [],
  .triangle (2,3,8) true [],
  .triangle (2,3,9) true [],
  .triangle (2,8,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (4,5,9) true [],
  .triangle (1,3,4) true [],
  .triangle (0,2,9) true []]

private def termsR5m : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R5m.txt"

theorem rowR5m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR5m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR5m.map Factor.expr) termsR5m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR5p : List Factor := [
  .quad (0,2,9,1) true [5,6,7],
  .triangle (0,2,8) true [5,7,9],
  .drop 11 (0,2,8) [5,7,9],
  .triangle (3,4,9) true [8],
  .affine 0,
  .affine 1,
  .affine 20,
  .affine 21,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 3,
  .affine 30,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle (4,8,9) false [],
  .triangle (1,4,8) false [],
  .triangle (1,4,9) false [],
  .triangle (0,8,9) false [],
  .triangle (2,8,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (3,8,9) true [],
  .triangle (1,2,3) true [],
  .triangle (1,2,9) true []]

private def termsR5p : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R5p.txt"

theorem rowR5p_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR5p, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR5p.map Factor.expr) termsR5p (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
