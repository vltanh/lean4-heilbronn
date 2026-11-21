module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR6pm : List Factor := [
  .mesh (0,2,8,9,7,5) false 1,
  .ear .HCF_fmin,
  .drop 11 (0,2,8) [5,7,9],
  .triangle (2,6,8) false [5,9],
  .triangle (2,7,8) false [9],
  .quad (0,2,3,8) true [5,7,9],
  .quad (0,7,4,8) true [5],
  .quad (1,6,2,3) true [5],
  .quad (1,5,2,4) true [8,9],
  .quad (2,8,5,7) true [9],
  .global .CAPZXP,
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
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle (2,7,8) false [],
  .triangle (4,5,8) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,6) false [],
  .triangle (1,4,8) false [],
  .triangle (1,5,7) false [],
  .triangle (0,4,5) false [],
  .triangle (0,1,6) false [],
  .triangle (5,6,8) false [],
  .triangle (2,3,4) true [],
  .triangle (2,4,8) true [],
  .triangle (2,4,7) true [],
  .triangle (2,6,7) true [],
  .triangle (3,4,8) true [],
  .triangle (4,5,7) true [],
  .triangle (1,5,8) true [],
  .triangle (0,2,7) true [],
  .triangle (0,4,8) true [],
  .triangle (5,7,8) true [],
  .triangle (5,6,7) true []]

private def termsR6pm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R6pm.txt"

theorem rowR6pm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR6pm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR6pm.map Factor.expr) termsR6pm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
