module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR3 : List Factor := [
  .quad (0,2,9,1) true [5,6,7],
  .ear .HCF_fmin,
  .triangle (1,4,9) false [8],
  .affine 0,
  .affine 1,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 6,
  .affine 7,
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (2,3,4) true [],
  .triangle (2,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (4,8,9) true [],
  .triangle (1,2,9) true [],
  .triangle (0,8,9) true []]

private def termsR3 : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R3.txt"

theorem rowR3_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR3, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR3.map Factor.expr) termsR3 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
