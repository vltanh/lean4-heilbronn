module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR9pm : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (1,3,4) true [8,9],
  .triangle (0,1,9) false [5,6],
  .ear .HDF1_dmax,
  .ear .HDF_fmin,
  .ear .HDF_dmax,
  .drop 12 (0,1,9) [5,6],
  .triangle (0,4,9) false [5],
  .triangle (1,4,9) false [8],
  .quad (0,2,3,4) true [5,7,9],
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .global .M2,
  .global .M3,
  .triangle (1,2,5) false [],
  .triangle (0,4,5) false [],
  .triangle (0,5,9) false [],
  .triangle (0,5,7) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,9) true [],
  .triangle (2,3,7) true [],
  .triangle (2,3,5) true [],
  .triangle (3,4,9) true [],
  .triangle (1,3,9) true [],
  .triangle (5,7,9) true []]

private def termsR9pm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R9pm.txt"

theorem rowR9pm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR9pm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR9pm.map Factor.expr) termsR9pm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR9pp : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (1,3,4) true [8,9],
  .triangle (0,2,9) true [5,7],
  .ear .HDF_fmin,
  .ear .HDF_dmax,
  .drop 13 (0,2,9) [5,7],
  .quad (1,2,3,4) true [8,9],
  .triangle (1,4,9) false [8],
  .affine 1,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 31,
  .affine 36,
  .affine 37,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle (2,3,4) true [],
  .triangle (2,3,9) true [],
  .triangle (3,4,9) true []]

private def termsR9pp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R9pp.txt"

theorem rowR9pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR9pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR9pp.map Factor.expr) termsR9pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
