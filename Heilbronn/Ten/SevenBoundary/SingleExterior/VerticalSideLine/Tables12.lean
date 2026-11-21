module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed sums from the AH/DE line class, rows 56 through 56. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open ArcFactors (Factor)
open Cover SignTrace

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def traceR56 : List ArcStep := [
  .plucker ⟨0,1,4,5,8⟩ (orient 0 4 8 true),
  .plucker ⟨0,1,5,6,9⟩ (orient 0 6 9 false),
  .plucker ⟨1,0,6,7,9⟩ (orient 1 7 9 false),
  .plucker ⟨2,0,4,5,8⟩ (orient 2 4 8 true),
  .plucker ⟨2,0,6,7,8⟩ (orient 2 6 8 true),
  .plucker ⟨3,0,5,6,8⟩ (orient 3 5 8 true),
  .plucker ⟨3,0,5,7,9⟩ (orient 3 5 9 true),
  .plucker ⟨3,0,6,7,9⟩ (orient 3 6 9 true),
  .plucker ⟨3,0,7,8,9⟩ (orient 3 7 8 true),
  .plucker ⟨4,0,1,3,9⟩ (orient 4 1 9 false),
  .plucker ⟨4,0,2,3,9⟩ (orient 4 2 9 false),
  .plucker ⟨5,0,1,2,8⟩ (orient 5 1 8 false)]

def factorsR56 : List Factor := [
  .tri (0,1,2) true,
  .tri (0,1,6) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,4,8) true,
  .tri (0,4,9) true,
  .tri (0,5,8) true,
  .tri (0,5,9) false,
  .tri (0,7,8) false,
  .tri (0,8,9) false,
  .tri (1,2,3) true,
  .tri (1,5,8) true,
  .tri (1,6,7) true,
  .triTwo (0,3,7),
  .triOne (2,3,7) 9,
  .tri (2,3,4) true,
  .tri (2,3,5) true,
  .tri (2,3,9) true,
  .tri (2,4,5) true,
  .tri (2,7,9) false,
  .tri (3,4,9) true,
  .tri (3,7,9) true,
  .tri (3,8,9) false,
  .triangleCap (1,2,3) (121/250),
  .triangleCap (5,6,7) (121/250),
  .tri (4,5,6) true,
  .tri (4,5,7) true,
  .tri (4,8,9) true,
  .ER,
  .chain ![0,1,2,4,7] false (121/250),
  .chain ![1,3,4,7,0] false (93/125),
  .chain ![2,3,4,6,1] false (121/250),
  .chain ![3,4,5,7,2] true (69/100),
  .chain ![4,6,0,1,3] true (837/1000),
  .chain ![5,0,1,2,4] true (93/125),
  .chain ![5,7,0,3,4] false (93/125),
  .chain ![5,7,0,3,4] true (157/250),
  .chain ![6,7,0,2,3] true (69/100),
  .tri (5,6,7) true,
  .tri (5,6,9) true,
  .tri (5,8,9) true,
  .tri (6,7,8) true,
  .tri (6,8,9) true,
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
  .pairBR,
  .ABCDE,
  .AHGFE,
  .quadOne (0,1,4,8) 9,
  .quadOne (0,1,9,7) 8,
  .quadOne (0,2,9,7) 8,
  .quadOne (0,3,4,8) 9,
  .quadOne (0,4,5,8) 9,
  .quadOne (0,9,6,7) 8,
  .quadOne (1,4,6,7) 9,
  .quadOne (3,4,7,8) 9,
  .quadBoth (0,1,3,7),
  .UABCD,
  .UBR]

private def termsR56 : List (ℤ × List ℕ) := term_rows% "../../../Data/VerticalSideLine/R56.txt"

theorem rowR56_false {z : ℕ → ℝ} (hz : Box false z)
    (hf : ∀ f ∈ factorsR56, 0 ≤ (f.expr (coord false) (affine false)).eval (unitCoordinates false z)) : False := by
  apply TableCertificate.row_false (factorsR56.map (Factor.expr (coord false) (affine false))) termsR56
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
