module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace
meta import Heilbronn.Common.DataReader

/-! Printed three-vertex arc sums, rows 71 through 71. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chartHAB10 : Chart := ⟨7,true,none,false,true,true⟩

def traceHAB10 : List ArcStep := [
  .plucker ⟨0,1,2,3,9⟩ (orient 0 2 9 true),
  .plucker ⟨0,1,3,4,8⟩ (orient 0 4 8 false),
  .plucker ⟨0,1,3,6,8⟩ (orient 0 6 8 false),
  .plucker ⟨1,0,3,4,9⟩ (orient 1 3 9 true),
  .plucker ⟨1,0,5,6,9⟩ (orient 1 5 9 true),
  .plucker ⟨3,0,1,7,8⟩ (orient 3 7 8 true),
  .capacity ⟨7,2,6,false⟩]

def factorsHAB10 : List Factor := [
  .tri (0,1,7) true,
  .tri (0,1,8) true,
  .tri (0,2,8) true,
  .tri (0,3,8) false,
  .tri (0,4,8) false,
  .tri (0,5,7) true,
  .tri (1,2,8) true,
  .tri (1,3,8) true,
  .tri (1,4,9) true,
  .tri (1,5,8) false,
  .tri (1,6,9) true,
  .tri (1,8,9) true,
  .triOne (0,1,3) 8,
  .triOne (0,2,3) 8,
  .triOne (0,2,4) 8,
  .triOne (0,2,6) 8,
  .tri (2,3,4) true,
  .tri (2,3,8) true,
  .tri (2,4,6) true,
  .tri (2,6,7) true,
  .tri (2,6,8) true,
  .tri (2,7,8) true,
  .tri (2,7,9) false,
  .tri (2,8,9) false,
  .tri (3,6,7) true,
  .tri (3,7,9) false,
  .tri (4,5,6) true,
  .tri (4,7,9) true,
  .EL,
  .tri (5,6,7) true,
  .tri (6,7,9) true,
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
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .DEFGH,
  .spread (1,2,6,7) 1 6 false false,
  .spread (1,2,6,7) 2 7 true false,
  .spread (1,3,5,7) 1 5 false false,
  .spread (1,3,5,7) 3 7 true false,
  .triangleCap (1,4,5) (69/100)]

private def termsHAB10 : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/Projected/HAB10.txt"

theorem rowHAB10_false {z : ℕ → ℝ} (hz : chartHAB10.Box z)
    (hf : ∀ f ∈ factorsHAB10, 0 ≤ (f.expr chartHAB10.coord chartHAB10.affine).eval (chartHAB10.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factorsHAB10.map (Factor.expr chartHAB10.coord chartHAB10.affine)) termsHAB10
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
