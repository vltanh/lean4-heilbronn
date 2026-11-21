module

public import Heilbronn.Ten.Corners.U3ThreeSide.Exclusion
public import Heilbronn.Ten.Corners.U3TwoSide.Exclusion

/-!
# Exclusion of three occupied corners

The endpoint and occupancy arguments reduce the competitive case to a
distributed upper triple. The lower points can split only four/zero,
three/one, or two/two across the middle upper ray, up to reflection.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.ThreeCorners

/-- Family Type III cannot attain the ten-point candidate area. -/
theorem isTypeIII_exclusion {P : Fin 10 → Point} (hIII : IsTypeIII P) :
    minTriangleArea P < Astar :=
  Corners.U3FourSide.isTypeIII_exclusion_of_fan_cases
    Corners.U3ThreeSide.excludes_three_one Corners.U3TwoSide.excludes_two_two hIII

end Heilbronn.Ten.ThreeCorners
