module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Data

/-! Exact signed and affine deductions for rootpmmpmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt ScalarEnd)
open LowerCentralThreeCaps (containsBox containsBox_sound)
open CentralPairThreeCaps (CoordinateBound CoordinateCertificate RecordsHold Combination emptyBox emptyBox_sound)
open TwoLowerCentralTwoTop (pluckerConflict pluckerConflict_false)

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

theorem areaRootpmmpmpppmpSlice20 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 240) ((stepsRootpmmpmpppmp.drop 240).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 252) := by decide +kernel

theorem areaRootpmmpmpppmpSlice21 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 252) ((stepsRootpmmpmpppmp.drop 252).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 264) := by decide +kernel

theorem areaRootpmmpmpppmpSlice22 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 264) ((stepsRootpmmpmpppmp.drop 264).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 276) := by decide +kernel

theorem areaRootpmmpmpppmpSlice23 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 276) ((stepsRootpmmpmpppmp.drop 276).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 288) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
