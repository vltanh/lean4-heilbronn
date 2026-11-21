module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Data

/-! Exact signed and affine deductions for rootppmpmpmpmp. -/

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

theorem areaRootppmpmpmpmpSlice4 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 48) ((stepsRootppmpmpmpmp.drop 48).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 60) := by decide +kernel

theorem areaRootppmpmpmpmpSlice5 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 60) ((stepsRootppmpmpmpmp.drop 60).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 72) := by decide +kernel

theorem areaRootppmpmpmpmpSlice6 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 72) ((stepsRootppmpmpmpmp.drop 72).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 84) := by decide +kernel

theorem areaRootppmpmpmpmpSlice7 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 84) ((stepsRootppmpmpmpmp.drop 84).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 96) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
