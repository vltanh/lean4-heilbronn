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

theorem areaRootppmpmpmpmpSlice36 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 432) ((stepsRootppmpmpmpmp.drop 432).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 444) := by decide +kernel

theorem areaRootppmpmpmpmpSlice37 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 444) ((stepsRootppmpmpmpmp.drop 444).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 456) := by decide +kernel

theorem areaRootppmpmpmpmpSlice38 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 456) ((stepsRootppmpmpmpmp.drop 456).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 468) := by decide +kernel

theorem areaRootppmpmpmpmpSlice39 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 468) ((stepsRootppmpmpmpmp.drop 468).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 480) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
