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

theorem areaRootppmpmpmpmpSlice28 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 336) ((stepsRootppmpmpmpmp.drop 336).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 348) := by decide +kernel

theorem areaRootppmpmpmpmpSlice29 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 348) ((stepsRootppmpmpmpmp.drop 348).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 360) := by decide +kernel

theorem areaRootppmpmpmpmpSlice30 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 360) ((stepsRootppmpmpmpmp.drop 360).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 372) := by decide +kernel

theorem areaRootppmpmpmpmpSlice31 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 372) ((stepsRootppmpmpmpmp.drop 372).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 384) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
