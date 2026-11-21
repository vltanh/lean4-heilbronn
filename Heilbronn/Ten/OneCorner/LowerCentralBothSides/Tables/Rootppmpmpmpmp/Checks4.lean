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

theorem areaRootppmpmpmpmpSlice12 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 144) ((stepsRootppmpmpmpmp.drop 144).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 156) := by decide +kernel

theorem areaRootppmpmpmpmpSlice13 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 156) ((stepsRootppmpmpmpmp.drop 156).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 168) := by decide +kernel

theorem areaRootppmpmpmpmpSlice14 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 168) ((stepsRootppmpmpmpmp.drop 168).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 180) := by decide +kernel

theorem areaRootppmpmpmpmpSlice15 :
    runArea tableRootppmpmpmpmp (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 180) ((stepsRootppmpmpmpmp.drop 180).take 12) =
      some (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 192) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
