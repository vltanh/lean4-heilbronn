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

theorem areaRootpmmpmpppmpSlice24 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 288) ((stepsRootpmmpmpppmp.drop 288).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 300) := by decide +kernel

theorem areaRootpmmpmpppmpSlice25 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 300) ((stepsRootpmmpmpppmp.drop 300).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 312) := by decide +kernel

theorem areaRootpmmpmpppmpSlice26 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 312) ((stepsRootpmmpmpppmp.drop 312).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 324) := by decide +kernel

theorem areaRootpmmpmpppmpSlice27 :
    runArea tableRootpmmpmpppmp (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 324) ((stepsRootpmmpmpppmp.drop 324).take 12) =
      some (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 336) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
