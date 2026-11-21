module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Data

/-! Exact signed and affine deductions for rootpmmpmppmpp. -/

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

theorem areaRootpmmpmppmppSlice4 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 48) ((stepsRootpmmpmppmpp.drop 48).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 60) := by decide +kernel

theorem areaRootpmmpmppmppSlice5 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 60) ((stepsRootpmmpmppmpp.drop 60).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 72) := by decide +kernel

theorem areaRootpmmpmppmppSlice6 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 72) ((stepsRootpmmpmppmpp.drop 72).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 84) := by decide +kernel

theorem areaRootpmmpmppmppSlice7 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 84) ((stepsRootpmmpmppmpp.drop 84).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 96) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
