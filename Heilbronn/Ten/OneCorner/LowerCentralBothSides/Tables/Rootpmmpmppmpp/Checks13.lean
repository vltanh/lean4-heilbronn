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

theorem areaRootpmmpmppmppSlice48 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 576) ((stepsRootpmmpmppmpp.drop 576).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 588) := by decide +kernel

theorem areaRootpmmpmppmppSlice49 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 588) ((stepsRootpmmpmppmpp.drop 588).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 600) := by decide +kernel

theorem areaRootpmmpmppmppSlice50 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 600) ((stepsRootpmmpmppmpp.drop 600).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 612) := by decide +kernel

theorem areaRootpmmpmppmppSlice51 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 612) ((stepsRootpmmpmppmpp.drop 612).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 624) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
