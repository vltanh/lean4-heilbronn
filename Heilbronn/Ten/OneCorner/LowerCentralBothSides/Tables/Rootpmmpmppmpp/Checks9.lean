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

theorem areaRootpmmpmppmppSlice32 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 384) ((stepsRootpmmpmppmpp.drop 384).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 396) := by decide +kernel

theorem areaRootpmmpmppmppSlice33 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 396) ((stepsRootpmmpmppmpp.drop 396).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 408) := by decide +kernel

theorem areaRootpmmpmppmppSlice34 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 408) ((stepsRootpmmpmppmpp.drop 408).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 420) := by decide +kernel

theorem areaRootpmmpmppmppSlice35 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 420) ((stepsRootpmmpmppmpp.drop 420).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 432) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
