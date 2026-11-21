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

theorem areaRootpmmpmppmppSlice56 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 672) ((stepsRootpmmpmppmpp.drop 672).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 684) := by decide +kernel

theorem areaRootpmmpmppmppSlice57 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 684) ((stepsRootpmmpmppmpp.drop 684).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 696) := by decide +kernel

theorem areaRootpmmpmppmppSlice58 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 696) ((stepsRootpmmpmppmpp.drop 696).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 708) := by decide +kernel

theorem areaRootpmmpmppmppSlice59 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 708) ((stepsRootpmmpmppmpp.drop 708).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 720) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
