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

theorem areaRootpmmpmppmppSlice8 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 96) ((stepsRootpmmpmppmpp.drop 96).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 108) := by decide +kernel

theorem areaRootpmmpmppmppSlice9 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 108) ((stepsRootpmmpmppmpp.drop 108).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 120) := by decide +kernel

theorem areaRootpmmpmppmppSlice10 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 120) ((stepsRootpmmpmppmpp.drop 120).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 132) := by decide +kernel

theorem areaRootpmmpmppmppSlice11 :
    runArea tableRootpmmpmppmpp (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 132) ((stepsRootpmmpmppmpp.drop 132).take 12) =
      some (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 144) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
