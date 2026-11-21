module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Data

/-! Exact signed and affine deductions for rootppmpmpmpp. -/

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

theorem areaRootppmpmpmppSlice4 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 48) ((stepsRootppmpmpmpp.drop 48).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 60) := by decide +kernel

theorem areaRootppmpmpmppSlice5 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 60) ((stepsRootppmpmpmpp.drop 60).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 72) := by decide +kernel

theorem areaRootppmpmpmppSlice6 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 72) ((stepsRootppmpmpmpp.drop 72).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 84) := by decide +kernel

theorem areaRootppmpmpmppSlice7 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 84) ((stepsRootppmpmpmpp.drop 84).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 96) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
