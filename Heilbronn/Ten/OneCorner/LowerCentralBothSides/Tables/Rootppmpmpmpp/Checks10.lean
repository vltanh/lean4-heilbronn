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

theorem areaRootppmpmpmppSlice36 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 432) ((stepsRootppmpmpmpp.drop 432).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 444) := by decide +kernel

theorem areaRootppmpmpmppSlice37 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 444) ((stepsRootppmpmpmpp.drop 444).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 456) := by decide +kernel

theorem areaRootppmpmpmppSlice38 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 456) ((stepsRootppmpmpmpp.drop 456).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 468) := by decide +kernel

theorem areaRootppmpmpmppSlice39 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 468) ((stepsRootppmpmpmpp.drop 468).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 480) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
