module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Data

/-! Exact signed and affine deductions for rootpmmppmmppmmpp. -/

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

theorem areaRootpmmppmmppmmppSlice36 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 432) ((stepsRootpmmppmmppmmpp.drop 432).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 444) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice37 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 444) ((stepsRootpmmppmmppmmpp.drop 444).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 456) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice38 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 456) ((stepsRootpmmppmmppmmpp.drop 456).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 468) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice39 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 468) ((stepsRootpmmppmmppmmpp.drop 468).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 480) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
