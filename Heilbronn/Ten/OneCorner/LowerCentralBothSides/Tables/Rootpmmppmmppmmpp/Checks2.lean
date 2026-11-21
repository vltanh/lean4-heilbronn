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

theorem areaRootpmmppmmppmmppSlice4 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 48) ((stepsRootpmmppmmppmmpp.drop 48).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 60) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice5 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 60) ((stepsRootpmmppmmppmmpp.drop 60).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 72) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice6 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 72) ((stepsRootpmmppmmppmmpp.drop 72).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 84) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice7 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 84) ((stepsRootpmmppmmppmmpp.drop 84).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 96) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
