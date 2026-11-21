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

theorem areaRootpmmppmmppmmppSlice48 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 576) ((stepsRootpmmppmmppmmpp.drop 576).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 588) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice49 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 588) ((stepsRootpmmppmmppmmpp.drop 588).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 600) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice50 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 600) ((stepsRootpmmppmmppmmpp.drop 600).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 612) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice51 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 612) ((stepsRootpmmppmmppmmpp.drop 612).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 624) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
