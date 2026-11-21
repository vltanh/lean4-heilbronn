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

theorem areaRootpmmppmmppmmppSlice24 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 288) ((stepsRootpmmppmmppmmpp.drop 288).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 300) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice25 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 300) ((stepsRootpmmppmmppmmpp.drop 300).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 312) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice26 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 312) ((stepsRootpmmppmmppmmpp.drop 312).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 324) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice27 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 324) ((stepsRootpmmppmmppmmpp.drop 324).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 336) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
