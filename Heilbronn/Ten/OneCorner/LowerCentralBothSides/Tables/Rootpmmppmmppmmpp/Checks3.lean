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

theorem areaRootpmmppmmppmmppSlice8 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 96) ((stepsRootpmmppmmppmmpp.drop 96).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 108) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice9 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 108) ((stepsRootpmmppmmppmmpp.drop 108).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 120) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice10 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 120) ((stepsRootpmmppmmppmmpp.drop 120).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 132) := by decide +kernel

theorem areaRootpmmppmmppmmppSlice11 :
    runArea tableRootpmmppmmppmmpp (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 132) ((stepsRootpmmppmmppmmpp.drop 132).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 144) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
