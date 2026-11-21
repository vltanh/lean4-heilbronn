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

theorem areaRootppmpmpmppSlice44 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 528) ((stepsRootppmpmpmpp.drop 528).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 540) := by decide +kernel

theorem areaRootppmpmpmppSlice45 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 540) ((stepsRootppmpmpmpp.drop 540).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 552) := by decide +kernel

theorem areaRootppmpmpmppSlice46 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 552) ((stepsRootppmpmpmpp.drop 552).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 564) := by decide +kernel

theorem areaRootppmpmpmppSlice47 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 564) ((stepsRootppmpmpmpp.drop 564).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 576) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
