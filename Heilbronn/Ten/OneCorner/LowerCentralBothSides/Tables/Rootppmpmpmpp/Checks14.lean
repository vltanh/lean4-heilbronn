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

theorem areaRootppmpmpmppSlice52 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 624) ((stepsRootppmpmpmpp.drop 624).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 636) := by decide +kernel

theorem areaRootppmpmpmppSlice53 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 636) ((stepsRootppmpmpmpp.drop 636).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 648) := by decide +kernel

theorem areaRootppmpmpmppSlice54 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 648) ((stepsRootppmpmpmpp.drop 648).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 660) := by decide +kernel

theorem areaRootppmpmpmppSlice55 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 660) ((stepsRootppmpmpmpp.drop 660).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 672) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
