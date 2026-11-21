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

theorem areaRootppmpmpmppSlice28 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 336) ((stepsRootppmpmpmpp.drop 336).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 348) := by decide +kernel

theorem areaRootppmpmpmppSlice29 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 348) ((stepsRootppmpmpmpp.drop 348).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 360) := by decide +kernel

theorem areaRootppmpmpmppSlice30 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 360) ((stepsRootppmpmpmpp.drop 360).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 372) := by decide +kernel

theorem areaRootppmpmpmppSlice31 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 372) ((stepsRootppmpmpmpp.drop 372).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 384) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
