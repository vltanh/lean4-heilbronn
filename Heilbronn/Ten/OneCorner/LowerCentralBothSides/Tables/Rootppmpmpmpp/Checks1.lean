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

theorem areaRootppmpmpmppSlice0 :
    runArea tableRootppmpmpmpp (seedRecords seedsRootppmpmpmpp) ((stepsRootppmpmpmpp.drop 0).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 12) := by decide +kernel

theorem areaRootppmpmpmppSlice1 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 12) ((stepsRootppmpmpmpp.drop 12).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 24) := by decide +kernel

theorem areaRootppmpmpmppSlice2 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 24) ((stepsRootppmpmpmpp.drop 24).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 36) := by decide +kernel

theorem areaRootppmpmpmppSlice3 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 36) ((stepsRootppmpmpmpp.drop 36).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 48) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
