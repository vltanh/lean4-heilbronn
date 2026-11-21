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

theorem areaRootppmpmpmppSlice48 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 576) ((stepsRootppmpmpmpp.drop 576).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 588) := by decide +kernel

theorem areaRootppmpmpmppSlice49 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 588) ((stepsRootppmpmpmpp.drop 588).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 600) := by decide +kernel

theorem areaRootppmpmpmppSlice50 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 600) ((stepsRootppmpmpmpp.drop 600).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 612) := by decide +kernel

theorem areaRootppmpmpmppSlice51 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 612) ((stepsRootppmpmpmpp.drop 612).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 624) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
