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

theorem areaRootppmpmpmppSlice40 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 480) ((stepsRootppmpmpmpp.drop 480).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 492) := by decide +kernel

theorem areaRootppmpmpmppSlice41 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 492) ((stepsRootppmpmpmpp.drop 492).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 504) := by decide +kernel

theorem areaRootppmpmpmppSlice42 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 504) ((stepsRootppmpmpmpp.drop 504).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 516) := by decide +kernel

theorem areaRootppmpmpmppSlice43 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 516) ((stepsRootppmpmpmpp.drop 516).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 528) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
