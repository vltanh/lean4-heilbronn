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

theorem areaRootppmpmpmppSlice64 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 768) ((stepsRootppmpmpmpp.drop 768).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 780) := by decide +kernel

theorem areaRootppmpmpmppSlice65 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 780) ((stepsRootppmpmpmpp.drop 780).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 792) := by decide +kernel

theorem areaRootppmpmpmppSlice66 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 792) ((stepsRootppmpmpmpp.drop 792).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 804) := by decide +kernel

theorem areaRootppmpmpmppSlice67 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 804) ((stepsRootppmpmpmpp.drop 804).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 816) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
