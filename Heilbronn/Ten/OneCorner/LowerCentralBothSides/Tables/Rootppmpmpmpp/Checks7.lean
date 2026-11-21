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

theorem areaRootppmpmpmppSlice24 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 288) ((stepsRootppmpmpmpp.drop 288).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 300) := by decide +kernel

theorem areaRootppmpmpmppSlice25 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 300) ((stepsRootppmpmpmpp.drop 300).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 312) := by decide +kernel

theorem areaRootppmpmpmppSlice26 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 312) ((stepsRootppmpmpmpp.drop 312).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 324) := by decide +kernel

theorem areaRootppmpmpmppSlice27 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 324) ((stepsRootppmpmpmpp.drop 324).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 336) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
