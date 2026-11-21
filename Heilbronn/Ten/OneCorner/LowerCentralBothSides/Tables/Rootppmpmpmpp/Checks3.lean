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

theorem areaRootppmpmpmppSlice8 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 96) ((stepsRootppmpmpmpp.drop 96).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 108) := by decide +kernel

theorem areaRootppmpmpmppSlice9 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 108) ((stepsRootppmpmpmpp.drop 108).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 120) := by decide +kernel

theorem areaRootppmpmpmppSlice10 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 120) ((stepsRootppmpmpmpp.drop 120).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 132) := by decide +kernel

theorem areaRootppmpmpmppSlice11 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 132) ((stepsRootppmpmpmpp.drop 132).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 144) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
