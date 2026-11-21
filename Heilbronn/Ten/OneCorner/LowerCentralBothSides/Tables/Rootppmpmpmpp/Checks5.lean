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

theorem areaRootppmpmpmppSlice16 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 192) ((stepsRootppmpmpmpp.drop 192).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 204) := by decide +kernel

theorem areaRootppmpmpmppSlice17 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 204) ((stepsRootppmpmpmpp.drop 204).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 216) := by decide +kernel

theorem areaRootppmpmpmppSlice18 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 216) ((stepsRootppmpmpmpp.drop 216).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 228) := by decide +kernel

theorem areaRootppmpmpmppSlice19 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 228) ((stepsRootppmpmpmpp.drop 228).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 240) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
