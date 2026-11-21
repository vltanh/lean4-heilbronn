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

theorem areaRootppmpmpmppSlice60 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 720) ((stepsRootppmpmpmpp.drop 720).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 732) := by decide +kernel

theorem areaRootppmpmpmppSlice61 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 732) ((stepsRootppmpmpmpp.drop 732).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 744) := by decide +kernel

theorem areaRootppmpmpmppSlice62 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 744) ((stepsRootppmpmpmpp.drop 744).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 756) := by decide +kernel

theorem areaRootppmpmpmppSlice63 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 756) ((stepsRootppmpmpmpp.drop 756).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 768) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
