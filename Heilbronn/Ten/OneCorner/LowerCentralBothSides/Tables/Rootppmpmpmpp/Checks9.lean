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

theorem areaRootppmpmpmppSlice32 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 384) ((stepsRootppmpmpmpp.drop 384).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 396) := by decide +kernel

theorem areaRootppmpmpmppSlice33 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 396) ((stepsRootppmpmpmpp.drop 396).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 408) := by decide +kernel

theorem areaRootppmpmpmppSlice34 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 408) ((stepsRootppmpmpmpp.drop 408).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 420) := by decide +kernel

theorem areaRootppmpmpmppSlice35 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 420) ((stepsRootppmpmpmpp.drop 420).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 432) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
