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

theorem areaRootppmpmpmppSlice56 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 672) ((stepsRootppmpmpmpp.drop 672).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 684) := by decide +kernel

theorem areaRootppmpmpmppSlice57 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 684) ((stepsRootppmpmpmpp.drop 684).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 696) := by decide +kernel

theorem areaRootppmpmpmppSlice58 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 696) ((stepsRootppmpmpmpp.drop 696).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 708) := by decide +kernel

theorem areaRootppmpmpmppSlice59 :
    runArea tableRootppmpmpmpp (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 708) ((stepsRootppmpmpmpp.drop 708).take 12) =
      some (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 720) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
