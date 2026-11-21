module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Data

/-! Exact signed and affine deductions for rootppmpppmm. -/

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

theorem areaRootppmpppmmSlice40 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 480) ((stepsRootppmpppmm.drop 480).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 492) := by decide +kernel

theorem areaRootppmpppmmSlice41 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 492) ((stepsRootppmpppmm.drop 492).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 504) := by decide +kernel

theorem areaRootppmpppmmSlice42 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 504) ((stepsRootppmpppmm.drop 504).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 516) := by decide +kernel

theorem areaRootppmpppmmSlice43 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 516) ((stepsRootppmpppmm.drop 516).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 528) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
