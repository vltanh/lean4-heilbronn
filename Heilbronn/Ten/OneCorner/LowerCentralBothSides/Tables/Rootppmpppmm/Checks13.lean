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

theorem areaRootppmpppmmSlice48 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 576) ((stepsRootppmpppmm.drop 576).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 588) := by decide +kernel

theorem areaRootppmpppmmSlice49 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 588) ((stepsRootppmpppmm.drop 588).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 600) := by decide +kernel

theorem areaRootppmpppmmSlice50 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 600) ((stepsRootppmpppmm.drop 600).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 612) := by decide +kernel

theorem areaRootppmpppmmSlice51 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 612) ((stepsRootppmpppmm.drop 612).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 624) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
