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

theorem areaRootppmpppmmSlice56 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 672) ((stepsRootppmpppmm.drop 672).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 684) := by decide +kernel

theorem areaRootppmpppmmSlice57 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 684) ((stepsRootppmpppmm.drop 684).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 696) := by decide +kernel

theorem areaRootppmpppmmSlice58 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 696) ((stepsRootppmpppmm.drop 696).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 708) := by decide +kernel

theorem areaRootppmpppmmSlice59 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 708) ((stepsRootppmpppmm.drop 708).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 720) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
