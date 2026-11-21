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

theorem areaRootppmpppmmSlice36 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 432) ((stepsRootppmpppmm.drop 432).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 444) := by decide +kernel

theorem areaRootppmpppmmSlice37 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 444) ((stepsRootppmpppmm.drop 444).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 456) := by decide +kernel

theorem areaRootppmpppmmSlice38 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 456) ((stepsRootppmpppmm.drop 456).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 468) := by decide +kernel

theorem areaRootppmpppmmSlice39 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 468) ((stepsRootppmpppmm.drop 468).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 480) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
