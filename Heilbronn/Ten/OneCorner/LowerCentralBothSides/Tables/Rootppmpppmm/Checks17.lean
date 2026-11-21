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

theorem areaRootppmpppmmSlice64 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 768) ((stepsRootppmpppmm.drop 768).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 780) := by decide +kernel

theorem areaRootppmpppmmSlice65 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 780) ((stepsRootppmpppmm.drop 780).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 792) := by decide +kernel

theorem areaRootppmpppmmSlice66 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 792) ((stepsRootppmpppmm.drop 792).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 804) := by decide +kernel

theorem areaRootppmpppmmSlice67 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 804) ((stepsRootppmpppmm.drop 804).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 816) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
