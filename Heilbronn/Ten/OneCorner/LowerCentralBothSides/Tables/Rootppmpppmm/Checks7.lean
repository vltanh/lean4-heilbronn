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

theorem areaRootppmpppmmSlice24 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 288) ((stepsRootppmpppmm.drop 288).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 300) := by decide +kernel

theorem areaRootppmpppmmSlice25 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 300) ((stepsRootppmpppmm.drop 300).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 312) := by decide +kernel

theorem areaRootppmpppmmSlice26 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 312) ((stepsRootppmpppmm.drop 312).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 324) := by decide +kernel

theorem areaRootppmpppmmSlice27 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 324) ((stepsRootppmpppmm.drop 324).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 336) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
