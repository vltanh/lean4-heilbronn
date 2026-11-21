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

theorem areaRootppmpppmmSlice28 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 336) ((stepsRootppmpppmm.drop 336).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 348) := by decide +kernel

theorem areaRootppmpppmmSlice29 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 348) ((stepsRootppmpppmm.drop 348).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 360) := by decide +kernel

theorem areaRootppmpppmmSlice30 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 360) ((stepsRootppmpppmm.drop 360).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 372) := by decide +kernel

theorem areaRootppmpppmmSlice31 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 372) ((stepsRootppmpppmm.drop 372).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 384) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
