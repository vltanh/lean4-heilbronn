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

theorem areaRootppmpppmmSlice52 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 624) ((stepsRootppmpppmm.drop 624).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 636) := by decide +kernel

theorem areaRootppmpppmmSlice53 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 636) ((stepsRootppmpppmm.drop 636).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 648) := by decide +kernel

theorem areaRootppmpppmmSlice54 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 648) ((stepsRootppmpppmm.drop 648).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 660) := by decide +kernel

theorem areaRootppmpppmmSlice55 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 660) ((stepsRootppmpppmm.drop 660).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 672) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
