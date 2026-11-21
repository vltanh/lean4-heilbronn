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

theorem areaRootppmpppmmSlice0 :
    runArea tableRootppmpppmm (seedRecords seedsRootppmpppmm) ((stepsRootppmpppmm.drop 0).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 12) := by decide +kernel

theorem areaRootppmpppmmSlice1 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 12) ((stepsRootppmpppmm.drop 12).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 24) := by decide +kernel

theorem areaRootppmpppmmSlice2 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 24) ((stepsRootppmpppmm.drop 24).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 36) := by decide +kernel

theorem areaRootppmpppmmSlice3 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 36) ((stepsRootppmpppmm.drop 36).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 48) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
