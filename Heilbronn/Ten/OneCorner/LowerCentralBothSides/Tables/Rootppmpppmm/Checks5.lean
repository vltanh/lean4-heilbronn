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

theorem areaRootppmpppmmSlice16 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 192) ((stepsRootppmpppmm.drop 192).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 204) := by decide +kernel

theorem areaRootppmpppmmSlice17 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 204) ((stepsRootppmpppmm.drop 204).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 216) := by decide +kernel

theorem areaRootppmpppmmSlice18 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 216) ((stepsRootppmpppmm.drop 216).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 228) := by decide +kernel

theorem areaRootppmpppmmSlice19 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 228) ((stepsRootppmpppmm.drop 228).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 240) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
