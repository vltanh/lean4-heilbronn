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

theorem areaRootppmpppmmSlice12 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 144) ((stepsRootppmpppmm.drop 144).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 156) := by decide +kernel

theorem areaRootppmpppmmSlice13 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 156) ((stepsRootppmpppmm.drop 156).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 168) := by decide +kernel

theorem areaRootppmpppmmSlice14 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 168) ((stepsRootppmpppmm.drop 168).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 180) := by decide +kernel

theorem areaRootppmpppmmSlice15 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 180) ((stepsRootppmpppmm.drop 180).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 192) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
