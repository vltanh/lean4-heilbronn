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

theorem areaRootppmpppmmSlice4 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 48) ((stepsRootppmpppmm.drop 48).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 60) := by decide +kernel

theorem areaRootppmpppmmSlice5 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 60) ((stepsRootppmpppmm.drop 60).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 72) := by decide +kernel

theorem areaRootppmpppmmSlice6 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 72) ((stepsRootppmpppmm.drop 72).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 84) := by decide +kernel

theorem areaRootppmpppmmSlice7 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 84) ((stepsRootppmpppmm.drop 84).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 96) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
