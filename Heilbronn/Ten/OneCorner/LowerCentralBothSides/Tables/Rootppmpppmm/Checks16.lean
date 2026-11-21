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

theorem areaRootppmpppmmSlice60 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 720) ((stepsRootppmpppmm.drop 720).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 732) := by decide +kernel

theorem areaRootppmpppmmSlice61 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 732) ((stepsRootppmpppmm.drop 732).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 744) := by decide +kernel

theorem areaRootppmpppmmSlice62 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 744) ((stepsRootppmpppmm.drop 744).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 756) := by decide +kernel

theorem areaRootppmpppmmSlice63 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 756) ((stepsRootppmpppmm.drop 756).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 768) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
