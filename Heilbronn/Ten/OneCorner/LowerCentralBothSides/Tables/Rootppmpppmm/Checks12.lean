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

theorem areaRootppmpppmmSlice44 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 528) ((stepsRootppmpppmm.drop 528).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 540) := by decide +kernel

theorem areaRootppmpppmmSlice45 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 540) ((stepsRootppmpppmm.drop 540).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 552) := by decide +kernel

theorem areaRootppmpppmmSlice46 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 552) ((stepsRootppmpppmm.drop 552).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 564) := by decide +kernel

theorem areaRootppmpppmmSlice47 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 564) ((stepsRootppmpppmm.drop 564).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 576) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
