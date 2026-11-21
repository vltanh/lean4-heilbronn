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

theorem areaRootppmpppmmSlice68 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 816) ((stepsRootppmpppmm.drop 816).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 828) := by decide +kernel

theorem areaRootppmpppmmSlice69 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 828) ((stepsRootppmpppmm.drop 828).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 840) := by decide +kernel

theorem areaRootppmpppmmSlice70 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 840) ((stepsRootppmpppmm.drop 840).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 852) := by decide +kernel

theorem areaRootppmpppmmSlice71 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 852) ((stepsRootppmpppmm.drop 852).take 5) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 857) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
