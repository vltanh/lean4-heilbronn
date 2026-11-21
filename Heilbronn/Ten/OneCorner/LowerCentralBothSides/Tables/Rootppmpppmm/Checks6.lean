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

theorem areaRootppmpppmmSlice20 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 240) ((stepsRootppmpppmm.drop 240).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 252) := by decide +kernel

theorem areaRootppmpppmmSlice21 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 252) ((stepsRootppmpppmm.drop 252).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 264) := by decide +kernel

theorem areaRootppmpppmmSlice22 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 264) ((stepsRootppmpppmm.drop 264).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 276) := by decide +kernel

theorem areaRootppmpppmmSlice23 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 276) ((stepsRootppmpppmm.drop 276).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 288) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
