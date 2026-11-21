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

theorem areaRootppmpppmmSlice8 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 96) ((stepsRootppmpppmm.drop 96).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 108) := by decide +kernel

theorem areaRootppmpppmmSlice9 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 108) ((stepsRootppmpppmm.drop 108).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 120) := by decide +kernel

theorem areaRootppmpppmmSlice10 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 120) ((stepsRootppmpppmm.drop 120).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 132) := by decide +kernel

theorem areaRootppmpppmmSlice11 :
    runArea tableRootppmpppmm (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 132) ((stepsRootppmpppmm.drop 132).take 12) =
      some (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 144) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
