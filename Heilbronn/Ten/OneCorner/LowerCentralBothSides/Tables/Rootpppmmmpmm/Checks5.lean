module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Data

/-! Exact signed and affine deductions for rootpppmmmpmm. -/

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

theorem areaRootpppmmmpmmSlice16 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 192) ((stepsRootpppmmmpmm.drop 192).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 204) := by decide +kernel

theorem areaRootpppmmmpmmSlice17 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 204) ((stepsRootpppmmmpmm.drop 204).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 216) := by decide +kernel

theorem areaRootpppmmmpmmSlice18 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 216) ((stepsRootpppmmmpmm.drop 216).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 228) := by decide +kernel

theorem areaRootpppmmmpmmSlice19 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 228) ((stepsRootpppmmmpmm.drop 228).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 240) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
