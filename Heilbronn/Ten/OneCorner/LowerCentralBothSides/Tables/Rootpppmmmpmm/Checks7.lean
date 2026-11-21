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

theorem areaRootpppmmmpmmSlice24 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 288) ((stepsRootpppmmmpmm.drop 288).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 300) := by decide +kernel

theorem areaRootpppmmmpmmSlice25 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 300) ((stepsRootpppmmmpmm.drop 300).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 312) := by decide +kernel

theorem areaRootpppmmmpmmSlice26 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 312) ((stepsRootpppmmmpmm.drop 312).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 324) := by decide +kernel

theorem areaRootpppmmmpmmSlice27 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 324) ((stepsRootpppmmmpmm.drop 324).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 336) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
