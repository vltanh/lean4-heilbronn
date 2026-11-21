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

theorem areaRootpppmmmpmmSlice12 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 144) ((stepsRootpppmmmpmm.drop 144).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 156) := by decide +kernel

theorem areaRootpppmmmpmmSlice13 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 156) ((stepsRootpppmmmpmm.drop 156).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 168) := by decide +kernel

theorem areaRootpppmmmpmmSlice14 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 168) ((stepsRootpppmmmpmm.drop 168).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 180) := by decide +kernel

theorem areaRootpppmmmpmmSlice15 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 180) ((stepsRootpppmmmpmm.drop 180).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 192) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
