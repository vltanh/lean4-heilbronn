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

theorem areaRootpppmmmpmmSlice8 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 96) ((stepsRootpppmmmpmm.drop 96).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 108) := by decide +kernel

theorem areaRootpppmmmpmmSlice9 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 108) ((stepsRootpppmmmpmm.drop 108).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 120) := by decide +kernel

theorem areaRootpppmmmpmmSlice10 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 120) ((stepsRootpppmmmpmm.drop 120).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 132) := by decide +kernel

theorem areaRootpppmmmpmmSlice11 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 132) ((stepsRootpppmmmpmm.drop 132).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 144) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
