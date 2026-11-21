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

theorem areaRootpppmmmpmmSlice4 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 48) ((stepsRootpppmmmpmm.drop 48).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 60) := by decide +kernel

theorem areaRootpppmmmpmmSlice5 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 60) ((stepsRootpppmmmpmm.drop 60).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 72) := by decide +kernel

theorem areaRootpppmmmpmmSlice6 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 72) ((stepsRootpppmmmpmm.drop 72).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 84) := by decide +kernel

theorem areaRootpppmmmpmmSlice7 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 84) ((stepsRootpppmmmpmm.drop 84).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 96) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
