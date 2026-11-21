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

theorem areaRootpppmmmpmmSlice0 :
    runArea tableRootpppmmmpmm (seedRecords seedsRootpppmmmpmm) ((stepsRootpppmmmpmm.drop 0).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 12) := by decide +kernel

theorem areaRootpppmmmpmmSlice1 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 12) ((stepsRootpppmmmpmm.drop 12).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 24) := by decide +kernel

theorem areaRootpppmmmpmmSlice2 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 24) ((stepsRootpppmmmpmm.drop 24).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 36) := by decide +kernel

theorem areaRootpppmmmpmmSlice3 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 36) ((stepsRootpppmmmpmm.drop 36).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 48) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
