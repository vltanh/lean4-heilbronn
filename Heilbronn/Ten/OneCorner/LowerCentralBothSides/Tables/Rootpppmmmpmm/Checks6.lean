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

theorem areaRootpppmmmpmmSlice20 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 240) ((stepsRootpppmmmpmm.drop 240).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 252) := by decide +kernel

theorem areaRootpppmmmpmmSlice21 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 252) ((stepsRootpppmmmpmm.drop 252).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 264) := by decide +kernel

theorem areaRootpppmmmpmmSlice22 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 264) ((stepsRootpppmmmpmm.drop 264).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 276) := by decide +kernel

theorem areaRootpppmmmpmmSlice23 :
    runArea tableRootpppmmmpmm (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 276) ((stepsRootpppmmmpmm.drop 276).take 12) =
      some (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 288) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
