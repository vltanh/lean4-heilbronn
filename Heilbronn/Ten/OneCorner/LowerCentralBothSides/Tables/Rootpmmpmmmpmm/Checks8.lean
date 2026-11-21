module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Data

/-! Exact signed and affine deductions for rootpmmpmmmpmm. -/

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

theorem areaRootpmmpmmmpmmSlice28 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 336) ((stepsRootpmmpmmmpmm.drop 336).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 348) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice29 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 348) ((stepsRootpmmpmmmpmm.drop 348).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 360) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice30 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 360) ((stepsRootpmmpmmmpmm.drop 360).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 372) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice31 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 372) ((stepsRootpmmpmmmpmm.drop 372).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 384) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
