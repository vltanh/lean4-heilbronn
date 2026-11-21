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

theorem areaRootpmmpmmmpmmSlice32 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 384) ((stepsRootpmmpmmmpmm.drop 384).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 396) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice33 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 396) ((stepsRootpmmpmmmpmm.drop 396).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 408) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice34 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 408) ((stepsRootpmmpmmmpmm.drop 408).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 420) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice35 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 420) ((stepsRootpmmpmmmpmm.drop 420).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 432) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
