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

theorem areaRootpmmpmmmpmmSlice0 :
    runArea tableRootpmmpmmmpmm (seedRecords seedsRootpmmpmmmpmm) ((stepsRootpmmpmmmpmm.drop 0).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 12) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice1 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 12) ((stepsRootpmmpmmmpmm.drop 12).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 24) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice2 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 24) ((stepsRootpmmpmmmpmm.drop 24).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 36) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice3 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 36) ((stepsRootpmmpmmmpmm.drop 36).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 48) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
