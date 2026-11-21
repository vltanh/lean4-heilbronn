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

theorem areaRootpmmpmmmpmmSlice48 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 576) ((stepsRootpmmpmmmpmm.drop 576).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 588) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice49 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 588) ((stepsRootpmmpmmmpmm.drop 588).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 600) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice50 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 600) ((stepsRootpmmpmmmpmm.drop 600).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 612) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice51 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 612) ((stepsRootpmmpmmmpmm.drop 612).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 624) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
