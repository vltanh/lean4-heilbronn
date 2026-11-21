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

theorem areaRootpmmpmmmpmmSlice64 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 768) ((stepsRootpmmpmmmpmm.drop 768).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 780) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice65 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 780) ((stepsRootpmmpmmmpmm.drop 780).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 792) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice66 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 792) ((stepsRootpmmpmmmpmm.drop 792).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 804) := by decide +kernel

theorem areaRootpmmpmmmpmmSlice67 :
    runArea tableRootpmmpmmmpmm (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 804) ((stepsRootpmmpmmmpmm.drop 804).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 816) := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
