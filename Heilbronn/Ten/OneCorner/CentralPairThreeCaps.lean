module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.Coverage
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AffineData
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalData

/-! Two central points with one point in each of the right, top and left cells. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)

set_option maxHeartbeats 0
set_option maxRecDepth 65536


private theorem traces_checked (i : Fin 58) :
    replaySigns (initial ++ pathFacts i.val) (signTrace i.val) = some (knownSigns i.val) := by
  fin_cases i
  · exact replayrmmmmmmmmmmm
  · exact replayrmmmmmmmmmmp
  · exact replayrmmmmmmmmmpm
  · exact replayrmmmmmmmmmpp
  · exact replayrmmmmmmmmpm
  · exact replayrmmmmmmmmppm
  · exact replayrmmmmmmmmppp
  · exact replayrmmmmmmmp
  · exact replayrmmmmmmpmmm
  · exact replayrmmmmmmpmmpmmm
  · exact replayrmmmmmmpmmpmmpm
  · exact replayrmmmmmmpmmpmmpp
  · exact replayrmmmmmmpmmpmpm
  · exact replayrmmmmmmpmmpmpp
  · exact replayrmmmmmmpmmpp
  · exact replayrmmmmmmpmp
  · exact replayrmmmmmmppmm
  · exact replayrmmmmmmppmpmm
  · exact replayrmmmmmmppmpmpm
  · exact replayrmmmmmmppmpmppm
  · exact replayrmmmmmmppmpmppp
  · exact replayrmmmmmmppmppmmm
  · exact replayrmmmmmmppmppmmp
  · exact replayrmmmmmmppmppmpm
  · exact replayrmmmmmmppmppmpp
  · exact replayrmmmmmmppmpppm
  · exact replayrmmmmmmppmppppm
  · exact replayrmmmmmmppmppppp
  · exact replayrmmmmmmppp
  · exact replayrmmmmmpmmm
  · exact replayrmmmmmpmmp
  · exact replayrmmmmmpmpm
  · exact replayrmmmmmpmpp
  · exact replayrmmmmmpp
  · exact replayrmmmmp
  · exact replayrmmmp
  · exact replayrmmpmmm
  · exact replayrmmpmmp
  · exact replayrmmpmpm
  · exact replayrmmpmpp
  · exact replayrmmppm
  · exact replayrmmppp
  · exact replayrmpmmm
  · exact replayrmpmmp
  · exact replayrmpmpm
  · exact replayrmpmppm
  · exact replayrmpmpppmm
  · exact replayrmpmpppmp
  · exact replayrmpmpppp
  · exact replayrmppm
  · exact replayrmpppm
  · exact replayrmpppp
  · exact replayrpmmm
  · exact replayrpmmp
  · exact replayrpmp
  · exact replayrppm
  · exact replayrpppm
  · exact replayrpppp

private theorem stages_checked (i : Fin 58) :
    (stages i.val).check (knownSigns i.val) = true := by
  fin_cases i
  · exact stagermmmmmmmmmmm_checked
  · exact stagermmmmmmmmmmp_checked
  · exact stagermmmmmmmmmpm_checked
  · exact stagermmmmmmmmmpp_checked
  · exact stagermmmmmmmmpm_checked
  · exact stagermmmmmmmmppm_checked
  · exact stagermmmmmmmmppp_checked
  · exact stagermmmmmmmp_checked
  · exact stagermmmmmmpmmm_checked
  · exact stagermmmmmmpmmpmmm_checked
  · exact stagermmmmmmpmmpmmpm_checked
  · exact stagermmmmmmpmmpmmpp_checked
  · exact stagermmmmmmpmmpmpm_checked
  · exact stagermmmmmmpmmpmpp_checked
  · exact stagermmmmmmpmmpp_checked
  · exact stagermmmmmmpmp_checked
  · exact stagermmmmmmppmm_checked
  · exact stagermmmmmmppmpmm_checked
  · exact stagermmmmmmppmpmpm_checked
  · exact stagermmmmmmppmpmppm_checked
  · exact stagermmmmmmppmpmppp_checked
  · exact stagermmmmmmppmppmmm_checked
  · exact stagermmmmmmppmppmmp_checked
  · exact stagermmmmmmppmppmpm_checked
  · exact stagermmmmmmppmppmpp_checked
  · exact stagermmmmmmppmpppm_checked
  · exact stagermmmmmmppmppppm_checked
  · exact stagermmmmmmppmppppp_checked
  · exact stagermmmmmmppp_checked
  · exact stagermmmmmpmmm_checked
  · exact stagermmmmmpmmp_checked
  · exact stagermmmmmpmpm_checked
  · exact stagermmmmmpmpp_checked
  · exact stagermmmmmpp_checked
  · exact stagermmmmp_checked
  · exact stagermmmp_checked
  · exact stagermmpmmm_checked
  · exact stagermmpmmp_checked
  · exact stagermmpmpm_checked
  · exact stagermmpmpp_checked
  · exact stagermmppm_checked
  · exact stagermmppp_checked
  · exact stagermpmmm_checked
  · exact stagermpmmp_checked
  · exact stagermpmpm_checked
  · exact stagermpmppm_checked
  · exact stagermpmpppmm_checked
  · exact stagermpmpppmp_checked
  · exact stagermpmpppp_checked
  · exact stagermppm_checked
  · exact stagermpppm_checked
  · exact stagermpppp_checked
  · exact stagerpmmm_checked
  · exact stagerpmmp_checked
  · exact stagerpmp_checked
  · exact stagerppm_checked
  · exact stagerpppm_checked
  · exact stagerpppp_checked

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

private theorem Core.common_bounds (S : Core h c d f Y Z P Q R) :
    ∀ u ∈ commonBounds, u.Holds z := by
  have ht := S.replay_signs (S.initial_signs.append (by simp [pathroot,AllHold])) replayroot
  have checked := S.scalar_sound ht stageroot_checked
  have hp := S.physical_factors ht checked sourcesroot_checked
  have hb := refineBox_sound S.physical_box hp cutsroot_checked
  intro u hu
  simp only [commonBounds,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CoordinateCertificate.sound hb hp coordinate0_checked
  · exact CoordinateCertificate.sound hb hp coordinate1_checked
  · exact CoordinateCertificate.sound hb hp coordinate2_checked
  · exact CoordinateCertificate.sound hb hp coordinate3_checked
  · exact CoordinateCertificate.sound hb hp coordinate4_checked
  · exact CoordinateCertificate.sound hb hp coordinate5_checked
  · exact CoordinateCertificate.sound hb hp coordinate6_checked
  · exact CoordinateCertificate.sound hb hp coordinate7_checked
  · exact CoordinateCertificate.sound hb hp coordinate8_checked
  · exact CoordinateCertificate.sound hb hp coordinate9_checked
  · exact CoordinateCertificate.sound hb hp coordinate10_checked
  · exact CoordinateCertificate.sound hb hp coordinate11_checked
  · exact CoordinateCertificate.sound hb hp coordinate12_checked
  · exact CoordinateCertificate.sound hb hp coordinate13_checked
  · exact CoordinateCertificate.sound hb hp coordinate14_checked
  · exact CoordinateCertificate.sound hb hp coordinate15_checked
  · exact CoordinateCertificate.sound hb hp coordinate16_checked
  · exact CoordinateCertificate.sound hb hp coordinate17_checked
  · exact CoordinateCertificate.sound hb hp coordinate18_checked
  · exact CoordinateCertificate.sound hb hp coordinate19_checked
  · exact CoordinateCertificate.sound hb hp coordinate20_checked
  · exact CoordinateCertificate.sound hb hp coordinate21_checked
  · exact CoordinateCertificate.sound hb hp coordinate22_checked

private theorem physical_at {ps : List Polynomial} {x : ℕ → ℝ} {i : ℕ}
    (hp : ∀ p ∈ ps, 0 ≤ p.eval x) (hi : i < ps.length) : 0 ≤ ps[i]!.eval x := by
  rw [getElem!_pos ps i hi]
  exact hp ps[i] (List.getElem_mem hi)

theorem Core.excluded (S : Core h c d f Y Z P Q R) : False := by
  have base := S.common_bounds
  apply S.excluded_of_leaves
  intro i hp
  have ht := S.replay_signs (S.initial_signs.append hp) (traces_checked i)
  have records := S.scalar_sound ht (stages_checked i)
  fin_cases i
  · exact S.affine_false ht records affinermmmmmmmmmmm_checked
  · exact S.interval_false records intervalrmmmmmmmmmmp_checked
  · exact S.affine_false ht records affinermmmmmmmmmpm_checked
  · exact S.interval_false records intervalrmmmmmmmmmpp_checked
  · exact S.interval_false records intervalrmmmmmmmmpm_checked
  · exact S.affine_false ht records affinermmmmmmmmppm_checked
  · exact S.affine_false ht records affinermmmmmmmmppp_checked
  · exact S.affine_false ht records affinermmmmmmmp_checked
  · exact S.affine_false ht records affinermmmmmmpmmm_checked
  · exact S.affine_false ht records affinermmmmmmpmmpmmm_checked
  · exact S.affine_false ht records affinermmmmmmpmmpmmpm_checked
  · exact S.affine_false ht records affinermmmmmmpmmpmmpp_checked
  · exact S.affine_false ht records affinermmmmmmpmmpmpm_checked
  · exact S.affine_false ht records affinermmmmmmpmmpmpp_checked
  · exact S.affine_false ht records affinermmmmmmpmmpp_checked
  · exact S.affine_false ht records affinermmmmmmpmp_checked
  · exact S.affine_false ht records affinermmmmmmppmm_checked
  · exact S.affine_false ht records affinermmmmmmppmpmm_checked
  · exact S.affine_false ht records affinermmmmmmppmpmpm_checked
  · exact S.interval_false records intervalrmmmmmmppmpmppm_checked
  · exact S.interval_false records intervalrmmmmmmppmpmppp_checked
  · exact S.interval_false records intervalrmmmmmmppmppmmm_checked
  · exact S.affine_false ht records affinermmmmmmppmppmmp_checked
  · exact S.affine_false ht records affinermmmmmmppmppmpm_checked
  · exact S.affine_false ht records affinermmmmmmppmppmpp_checked
  · exact S.interval_false records intervalrmmmmmmppmpppm_checked
  · exact S.affine_false ht records affinermmmmmmppmppppm_checked
  · exact S.interval_false records intervalrmmmmmmppmppppp_checked
  · exact S.affine_false ht records affinermmmmmmppp_checked
  · have hn := S.physical_factors ht records sourcesrmmmmmpmmm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmmmmpmmm_checked
    have hfin := refineBox_sound hm hn cutsrmmmmmpmmm_checked
    exact Combination.false_of_check hfin hn endrmmmmmpmmm_checked
  · exact S.affine_false ht records affinermmmmmpmmp_checked
  · have hn := S.physical_factors ht records sourcesrmmmmmpmpm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmmmmpmpm_checked
    have hfin := refineBox_sound hm hn cutsrmmmmmpmpm_checked
    exact Combination.false_of_check hfin hn endrmmmmmpmpm_checked
  · exact S.affine_false ht records affinermmmmmpmpp_checked
  · exact S.affine_false ht records affinermmmmmpp_checked
  · have hn := S.physical_factors ht records sourcesrmmmmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmmmp_checked
    have hfin := refineBox_sound hm hn cutsrmmmmp_checked
    exact Combination.false_of_check hfin hn endrmmmmp_checked
  · have hn := S.physical_factors ht records sourcesrmmmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmmp_checked
    have hfin := refineBox_sound hm hn cutsrmmmp_checked
    exact Combination.false_of_check hfin hn endrmmmp_checked
  · have hn := S.physical_factors ht records sourcesrmmpmmm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmpmmm_checked
    have hfin := refineBox_sound hm hn cutsrmmpmmm_checked
    exact emptyBox_sound endrmmpmmm_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmmpmmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmpmmp_checked
    have hfin := refineBox_sound hm hn cutsrmmpmmp_checked
    exact Combination.false_of_check hfin hn endrmmpmmp_checked
  · have hn := S.physical_factors ht records sourcesrmmpmpm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmpmpm_checked
    have hfin := refineBox_sound hm hn cutsrmmpmpm_checked
    exact Combination.false_of_check hfin hn endrmmpmpm_checked
  · have hn := S.physical_factors ht records sourcesrmmpmpp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmpmpp_checked
    have hfin := refineBox_sound hm hn cutsrmmpmpp_checked
    exact Combination.false_of_check hfin hn endrmmpmpp_checked
  · have hn := S.physical_factors ht records sourcesrmmppm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmppm_checked
    have hfin := refineBox_sound hm hn cutsrmmppm_checked
    exact Combination.false_of_check hfin hn endrmmppm_checked
  · have hn := S.physical_factors ht records sourcesrmmppp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmmppp_checked
    have hfin := refineBox_sound hm hn cutsrmmppp_checked
    exact Combination.false_of_check hfin hn endrmmppp_checked
  · have hn := S.physical_factors ht records sourcesrmpmmm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmmm_checked
    have hfin := refineBox_sound hm hn cutsrmpmmm_checked
    exact emptyBox_sound endrmpmmm_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmpmmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmmp_checked
    have hfin := refineBox_sound hm hn cutsrmpmmp_checked
    exact emptyBox_sound endrmpmmp_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmpmpm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmpm_checked
    have hfin := refineBox_sound hm hn cutsrmpmpm_checked
    exact Combination.false_of_check hfin hn endrmpmpm_checked
  · have hn := S.physical_factors ht records sourcesrmpmppm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmppm_checked
    have hfin := refineBox_sound hm hn cutsrmpmppm_checked
    exact emptyBox_sound endrmpmppm_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmpmpppmm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmpppmm_checked
    have hfin := refineBox_sound hm hn cutsrmpmpppmm_checked
    exact emptyBox_sound endrmpmpppmm_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmpmpppmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmpppmp_checked
    have hfin := refineBox_sound hm hn cutsrmpmpppmp_checked
    exact Combination.false_of_check hfin hn endrmpmpppmp_checked
  · have hn := S.physical_factors ht records sourcesrmpmpppp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpmpppp_checked
    have hfin := refineBox_sound hm hn cutsrmpmpppp_checked
    exact Combination.false_of_check hfin hn endrmpmpppp_checked
  · have hn := S.physical_factors ht records sourcesrmppm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmppm_checked
    have hfin := refineBox_sound hm hn cutsrmppm_checked
    exact emptyBox_sound endrmppm_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmpppm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpppm_checked
    have hfin := refineBox_sound hm hn cutsrmpppm_checked
    exact emptyBox_sound endrmpppm_checked hfin (physical_at hn (by decide +kernel))
  · have hn := S.physical_factors ht records sourcesrmpppp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrmpppp_checked
    have hfin := refineBox_sound hm hn cutsrmpppp_checked
    exact Combination.false_of_check hfin hn endrmpppp_checked
  · have hn := S.physical_factors ht records sourcesrpmmm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrpmmm_checked
    have hfin := refineBox_sound hm hn cutsrpmmm_checked
    exact Combination.false_of_check hfin hn endrpmmm_checked
  · have hn := S.physical_factors ht records sourcesrpmmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrpmmp_checked
    have hfin := refineBox_sound hm hn cutsrpmmp_checked
    exact Combination.false_of_check hfin hn endrpmmp_checked
  · have hn := S.physical_factors ht records sourcesrpmp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrpmp_checked
    have hfin := refineBox_sound hm hn cutsrpmp_checked
    exact Combination.false_of_check hfin hn endrpmp_checked
  · have hn := S.physical_factors ht records sourcesrppm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrppm_checked
    have hfin := refineBox_sound hm hn cutsrppm_checked
    exact Combination.false_of_check hfin hn endrppm_checked
  · have hn := S.physical_factors ht records sourcesrpppm_checked
    have hm := applyGlobals_sound S.physical_box base globalsrpppm_checked
    have hfin := refineBox_sound hm hn cutsrpppm_checked
    exact Combination.false_of_check hfin hn endrpppm_checked
  · have hn := S.physical_factors ht records sourcesrpppp_checked
    have hm := applyGlobals_sound S.physical_box base globalsrpppp_checked
    have hfin := refineBox_sound hm hn cutsrpppp_checked
    exact Combination.false_of_check hfin hn endrpppp_checked


end

theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hc : 2 ≤ cellCount h c d f X .central) (hp : 0 < cellCount h c d f X .right)
    (hq : 0 < cellCount h c d f X .top) (hr : 0 < cellCount h c d f X .left) :
    minTriangleArea (config h c d f X) < 93/2000 :=
  minTriangleArea_lt_of_excluded (fun S => S.excluded) ha hs hc hp hq hr

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
