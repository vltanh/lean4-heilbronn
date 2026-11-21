module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarData

/-! One lower point, two central points, and a right-side pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)

def leafOK (id : ℕ) (tb : List SFact) : Bool :=
  match endAt id, scalarAt id with
  | some g, none => g.check tb
  | none, some s => s.check tb
  | _, _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem leaf_checked (i : Fin 108) :
    (replaySigns (initial ++ pathFacts i.val) (signSteps i.val)).any (leafOK i.val) = true := by
  fin_cases i
  · exact signsrmpp_checked
  · exact scalarrmmpp_checked
  · exact signsrmpmm_checked
  · exact scalarrpmpm_checked
  · exact signsrpppp_checked
  · exact scalarrmmmpp_checked
  · exact signsrmmpmm_checked
  · exact scalarrmpmpm_checked
  · exact scalarrmpmpp_checked
  · exact scalarrpmppp_checked
  · exact scalarrpppmp_checked
  · exact signsrmmmmmm_checked
  · exact signsrmmmmpp_checked
  · exact signsrmmmpmm_checked
  · exact scalarrmmpmpm_checked
  · exact scalarrmmpmpp_checked
  · exact signsrpmmmpm_checked
  · exact signsrpmmmpp_checked
  · exact signsrpmmpmm_checked
  · exact scalarrpmppmm_checked
  · exact scalarrpmppmp_checked
  · exact signsrppmpmm_checked
  · exact signsrpppmmm_checked
  · exact scalarrmmmmmpp_checked
  · exact signsrmmmmpmm_checked
  · exact scalarrmmmpmpm_checked
  · exact scalarrmmmpmpp_checked
  · exact scalarrpmmmmmm_checked
  · exact signsrpmmmmmp_checked
  · exact scalarrpmmmmpm_checked
  · exact signsrpmmmmpp_checked
  · exact scalarrpmmpppp_checked
  · exact signsrppmmmmm_checked
  · exact signsrppmmmmp_checked
  · exact signsrppmmmpp_checked
  · exact signsrppmmpmm_checked
  · exact scalarrppmpmpm_checked
  · exact scalarrppmpppm_checked
  · exact scalarrppmpppp_checked
  · exact scalarrmmmmmpmp_checked
  · exact scalarrmmmmpmpm_checked
  · exact scalarrmmmmpmpp_checked
  · exact scalarrpmmpmpmm_checked
  · exact signsrpmmpmppm_checked
  · exact signsrpmmpmppp_checked
  · exact signsrpmmppmpm_checked
  · exact signsrpmmppmpp_checked
  · exact signsrppmmmpmp_checked
  · exact signsrppmmppmm_checked
  · exact signsrppmmpppm_checked
  · exact scalarrppmpmppp_checked
  · exact signsrppmppmmm_checked
  · exact scalarrppmppmpm_checked
  · exact scalarrppmppmpp_checked
  · exact scalarrpppmmpmm_checked
  · exact signsrpppmmpmp_checked
  · exact signsrpppmmppm_checked
  · exact scalarrpppmmppp_checked
  · exact scalarrmmmmmpmmm_checked
  · exact signsrmmmmmpmmp_checked
  · exact scalarrpmmppmmmm_checked
  · exact scalarrpmmpppmmm_checked
  · exact scalarrpmmpppmmp_checked
  · exact scalarrpmmpppmpp_checked
  · exact signsrppmmmpmmm_checked
  · exact signsrppmmmpmmp_checked
  · exact scalarrppmmpmpmm_checked
  · exact scalarrppmmpmppm_checked
  · exact signsrppmmppmpp_checked
  · exact signsrppmmppppp_checked
  · exact scalarrppmpmppmm_checked
  · exact scalarrppmpmppmp_checked
  · exact scalarrppmppmmpm_checked
  · exact scalarrppmppmmpp_checked
  · exact scalarrpmmpmpmpmm_checked
  · exact scalarrpmmpmpmpmp_checked
  · exact scalarrpmmpmpmppp_checked
  · exact scalarrpmmppmmmpm_checked
  · exact signsrpmmppmmmpp_checked
  · exact scalarrpmmppmmpmm_checked
  · exact signsrpmmppmmppm_checked
  · exact scalarrpmmpppmpmp_checked
  · exact scalarrppmmpmpmpm_checked
  · exact scalarrppmmpmpmpp_checked
  · exact scalarrppmmpmpppp_checked
  · exact scalarrppmmppmpmm_checked
  · exact scalarrppmmppppmp_checked
  · exact scalarrpmmpmpmppmp_checked
  · exact scalarrpmmppmmpmpm_checked
  · exact signsrpmmppmmpmpp_checked
  · exact scalarrpmmppmmpppm_checked
  · exact scalarrpmmpppmpmmm_checked
  · exact scalarrpmmpppmpmmp_checked
  · exact scalarrppmmpmpppmp_checked
  · exact scalarrppmmppmpmpp_checked
  · exact scalarrppmmppppmmm_checked
  · exact scalarrppmmppppmmp_checked
  · exact scalarrpmmpmpmppmmp_checked
  · exact scalarrpmmppmmppppm_checked
  · exact scalarrpmmppmmppppp_checked
  · exact signsrppmmpmpppmmm_checked
  · exact scalarrppmmpmpppmmp_checked
  · exact signsrppmmppmpmpmm_checked
  · exact signsrpmmpmpmppmmmm_checked
  · exact scalarrppmmppmpmpmpm_checked
  · exact signsrppmmppmpmpmpp_checked
  · exact scalarrpmmpmpmppmmmpm_checked
  · exact scalarrpmmpmpmppmmmpp_checked

def spec : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 108) && pathFacts id == fs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tree_checked : checkTree spec [] tree = true := by decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

private theorem Core.leaf_false (S : Core h c d f Y Z P Q R) (i : Fin 108)
    (hs : AllHold (SFact.Holds V) (pathFacts i.val)) : False := by
  have hc := leaf_checked i
  rcases he : replaySigns (initial ++ pathFacts i.val) (signSteps i.val) with _ | tb
  · simp [he] at hc
  have ht := S.replay_signs (S.initial_signs.append hs) he
  have hh : leafOK i.val tb = true := by simpa [he] using hc
  unfold leafOK at hh
  rcases hg : endAt i.val with _ | g <;> rcases hf : scalarAt i.val with _ | l <;> simp only [hg,hf] at hh
  · contradiction
  · exact S.scalar_false ht hh
  · exact S.geometric_false ht hh
  · contradiction

theorem Core.excluded (S : Core h c d f Y Z P Q R) : False := by
  have b {fs : List SFact} (t : Pentagon.Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ spec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [spec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := spec) (Holds := SFact.Holds V)
    (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [spec] at he) ?_ ?_ (by simp [AllHold]) tree_checked
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.domain.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs id hf ht
    simp only [spec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact S.leaf_false ⟨id,ht.1⟩ (ht.2.symm ▸ hf)

end

theorem minTriangleArea_lt_of_right {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : 0 < cellCount h c d f X .lower) (hc : 2 ≤ cellCount h c d f X .central)
    (hr : 2 ≤ cellCount h c d f X .right) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core ha hs hm hl hc hr
  exact S.excluded

theorem minTriangleArea_lt_of_left {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : 0 < cellCount h c d f X .lower) (hc : 2 ≤ cellCount h c d f X .central)
    (hr : 2 ≤ cellCount h c d f X .left) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  rw [← minTriangleArea_transpose h c d f X]
  exact minTriangleArea_lt_of_right (X := transpose ∘ X) (anchors_transpose ha)
    (fun i => unitSquare_transpose (hs i))
    ((cellCount_transpose h c d f X .lower).symm ▸ hl)
    ((cellCount_transpose h c d f X .central).symm ▸ hc)
    ((cellCount_transpose h c d f X .left).symm ▸ hr)

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
