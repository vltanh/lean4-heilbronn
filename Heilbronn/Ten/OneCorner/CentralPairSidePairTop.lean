module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Table

/-! The C1 placement with two central points, a side pair, and a top point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.excluded (S : Core h c d f Y Z P Q R) : False := by
  have branch {fs : List SFact} (t : Pentagon.Split) (sg : Bool)
      (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ caseSpec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg], by cases sg <;> simp [caseSpec], ?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := caseSpec) (Holds := SFact.Holds V)
    (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl, zero_le_one⟩)
    (fun _ _ _ he => by simp [caseSpec] at he) ?_ ?_ (by simp [AllHold]) root_checked
  · intro fs t _
    obtain ⟨hi, hj, hk, hij, hjk, hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.domain.nonzero hi hj hk hij hjk hik) with hv | hv
    · exact branch t false hv
    · exact branch t true hv
  · intro fs id hf ht
    simp only [caseSpec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    exact leaf_false S id ht.1 (ht.2 ▸ hf)

end

theorem minTriangleArea_lt_of_right {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hc : 2 ≤ cellCount h c d f X .central) (hp : 2 ≤ cellCount h c d f X .right)
    (hr : 0 < cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core ha hs hm hc hp hr
  exact S.excluded

theorem minTriangleArea_lt_of_left {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hc : 2 ≤ cellCount h c d f X .central) (hp : 2 ≤ cellCount h c d f X .left)
    (hr : 0 < cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  rw [← minTriangleArea_transpose h c d f X]
  exact minTriangleArea_lt_of_right (X := transpose ∘ X) (anchors_transpose ha)
    (fun i => unitSquare_transpose (hs i))
    ((cellCount_transpose h c d f X .central).symm ▸ hc)
    ((cellCount_transpose h c d f X .left).symm ▸ hp)
    ((cellCount_transpose h c d f X .top).symm ▸ hr)

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
