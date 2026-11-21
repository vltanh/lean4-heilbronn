module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.SignData
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AffineTerminal

/-! Coverage of the three-cap sign split and its reduction from the C1 cell counts. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)

def spec : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 58) && pathFacts id == fs

set_option maxRecDepth 32768 in
theorem tree_checked : checkTree spec [] tree = true := by decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.excluded_of_leaves (S : Core h c d f Y Z P Q R)
    (closed : ∀ i : Fin 58, AllHold (SFact.Holds V) (pathFacts i.val) → False) : False := by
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
    exact closed ⟨id,ht.1⟩ (ht.2.symm ▸ hf)

end

theorem minTriangleArea_lt_of_excluded
    (excluded : ∀ {h c d f : ℝ} {Y Z P Q R : Point}, Core h c d f Y Z P Q R → False)
    {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hc : 2 ≤ cellCount h c d f X .central) (hp : 0 < cellCount h c d f X .right)
    (hq : 0 < cellCount h c d f X .top) (hr : 0 < cellCount h c d f X .left) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  rcases le_total c h with ho | ho
  · obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core_ordered ha ho hs hm hc hp hq hr
    exact excluded S
  · have hm' : (93/2000 : ℝ) ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
      rwa [minTriangleArea_transpose h c d f X]
    obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core_ordered (X := transpose ∘ X) (anchors_transpose ha) ho
      (fun i => unitSquare_transpose (hs i)) hm'
      ((cellCount_transpose h c d f X .central).symm ▸ hc)
      ((cellCount_transpose h c d f X .left).symm ▸ hr)
      ((cellCount_transpose h c d f X .top).symm ▸ hq)
      ((cellCount_transpose h c d f X .right).symm ▸ hp)
    exact excluded S

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
