module

public import Heilbronn.Ten.OneCorner.Catalogue
public import Heilbronn.Ten.OneCorner.Pentagon
public import Heilbronn.Ten.OneCorner.TopPair
public import Heilbronn.Ten.OneCorner.SidePairOppositeTop
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral
public import Heilbronn.Ten.OneCorner.ThreeTopSide
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
public import Heilbronn.Ten.OneCorner.ThreeLowerSideTop
public import Heilbronn.Ten.OneCorner.ThreeLowerSideCentral
public import Heilbronn.Ten.OneCorner.ThreeLowerOneTop
public import Heilbronn.Ten.OneCorner.TwoLowerThreeCaps
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop
public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

/-! The remaining exterior placements after excluding the exact pentagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

/-- The exterior rows after the top and side occupancy theorems. -/
def remainingExteriorRows : Finset Occupancies :=
  exteriorRows \ {(0,1,1,2,1), (1,0,1,2,1), (0,1,2,1,1), (1,0,2,1,1), (0,2,2,0,1), (1,1,2,0,1),
    (0,1,1,3,0), (1,0,1,3,0), (3,0,0,2,0), (3,0,1,1,0), (3,1,1,0,0), (3,1,0,1,0),
    (2,0,1,1,1), (2,0,1,2,0), (2,1,1,0,1), (1,2,2,0,0), (0,2,1,1,1), (1,1,1,1,1),
    (0,2,2,1,0), (1,1,2,1,0), (2,0,0,3,0), (2,1,0,2,0), (2,1,1,1,0)}

theorem remaining_count_catalogue {h c d f : ℝ} {X : Fin 5 → Point} (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (hm : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (horder : cellCount h c d f X .left ≤ cellCount h c d f X .right) :
    occupancies h c d f X ∈ remainingExteriorRows := by
  rcases count_catalogue hA hX hm horder with hpent | hrow
  · simp only [occupancies, Prod.mk.injEq] at hpent
    exact (not_lt_of_ge hm (Pentagon.minTriangleArea_lt hA hX (by omega) (by omega) (by omega))).elim
  refine Finset.mem_sdiff.mpr ⟨hrow, ?_⟩
  intro he
  simp only [Finset.mem_insert, Finset.mem_singleton, occupancies, Prod.mk.injEq] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | hcounts
  · exact not_top_pair_both_side_counts hA hX hm (by omega) (by omega) (by omega)
  · exact not_top_pair_both_side_counts hA hX hm (by omega) (by omega) (by omega)
  · exact side_pair_opposite_top_excluded hA hX hm (Or.inl ⟨by omega, by omega⟩) (by omega)
  · exact side_pair_opposite_top_excluded hA hX hm (Or.inl ⟨by omega, by omega⟩) (by omega)
  · exact right_pair_opposite_central_excluded hA hX hm (by omega) (by omega) (Or.inl (by omega))
  · exact right_pair_opposite_central_excluded hA hX hm (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
  · exact three_top_not_right hA hX hm (by omega) (by omega)
  · exact three_top_not_right hA hX hm (by omega) (by omega)
  · exact not_lt_of_ge hm (ThreeLowerTwoTop.minTriangleArea_lt hA hX (by omega) (by omega))
  · exact not_lt_of_ge hm (ThreeLowerSideTop.minTriangleArea_lt_of_right hA hX (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (ThreeLowerSideCentral.minTriangleArea_lt_of_right hA hX (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (ThreeLowerOneTop.minTriangleArea_lt hA hX (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (TwoLowerThreeCaps.minTriangleArea_lt hA hX (by omega) (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (TwoLowerSideTop.minTriangleArea_lt_of_right hA hX (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (TwoLowerBothSides.minTriangleArea_lt hA hX (by omega) (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (LowerCentralSidePair.minTriangleArea_lt_of_right hA hX (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (CentralPairThreeCaps.minTriangleArea_lt hA hX (by omega) (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (LowerCentralThreeCaps.minTriangleArea_lt hA hX
      (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (CentralPairSidePairTop.minTriangleArea_lt_of_right hA hX
      (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (LowerCentralSidePairTop.minTriangleArea_lt_of_right hA hX
      (by omega) (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (TwoLowerThreeTop.minTriangleArea_lt hA hX (by omega) (by omega))
  · exact not_lt_of_ge hm (TwoLowerCentralTwoTop.minTriangleArea_lt hA hX (by omega) (by omega) (by omega))
  · exact not_lt_of_ge hm (TwoLowerCentralSideTop.minTriangleArea_lt hA hX
      (by omega) (by omega) (by omega) (right := true)
      (by change 0 < cellCount h c d f X .right; omega))

/-- The remaining one-corner theorems, in the counts supplied by the placement catalogue. -/
def ExcludesCounts : Prop :=
  ∀ (h c d f : ℝ) (X : Fin 5 → Point), C1Anchors h c d f → (∀ i, X i ∈ unitSquare) →
    occupancies h c d f X ∈ remainingExteriorRows →
    minTriangleArea (config h c d f X) < Astar

/-- Assembly of the one-corner proof from the exact pentagon and exterior rows. -/
theorem isC1_exclusion_of_cases (counts : ExcludesCounts) {P : Fin 10 → Point} (hC : IsC1 P) :
    minTriangleArea P < Astar := by
  obtain ⟨h,c,d,f,X,hA,hX,rfl⟩ := exists_config hC
  by_contra! hmin
  have hf := threshold_lt_Astar.le.trans hmin
  rcases le_total (cellCount h c d f X .left) (cellCount h c d f X .right) with horder | horder
  · exact (not_lt_of_ge hmin) (counts h c d f X hA hX (remaining_count_catalogue hA hX hf horder))
  · let swap := Heilbronn.Nine.SixBoundary.transpose
    have hmin' : Astar ≤ minTriangleArea (config c h f d (swap ∘ X)) := by
      change Astar ≤ minTriangleArea (config c h f d (Heilbronn.Nine.SixBoundary.transpose ∘ X))
      rwa [minTriangleArea_transpose]
    have hs' : cellCount c h f d (swap ∘ X) .left ≤ cellCount c h f d (swap ∘ X) .right := by
      exact (cellCount_transpose h c d f X .left).symm ▸ (cellCount_transpose h c d f X .right).symm ▸ horder
    exact (not_lt_of_ge hmin') (counts c h f d (swap ∘ X) (anchors_transpose hA)
      (fun i => unitSquare_transpose (hX i)) (remaining_count_catalogue (anchors_transpose hA)
        (fun i => unitSquare_transpose (hX i)) (threshold_lt_Astar.le.trans hmin') hs'))

end Heilbronn.Ten.OneCorner
