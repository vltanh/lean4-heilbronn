module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! The two central points and the three individual exterior caps in the C1 normalization. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain)
open Nine.SixBoundary (transpose)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  order : c ≤ h
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : (93/2000 : ℝ) ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  centralY : InCell h c d f Y .central
  centralZ : InCell h c d f Z .central
  rightP : InCell h c d f P .right
  topQ : InCell h c d f Q .top
  leftR : InCell h c d f R .left
  radial : 0 < sarea (0,0) Y Z

theorem exists_core_ordered {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (ho : c ≤ h) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hc : 2 ≤ cellCount h c d f X .central) (hp : 0 < cellCount h c d f X .right)
    (hq : 0 < cellCount h c d f X .top) (hr : 0 < cellCount h c d f X .left) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  obtain ⟨y,hy,z,hz,nyz⟩ := Finset.one_lt_card.mp hc
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hp
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hq
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hr
  have hy := mem_cellLabels.mp hy
  have hz := mem_cellLabels.mp hz
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  have pose {y z : Fin 5} (hy : InCell h c d f (X y) .central)
      (hz : InCell h c d f (X z) .central) (nyz : y ≠ z) (hsg : 0 < sarea (0,0) (X y) (X z)) :
      ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
    have sep := @TopPair.different_cells h c d f X ha hs hm
    have nyp := sep (by decide : Cell.central ≠ .right) hy hp
    have nyq := sep (by decide : Cell.central ≠ .top) hy hq
    have nyr := sep (by decide : Cell.central ≠ .left) hy hr
    have nzp := sep (by decide : Cell.central ≠ .right) hz hp
    have nzq := sep (by decide : Cell.central ≠ .top) hz hq
    have nzr := sep (by decide : Cell.central ≠ .left) hz hr
    have npq := sep (by decide : Cell.right ≠ .top) hp hq
    have npr := sep (by decide : Cell.right ≠ .left) hp hr
    have nqr := sep (by decide : Cell.top ≠ .left) hq hr
    let sel : Fin 5 → Fin 5 := ![y,z,p,q,r]
    have inj : Function.Injective sel := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [sel]
    refine ⟨X y,X z,X p,X q,X r,⟨ha,ho,?_,?_,hy,hz,hp,hq,hr,hsg⟩⟩
    · intro i
      fin_cases i
      exacts [hs y,hs z,hs p,hs q,hs r]
    · refine min_selected (by decide) hm ![0,1,2,3,4] sel (by decide) inj _ ?_
      intro i
      fin_cases i <;> try rfl
      · change config h c d f ![X y,X z,X p,X q,X r] (freeIndex 0) = config h c d f X (freeIndex y)
        rw [config_freeIndex,config_freeIndex]
        rfl
      · change config h c d f ![X y,X z,X p,X q,X r] (freeIndex 1) = config h c d f X (freeIndex z)
        rw [config_freeIndex,config_freeIndex]
        rfl
      · change config h c d f ![X y,X z,X p,X q,X r] (freeIndex 2) = config h c d f X (freeIndex p)
        rw [config_freeIndex,config_freeIndex]
        rfl
      · change config h c d f ![X y,X z,X p,X q,X r] (freeIndex 3) = config h c d f X (freeIndex q)
        rw [config_freeIndex,config_freeIndex]
        rfl
      · change config h c d f ![X y,X z,X p,X q,X r] (freeIndex 4) = config h c d f X (freeIndex r)
        rw [config_freeIndex,config_freeIndex]
        rfl
  have hn : sarea (0,0) (X y) (X z) ≠ 0 := by
    have h := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le hm)
      0 (freeIndex y) (freeIndex z) (anchor_ne_free _ (by decide) _) (freeIndex_ne nyz)
      (anchor_ne_free _ (by decide) _)
    rwa [config_freeIndex,config_freeIndex] at h
  rcases lt_or_gt_of_ne hn with h | h
  · apply pose hz hy nyz.symm
    rw [sarea_swap₂₃]
    exact neg_pos.mpr h
  · exact pose hy hz nyz h

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.domain (S : Core h c d f Y Z P Q R) : Domain V := by
  constructor
  · refine min_sub' S.clearance _ (![0,4,1,2,3,5,6,7,8,9] : Fin 10 → Fin 10)
      ![0,2,3,4,1,5,6,7,8,9] (by decide) (by intro i; fin_cases i <;> rfl) ?_
    intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    all_goals first | exact S.square 0 | exact S.square 1 | exact S.square 2 | exact S.square 3 |
      exact S.square 4 | apply config_mem S.anchors S.square (i := 0) |
      apply config_mem S.anchors S.square (i := 4) | apply config_mem S.anchors S.square (i := 1) |
      apply config_mem S.anchors S.square (i := 2) | apply config_mem S.anchors S.square (i := 3)

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
