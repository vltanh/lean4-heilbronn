module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain
public import Heilbronn.Ten.OneCorner.TopPair.Geometry
import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Setting

/-! Label the two remaining right and top pair placements in the one-corner family. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.RightTopPair

open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain)

local notation "O" => ((0,0) : Point)
local notation "s" => (93/1000 : ℝ)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : 93/2000 ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  topP : InCell h c d f P .top
  rightQ : InCell h c d f Q .right
  topR : InCell h c d f R .top
  top_order : 0 < sarea (1,d) P R

variable {h c d f : ℝ} {X : Fin 5 → Point}

private theorem label_core (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    {y z q : Fin 5} {u : Cell} (hu : u = .lower ∨ u = .central)
    (hy : InCell h c d f (X y) u) (hz : InCell h c d f (X z) .central) (hyz : y ≠ z)
    (hq : InCell h c d f (X q) .right) (ht : 2 ≤ cellCount h c d f X .top) :
    ∃ P R, Core h c d f (X y) (X z) P (X q) R := by
  obtain ⟨p,hp,r,hr,hpr⟩ := Finset.one_lt_card.mp ht
  have hp := mem_cellLabels.mp hp
  have hr := mem_cellLabels.mp hr
  have sep := @TopPair.different_cells h c d f X ha hs hm
  have huy : u ≠ .right := by rcases hu with rfl | rfl <;> decide
  have hut : u ≠ .top := by rcases hu with rfl | rfl <;> decide
  have hyq := sep huy hy hq
  have hzq := sep (by decide : Cell.central ≠ .right) hz hq
  have choose {p r : Fin 5} (hp : InCell h c d f (X p) .top) (hr : InCell h c d f (X r) .top)
      (hpr : p ≠ r) (hord : 0 < sarea (1,d) (X p) (X r)) :
      ∃ P R, Core h c d f (X y) (X z) P (X q) R := by
    have hyp := sep hut hy hp
    have hyr := sep hut hy hr
    have hzp := sep (by decide : Cell.central ≠ .top) hz hp
    have hzr := sep (by decide : Cell.central ≠ .top) hz hr
    have hqp := sep (by decide : Cell.right ≠ .top) hq hp
    have hqr := sep (by decide : Cell.right ≠ .top) hq hr
    let sel : Fin 5 → Fin 5 := ![y,z,p,q,r]
    have inj : Function.Injective sel := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [sel]
    refine ⟨X p,X r,⟨ha,?_,?_,hp,hq,hr,hord⟩⟩
    · intro i
      fin_cases i
      exacts [hs y,hs z,hs p,hs q,hs r]
    · refine min_selected (by decide) hm ![0,1,2,3,4] sel (by decide) inj _ ?_
      intro i
      refine Fin.addCases (m := 5) (n := 5) (fun j => ?_) (fun j => ?_) i
      · fin_cases j <;> rfl
      · rw [Fin.append_right,Function.comp_apply,config_freeIndex,config_freeIndex]
        fin_cases j <;> rfl
  have hn : sarea (1,d) (X p) (X r) ≠ 0 := by
    have h := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le hm)
      2 (freeIndex p) (freeIndex r) (anchor_ne_free 2 (by decide) p)
      (freeIndex_ne hpr) (anchor_ne_free 2 (by decide) r)
    rwa [config_freeIndex,config_freeIndex] at h
  rcases hn.lt_or_gt with hn | hn
  · apply choose hr hp hpr.symm
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hn
  · exact choose hp hr hpr hn

theorem exists_two_central (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X)) (hc : 2 ≤ cellCount h c d f X .central)
    (hr : 0 < cellCount h c d f X .right) (ht : 2 ≤ cellCount h c d f X .top) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R ∧ InCell h c d f Y .central ∧ InCell h c d f Z .central ∧
      0 < sarea O Y Z := by
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp hc
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hr
  have hy := mem_cellLabels.mp hy
  have hz := mem_cellLabels.mp hz
  have hq := mem_cellLabels.mp hq
  have choose {y z : Fin 5} (hy : InCell h c d f (X y) .central) (hz : InCell h c d f (X z) .central)
      (hyz : y ≠ z) (hsg : 0 < sarea O (X y) (X z)) :
      ∃ Y Z P Q R, Core h c d f Y Z P Q R ∧ InCell h c d f Y .central ∧ InCell h c d f Z .central ∧
        0 < sarea O Y Z := by
    obtain ⟨P,R,S⟩ := label_core ha hs hm (Or.inr rfl) hy hz hyz hq ht
    exact ⟨X y,X z,P,X q,R,S,hy,hz,hsg⟩
  rcases (TwoLowerSideTop.ray_nonzero hm hyz).lt_or_gt with h | h
  · apply choose hz hy hyz.symm
    rw [sarea_swap₂₃]
    exact neg_pos.mpr h
  · exact choose hy hz hyz h

theorem exists_lower_central (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X)) (hl : 0 < cellCount h c d f X .lower)
    (hc : 0 < cellCount h c d f X .central) (hr : 0 < cellCount h c d f X .right)
    (ht : 2 ≤ cellCount h c d f X .top) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R ∧ InCell h c d f Y .lower ∧ InCell h c d f Z .central := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hl
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hr
  have hy := mem_cellLabels.mp hy
  have hz := mem_cellLabels.mp hz
  have hyz := TopPair.different_cells ha hs hm (by decide : Cell.lower ≠ .central) hy hz
  obtain ⟨P,R,S⟩ := label_core ha hs hm (Or.inl rfl) hy hz hyz (mem_cellLabels.mp hq) ht
  exact ⟨X y,X z,P,X q,R,S,hy,hz⟩

section
variable {Y Z P Q R : Point}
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

theorem Core.area_floor (S : Core h c d f Y Z P Q R) (i j k : ℕ)
    (hi : i < 10 := by decide) (hj : j < 10 := by decide) (hk : k < 10 := by decide)
    (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hik : i ≠ k := by decide)
    (positive : 0 < sarea (V i) (V j) (V k)) : s ≤ sarea (V i) (V j) (V k) := by
  have g := S.domain.abs_clearance hi hj hk hij hjk hik
  rwa [abs_of_pos positive] at g

theorem Core.legs (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ h*(![Y,Z,P,Q,R] i).1 ∧ s ≤ c*(![Y,Z,P,Q,R] i).2 :=
  coord_clearance S.anchors S.square S.clearance i

end

end Heilbronn.Ten.OneCorner.RightTopPair
