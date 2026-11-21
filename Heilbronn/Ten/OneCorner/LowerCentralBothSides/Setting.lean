module

public import Heilbronn.Ten.OneCorner.TopPair.Geometry
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! The order of the contacts, radial labels of the central pair, and the occupied side caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)
open LowerCentralSidePair (Domain)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : (93/2000 : ℝ) ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  lower : InCell h c d f Y .lower
  centralZ : InCell h c d f Z .central
  centralP : InCell h c d f P .central
  rightQ : InCell h c d f Q .right
  leftR : InCell h c d f R .left
  radial : 0 < sarea (0,0) Z P
  order : c ≤ h

private theorem exists_core_ordered {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 0 < cellCount h c d f X .lower) (hc : 2 ≤ cellCount h c d f X .central)
    (hr : 0 < cellCount h c d f X .right) (hlc : 0 < cellCount h c d f X .left) (hord : c ≤ h) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hl
  obtain ⟨z,hz,p,hp,nzp⟩ := Finset.one_lt_card.mp hc
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hr
  obtain ⟨r,hr'⟩ := Finset.card_pos.mp hlc
  have hy := mem_cellLabels.mp hy
  have hz := mem_cellLabels.mp hz
  have hp := mem_cellLabels.mp hp
  have hne : sarea (0,0) (X z) (X p) ≠ 0 := by
    have hh := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le hm)
      0 (freeIndex z) (freeIndex p) (anchor_ne_free _ (by decide) _)
      (freeIndex_ne nzp) (anchor_ne_free _ (by decide) _)
    rwa [config_freeIndex,config_freeIndex] at hh
  have relabel {z p : Fin 5} (hz : InCell h c d f (X z) .central)
      (hp : InCell h c d f (X p) .central) (nzp : z ≠ p)
      (hsg : 0 < sarea (0,0) (X z) (X p)) :
      ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
    have hq := mem_cellLabels.mp hq
    have hr := mem_cellLabels.mp hr'
    have sep := @TopPair.different_cells h c d f X ha hs hm
    have nyz := sep (by decide : Cell.lower ≠ .central) hy hz
    have nyp := sep (by decide : Cell.lower ≠ .central) hy hp
    have nyq := sep (by decide : Cell.lower ≠ .right) hy hq
    have nyr := sep (by decide : Cell.lower ≠ .left) hy hr
    have nzq := sep (by decide : Cell.central ≠ .right) hz hq
    have nzr := sep (by decide : Cell.central ≠ .left) hz hr
    have npq := sep (by decide : Cell.central ≠ .right) hp hq
    have npr := sep (by decide : Cell.central ≠ .left) hp hr
    have nqr := sep (by decide : Cell.right ≠ .left) hq hr
    let sel : Fin 5 → Fin 5 := ![y,z,p,q,r]
    have inj : Function.Injective sel := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [sel]
    let emb := Fin.append (Fin.castAdd 5 ∘ (![0,1,2,3,4] : Fin 5 → Fin 5)) (freeIndex ∘ sel)
    have hcfg : ∀ i, config h c d f ![X y,X z,X p,X q,X r] i = config h c d f X (emb i) := by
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
    refine ⟨X y,X z,X p,X q,X r,⟨ha,?_,?_,hy,hz,hp,hq,hr,hsg,hord⟩⟩
    · intro j
      fin_cases j
      exacts [hs y,hs z,hs p,hs q,hs r]
    · exact min_selected (by decide) hm ![0,1,2,3,4] sel (by decide) inj _ hcfg
  rcases lt_or_gt_of_ne hne with hsg | hsg
  · apply relabel hp hz nzp.symm
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hsg
  · exact relabel hz hp nzp hsg

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 0 < cellCount h c d f X .lower) (hc : 2 ≤ cellCount h c d f X .central)
    (hr : 0 < cellCount h c d f X .right) (hlc : 0 < cellCount h c d f X .left) :
    ∃ h c d f : ℝ, ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  rcases le_total c h with hor | hor
  · obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core_ordered ha hs hm hl hc hr hlc hor
    exact ⟨h,c,d,f,Y,Z,P,Q,R,S⟩
  · have hm' : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
      rwa [minTriangleArea_transpose]
    obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core_ordered (X := transpose ∘ X) (anchors_transpose ha)
      (fun i => unitSquare_transpose (hs i)) hm'
      ((cellCount_transpose h c d f X .lower).symm ▸ hl)
      ((cellCount_transpose h c d f X .central).symm ▸ hc)
      ((cellCount_transpose h c d f X .left).symm ▸ hlc)
      ((cellCount_transpose h c d f X .right).symm ▸ hr) hor
    exact ⟨c,h,f,d,Y,Z,P,Q,R,S⟩

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.min_physical (S : Core h c d f Y Z P Q R) :
    93/2000 ≤ minTriangleArea (fun i : Fin 10 => V i.val) := by
  refine min_sub' S.clearance _ (![0,4,1,2,3,5,6,7,8,9] : Fin 10 → Fin 10)
    ![0,2,3,4,1,5,6,7,8,9] (by decide) (by intro i; fin_cases i <;> rfl) ?_
  intro i
  fin_cases i <;> rfl

theorem Core.square_physical (S : Core h c d f Y Z P Q R) (i : Fin 10) :
    V i.val ∈ unitSquare := by
  fin_cases i
  all_goals first | exact S.square 0 | exact S.square 1 | exact S.square 2 | exact S.square 3 |
    exact S.square 4 | apply config_mem S.anchors S.square (i := 0) |
    apply config_mem S.anchors S.square (i := 4) | apply config_mem S.anchors S.square (i := 1) |
    apply config_mem S.anchors S.square (i := 2) | apply config_mem S.anchors S.square (i := 3)

theorem Core.domain (S : Core h c d f Y Z P Q R) : Domain V := ⟨S.min_physical,S.square_physical⟩

end

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
