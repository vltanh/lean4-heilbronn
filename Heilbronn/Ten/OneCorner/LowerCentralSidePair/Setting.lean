module

public import Heilbronn.Ten.OneCorner.TopPair.Geometry
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors

/-! Label the lower point, the radial order of the central pair, and the outer member of the side pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : (93/2000 : ℝ) ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  lower : InCell h c d f Y .lower
  centralZ : InCell h c d f Z .central
  centralP : InCell h c d f P .central
  rightQ : InCell h c d f Q .right
  rightR : InCell h c d f R .right
  radial : 0 < sarea (0,0) Z P
  innerC : InTriangle R (1,d) (c,0) Q
  innerO : InTriangle R (1,d) (0,0) Q
  sideCost : (4+2*Real.sqrt 3)*(93/1000) ≤ d
  outerCost : 3*(93/1000) ≤ sarea (1,d) (c,0) Q
  contactProduct : (93/1000)*(1+2*c) ≤ d*c*(1-c)

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 0 < cellCount h c d f X .lower) (hc : 2 ≤ cellCount h c d f X .central)
    (hr : 2 ≤ cellCount h c d f X .right) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hl
  obtain ⟨z,hz,p,hp,nzp⟩ := Finset.one_lt_card.mp hc
  obtain ⟨a,ha',b,hb',nab⟩ := Finset.one_lt_card.mp hr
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
    have hA := mem_cellLabels.mp ha'
    have hB := mem_cellLabels.mp hb'
    obtain ⟨q,r,hqr,hC,hO,hd,hcost,-,hprod⟩ := right_pair ha hs hm nab hA hB
    have hsides : q ≠ r ∧ InCell h c d f (X q) .right ∧ InCell h c d f (X r) .right := by
      rcases hqr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨nab,hA,hB⟩
      · exact ⟨nab.symm,hB,hA⟩
    obtain ⟨nqr,hq,hr⟩ := hsides
    have sep := @TopPair.different_cells h c d f X ha hs hm
    have nyz := sep (by decide : Cell.lower ≠ .central) hy hz
    have nyp := sep (by decide : Cell.lower ≠ .central) hy hp
    have nyq := sep (by decide : Cell.lower ≠ .right) hy hq
    have nyr := sep (by decide : Cell.lower ≠ .right) hy hr
    have nzq := sep (by decide : Cell.central ≠ .right) hz hq
    have nzr := sep (by decide : Cell.central ≠ .right) hz hr
    have npq := sep (by decide : Cell.central ≠ .right) hp hq
    have npr := sep (by decide : Cell.central ≠ .right) hp hr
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
    refine ⟨X y,X z,X p,X q,X r,⟨ha,?_,?_,hy,hz,hp,hq,hr,hsg,hC,hO,hd,hcost,hprod⟩⟩
    · intro j
      fin_cases j
      exacts [hs y,hs z,hs p,hs q,hs r]
    · exact min_selected (by decide) hm ![0,1,2,3,4] sel (by decide) inj _ hcfg
  rcases lt_or_gt_of_ne hne with hsg | hsg
  · apply relabel hp hz nzp.symm
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hsg
  · exact relabel hz hp nzp hsg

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

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
