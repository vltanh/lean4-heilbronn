module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain
public import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-! The exhausted labeling of the two central points, the right pair, and the top point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain)
open Cover SignTrace

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)

structure SideCore (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : (93/2000 : ℝ) ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  rightP : InCell h c d f P .right
  rightQ : InCell h c d f Q .right
  topR : InCell h c d f R .top
  innerC : InTriangle Q (1,d) (c,0) P
  innerO : InTriangle Q (1,d) (0,0) P
  dLarge : ρ < d
  outerCost : 3*s ≤ sarea (1,d) (c,0) P
  pairSupport : s*(1+2*c) ≤ d*c*(1-c)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) : Prop extends SideCore h c d f Y Z P Q R where
  centralY : InCell h c d f Y .central
  centralZ : InCell h c d f Z .central
  radial : 0 < sarea (0,0) Y Z

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hc : 2 ≤ cellCount h c d f X .central) (hp : 2 ≤ cellCount h c d f X .right)
    (hr : 0 < cellCount h c d f X .top) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  obtain ⟨y,hy,z,hz,nyz⟩ := Finset.one_lt_card.mp hc
  obtain ⟨p,hp,q,hq,npq⟩ := Finset.one_lt_card.mp hp
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hr
  have hy := mem_cellLabels.mp hy
  have hz := mem_cellLabels.mp hz
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  obtain ⟨u,v,perm,hC,hO,hD,hCost,-,hSup⟩ := right_pair ha hs hm npq hp hq
  have npq' : u ≠ v := by
    rcases perm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact npq
    · exact npq.symm
  have hu : InCell h c d f (X u) .right := by rcases perm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
  have hv : InCell h c d f (X v) .right := by rcases perm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
  have rho : ρ < d := by
    have hroot : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith only [hD,hroot]
  have pose {y z : Fin 5} (hy : InCell h c d f (X y) .central)
      (hz : InCell h c d f (X z) .central) (nyz : y ≠ z) (hsg : 0 < sarea (0,0) (X y) (X z)) :
      ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
    have sep := @TopPair.different_cells h c d f X ha hs hm
    have nyu := sep (by decide : Cell.central ≠ .right) hy hu
    have nyv := sep (by decide : Cell.central ≠ .right) hy hv
    have nyr := sep (by decide : Cell.central ≠ .top) hy hr
    have nzu := sep (by decide : Cell.central ≠ .right) hz hu
    have nzv := sep (by decide : Cell.central ≠ .right) hz hv
    have nzr := sep (by decide : Cell.central ≠ .top) hz hr
    have nur := sep (by decide : Cell.right ≠ .top) hu hr
    have nvr := sep (by decide : Cell.right ≠ .top) hv hr
    let sel : Fin 5 → Fin 5 := ![y,z,u,v,r]
    have inj : Function.Injective sel := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [sel]
    refine ⟨X y,X z,X u,X v,X r,⟨⟨ha,?_,?_,hu,hv,hr,hC,hO,rho,hCost,hSup⟩,hy,hz,hsg⟩⟩
    · intro i
      fin_cases i
      exacts [hs y,hs z,hs u,hs v,hs r]
    · refine min_selected (by decide) hm ![0,1,2,3,4] sel (by decide) inj _ ?_
      intro i
      refine Fin.addCases (m := 5) (n := 5) (fun i => ?_) (fun i => ?_) i
      · fin_cases i <;> rfl
      · rw [Fin.append_right,Function.comp_apply,config_freeIndex,config_freeIndex]
        fin_cases i <;> rfl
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

theorem SideCore.domain (S : SideCore h c d f Y Z P Q R) : Domain V := by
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

theorem SideCore.area_floor (S : SideCore h c d f Y Z P Q R) (i j k : ℕ)
    (hi : i < 10 := by decide) (hj : j < 10 := by decide) (hk : k < 10 := by decide)
    (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hik : i ≠ k := by decide)
    (positive : 0 < sarea (V i) (V j) (V k)) : s ≤ sarea (V i) (V j) (V k) := by
  have g := S.domain.abs_clearance hi hj hk hij hjk hik
  rwa [abs_of_pos positive] at g

theorem SideCore.legs (S : SideCore h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ h*(![Y,Z,P,Q,R] i).1 ∧ s ≤ c*(![Y,Z,P,Q,R] i).2 :=
  coord_clearance S.anchors S.square S.clearance i

theorem Core.domain (S : Core h c d f Y Z P Q R) : Domain V := S.toSideCore.domain

theorem Core.area_floor (S : Core h c d f Y Z P Q R) (i j k : ℕ)
    (hi : i < 10 := by decide) (hj : j < 10 := by decide) (hk : k < 10 := by decide)
    (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hik : i ≠ k := by decide)
    (positive : 0 < sarea (V i) (V j) (V k)) : s ≤ sarea (V i) (V j) (V k) :=
  S.toSideCore.area_floor i j k hi hj hk hij hjk hik positive

theorem Core.legs (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ h*(![Y,Z,P,Q,R] i).1 ∧ s ≤ c*(![Y,Z,P,Q,R] i).2 :=
  S.toSideCore.legs i

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
