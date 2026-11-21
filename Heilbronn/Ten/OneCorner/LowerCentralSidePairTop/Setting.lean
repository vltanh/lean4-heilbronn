module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Setting

/-! Relabel a single lower and central point with the ordered right pair and top cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open CentralPairSidePairTop (SideCore)
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) extends SideCore h c d f Y Z P Q R : Prop where
  lowerY : InCell h c d f Y .lower
  centralZ : InCell h c d f Z .central

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hlo : 0 < cellCount h c d f X .lower) (hc : 0 < cellCount h c d f X .central) (hp : 2 ≤ cellCount h c d f X .right)
    (hr : 0 < cellCount h c d f X .top) :
    ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hlo
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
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
  have sep := @TopPair.different_cells h c d f X ha hs hm
  have nyz := sep (by decide : Cell.lower ≠ .central) hy hz
  have nyu := sep (by decide : Cell.lower ≠ .right) hy hu
  have nyv := sep (by decide : Cell.lower ≠ .right) hy hv
  have nyr := sep (by decide : Cell.lower ≠ .top) hy hr
  have nzu := sep (by decide : Cell.central ≠ .right) hz hu
  have nzv := sep (by decide : Cell.central ≠ .right) hz hv
  have nzr := sep (by decide : Cell.central ≠ .top) hz hr
  have nur := sep (by decide : Cell.right ≠ .top) hu hr
  have nvr := sep (by decide : Cell.right ≠ .top) hv hr
  let sel : Fin 5 → Fin 5 := ![y,z,u,v,r]
  have inj : Function.Injective sel := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [sel]
  refine ⟨X y,X z,X u,X v,X r,⟨⟨ha,?_,?_,hu,hv,hr,hC,hO,rho,hCost,hSup⟩,hy,hz⟩⟩
  · intro i
    fin_cases i
    exacts [hs y,hs z,hs u,hs v,hs r]
  · refine min_selected (by decide) hm ![0,1,2,3,4] sel (by decide) inj _ ?_
    intro i
    refine Fin.addCases (m := 5) (n := 5) (fun i => ?_) (fun i => ?_) i
    · fin_cases i <;> rfl
    · rw [Fin.append_right,Function.comp_apply,config_freeIndex,config_freeIndex]
      fin_cases i <;> rfl

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.domain (S : Core h c d f Y Z P Q R) : Domain V :=
  S.toSideCore.domain

theorem swapFree (S : SideCore h c d f Y Z P Q R) : SideCore h c d f Z Y P Q R := by
  refine ⟨S.anchors,?_,?_,S.rightP,S.rightQ,S.topR,S.innerC,S.innerO,S.dLarge,S.outerCost,S.pairSupport⟩
  · intro i
    fin_cases i
    exacts [S.square 1,S.square 0,S.square 2,S.square 3,S.square 4]
  · have he : config h c d f ![Z,Y,P,Q,R] =
        config h c d f ![Y,Z,P,Q,R] ∘ Equiv.swap (5 : Fin 10) 6 := by
      funext i
      fin_cases i <;> rfl
    rw [he,minTriangleArea_comp_perm]
    exact S.clearance


end

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
