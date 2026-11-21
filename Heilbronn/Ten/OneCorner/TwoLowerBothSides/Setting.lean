module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Bounds
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The three radial label orders above the same two-point lower fan. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open TwoLowerSideTop (LowerFrame fan_of_order make_lower_frame positive_x ray_nonzero)
open Nine.SixBoundary (transpose sarea_transpose)
open Pentagon (ray_trans)
open SidePairOppositeCentral (anchorSigns rightSigns leftSigns)

local notation "O" => ((0,0) : Point)

inductive Model
  | URL | RUL | RLU
  deriving DecidableEq

def Model.centralIndex : Model → Fin 5
  | .URL => 2
  | .RUL => 3
  | .RLU => 4

def Model.rightIndex : Model → Fin 5
  | .URL => 3
  | _ => 2

def Model.leftIndex : Model → Fin 5
  | .RLU => 3
  | _ => 4

def Model.centralLabel (m : Model) : ℕ := 5+m.centralIndex.val
def Model.rightLabel (m : Model) : ℕ := 5+m.rightIndex.val
def Model.leftLabel (m : Model) : ℕ := 5+m.leftIndex.val

structure Core (h c d f : ℝ) (Y Z P Q R : Point) (m : Model) extends
    LowerFrame h c d f Y Z P Q R : Prop where
  order : h*Z.1+c*Z.2 ≤ h*Y.1+c*Y.2
  central : InCell h c d f (![Y,Z,P,Q,R] m.centralIndex) .central
  rightCap : InCell h c d f (![Y,Z,P,Q,R] m.rightIndex) .right
  leftCap : InCell h c d f (![Y,Z,P,Q,R] m.leftIndex) .left

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "W" => config h c d f X
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem order_uppers (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j right left middle : Fin 5}
    (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hf : InTriangle (X j) (0,h) O (X i))
    (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2)
    (hr : InCell h c d f (X right) .right) (hl : InCell h c d f (X left) .left)
    (hc : InCell h c d f (X middle) .central) :
    ∃ P Q R m, Core h c d f (X i) (X j) P Q R m := by
  have hOD := (rightSigns ha (hs right) hr).od
  have hOF := (leftSigns ha (hs left) hl).of_
  have hRD : 0 < sarea O (X right) D := by rw [sarea_swap₂₃ O D,neg_pos]; exact hOD
  have mid := ray_trans (positive_x ha hs hm right) (by norm_num : 0 ≤ D.1) ha.2.2.2.1.le
    hRD (anchorSigns ha).odf
  have hRL := ray_trans (positive_x ha hs hm right) ha.2.2.2.1.le (hs left).1 mid hOF
  have sep {a b : Fin 5} {u v : Cell} (he : u ≠ v)
      (ha' : InCell h c d f (X a) u) (hb' : InCell h c d f (X b) v) :=
    TopPair.different_cells ha hs hm he ha' hb'
  have n₁ := ray_nonzero hm (sep (by decide : Cell.central ≠ .right) hc hr)
  rcases lt_or_gt_of_ne n₁ with hUR | hUR
  · have hRU : 0 < sarea O (X right) (X middle) := by rw [sarea_swap₂₃ O (X middle),neg_pos]; exact hUR
    have n₂ := ray_nonzero hm (sep (by decide : Cell.central ≠ .left) hc hl)
    rcases lt_or_gt_of_ne n₂ with hUL | hUL
    · have hLU : 0 < sarea O (X left) (X middle) := by rw [sarea_swap₂₃ O (X middle),neg_pos]; exact hUL
      exact ⟨X right,X left,X middle,.RLU,⟨make_lower_frame ha hs hm hi hj hij hf hr hl hc hRL hRU hLU
        (by decide) (by decide) (by decide),ho,hc,hr,hl⟩⟩
    · exact ⟨X right,X middle,X left,.RUL,⟨make_lower_frame ha hs hm hi hj hij hf hr hc hl hRU hRL hUL
        (by decide) (by decide) (by decide),ho,hc,hr,hl⟩⟩
  · have hUL := ray_trans (positive_x ha hs hm middle) (hs right).1 (hs left).1 hUR hRL
    exact ⟨X middle,X right,X left,.URL,⟨make_lower_frame ha hs hm hi hj hij hf hc hr hl hUR hUL hRL
      (by decide) (by decide) (by decide),ho,hc,hr,hl⟩⟩

end

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hlow : 1 < cellCount h c d f X .lower) (hr : 0 < cellCount h c d f X .right)
    (hl : 0 < cellCount h c d f X .left) (hc : 0 < cellCount h c d f X .central) :
    ∃ h c d f : ℝ, ∃ Y Z P Q R m, Core h c d f Y Z P Q R m := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hlow
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hr
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hl
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hc
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  have order {i j : Fin 5} (hij : i ≠ j)
      (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower)
      (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2) :
      ∃ h c d f : ℝ, ∃ Y Z P Q R m, Core h c d f Y Z P Q R m := by
    rcases lt_or_gt_of_ne (ray_nonzero hm hij) with hn | hn
    · have ha' := anchors_transpose ha
      have hs' := fun i => unitSquare_transpose (hs i)
      have hm' : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
        rwa [minTriangleArea_transpose]
      have hi' := inCell_transpose (k := .lower) hi
      have hj' := inCell_transpose (k := .lower) hj
      have hp' := inCell_transpose (k := .right) hp
      have hq' := inCell_transpose (k := .left) hq
      have hr' := inCell_transpose (k := .central) hr
      have hpos : 0 < sarea (transpose O) (transpose (X i)) (transpose (X j)) := by
        rw [sarea_transpose,neg_pos]
        exact hn
      have ho' : c*(transpose (X j)).1+h*(transpose (X j)).2 ≤
          c*(transpose (X i)).1+h*(transpose (X i)).2 := by
        simpa only [transpose,add_comm] using ho
      obtain ⟨P,Q,R,m,S⟩ := order_uppers ha' hs' hm' hi' hj' hij
        (fan_of_order ha' hi' hj' hpos ho') ho' hq' hp' hr'
      exact ⟨c,h,f,d,transpose (X i),transpose (X j),P,Q,R,m,S⟩
    · obtain ⟨P,Q,R,m,S⟩ := order_uppers ha hs hm hi hj hij
        (fan_of_order ha hi hj hn ho) ho hp hq hr
      exact ⟨h,c,d,f,X i,X j,P,Q,R,m,S⟩
  rcases le_total (h*(X j).1+c*(X j).2) (h*(X i).1+c*(X i).2) with ho | ho
  · exact order hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) ho
  · exact order hij.symm (mem_cellLabels.mp hj) (mem_cellLabels.mp hi) ho

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
