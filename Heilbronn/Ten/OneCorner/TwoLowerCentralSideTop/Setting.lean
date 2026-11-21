module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Geometry
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! The two-lower fan and its six upper orders with one point in each occupied region. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open TwoLowerSideTop (LowerFrame make_lower_frame fan_of_order positive_x ray_nonzero coordinates physicalPoint)
open LowerCentralSidePair (Domain)
open Nine.SixBoundary (transpose sarea_transpose)
open Pentagon (ray_trans)

local notation "O" => ((0,0) : Point)

def sideCell (right : Bool) : Cell := if right then .right else .left

def isRight (m : Fin 6) : Bool := decide (m.val < 3)

def centralIndex (m : Fin 6) : Fin 3 := ⟨m.val % 3, Nat.mod_lt _ (by decide)⟩

def sideIndex : Fin 6 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 2 | _ => 1

def topIndex : Fin 6 → Fin 3
  | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 1 | _ => 0

def upperCell (m : Fin 6) (i : Fin 3) : Cell :=
  if i = centralIndex m then .central else if i = topIndex m then .top else sideCell (isRight m)

theorem upperCell_ne_lower (m : Fin 6) (i : Fin 3) : upperCell m i ≠ .lower := by
  fin_cases m <;> fin_cases i <;> decide

structure Core (h c d f : ℝ) (Y Z P Q R : Point) (m : Fin 6) : Prop
    extends LowerFrame h c d f Y Z P Q R where
  order : h*Z.1+c*Z.2 ≤ h*Y.1+c*Y.2
  cell (i : Fin 3) : InCell h c d f ((![P,Q,R] : Fin 3 → Point) i) (upperCell m i)

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}

theorem Core.top_mem (S : Core h c d f Y Z P Q R m) :
    InCell h c d f ((![P,Q,R] : Fin 3 → Point) (topIndex m)) .top := by
  fin_cases m <;> exact S.cell _

theorem Core.central_mem (S : Core h c d f Y Z P Q R m) :
    InCell h c d f ((![P,Q,R] : Fin 3 → Point) (centralIndex m)) .central := by
  fin_cases m <;> exact S.cell _

theorem Core.side_mem (S : Core h c d f Y Z P Q R m) :
    InCell h c d f ((![P,Q,R] : Fin 3 → Point) (sideIndex m)) (sideCell (isRight m)) := by
  fin_cases m <;> exact S.cell _

theorem Core.upper_square (S : Core h c d f Y Z P Q R m) (i : Fin 3) :
    (![P,Q,R] : Fin 3 → Point) i ∈ unitSquare := by
  fin_cases i
  exacts [S.square 2,S.square 3,S.square 4]

end

section

variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "W" => config h c d f X

private theorem ordered_frame (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j u p q : Fin 5} {right : Bool}
    (hy : InCell h c d f (X i) .lower) (hz : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hf : InTriangle (X j) (0,h) O (X i)) (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2)
    (hu : InCell h c d f (X u) .central) (hp : InCell h c d f (X p) (sideCell right))
    (hq : InCell h c d f (X q) .top) :
    ∃ P Q R m, Core h c d f (X i) (X j) P Q R m := by
  have pos {a b : Point} (hn : sarea O a b < 0) : 0 < sarea O b a := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hn
  have trans {a b c' : Fin 5} := ray_trans (positive_x ha hs hm a) (hs b).1 (hs c').1
  have make {p q r : Fin 5} (m : Fin 6)
      (hc : ∀ k : Fin 3, InCell h c d f ((![X p,X q,X r] : Fin 3 → Point) k) (upperCell m k))
      (hpq : 0 < sarea O (X p) (X q)) (hqr : 0 < sarea O (X q) (X r)) :
      ∃ P Q R m, Core h c d f (X i) (X j) P Q R m :=
    ⟨X p,X q,X r,m,⟨make_lower_frame ha hs hm hy hz hij hf (hc 0) (hc 1) (hc 2)
      hpq (trans hpq hqr) hqr (upperCell_ne_lower m 0) (upperCell_ne_lower m 1) (upperCell_ne_lower m 2),ho,hc⟩⟩
  have nt := ray_nonzero hm (TopPair.different_cells ha hs hm (by decide : Cell.central ≠ .top) hu hq)
  have ns := ray_nonzero hm (TopPair.different_cells ha hs hm (by cases right <;> decide : Cell.central ≠ sideCell right) hu hp)
  have qt := ThreeLowerTwoTop.top_edges ha (hs q) hq
  cases right
  · have lp := SidePairOppositeCentral.leftSigns ha (hs p) hp
    have hqp := ray_trans (positive_x ha hs hm q) ha.2.2.2.1.le (hs p).1 (pos qt.of_line) lp.of_
    rcases lt_or_gt_of_ne nt with hut | hut
    · rcases lt_or_gt_of_ne ns with hus | hus
      · exact make (p := q) (q := p) (r := u) 5
          (by intro k; fin_cases k <;> first | exact hq | exact hp | exact hu) hqp (pos hus)
      · exact make (p := q) (q := u) (r := p) 4
          (by intro k; fin_cases k <;> first | exact hq | exact hu | exact hp) (pos hut) hus
    · exact make (p := u) (q := q) (r := p) 3
        (by intro k; fin_cases k <;> first | exact hu | exact hq | exact hp) hut hqp
  · have rp := SidePairOppositeCentral.rightSigns ha (hs p) hp
    have hpq := ray_trans (positive_x ha hs hm p) (by norm_num : 0 ≤ ((1,d):Point).1) (hs q).1 (pos rp.od) qt.od
    rcases lt_or_gt_of_ne ns with hus | hus
    · rcases lt_or_gt_of_ne nt with hut | hut
      · exact make (p := p) (q := q) (r := u) 2
          (by intro k; fin_cases k <;> first | exact hp | exact hq | exact hu) hpq (pos hut)
      · exact make (p := p) (q := u) (r := q) 1
          (by intro k; fin_cases k <;> first | exact hp | exact hu | exact hq) (pos hus) hut
    · exact make (p := u) (q := p) (r := q) 0
        (by intro k; fin_cases k <;> first | exact hu | exact hp | exact hq) hus hpq

end

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 2 ≤ cellCount h c d f X .lower) (hc : 0 < cellCount h c d f X .central)
    (ht : 0 < cellCount h c d f X .top) {right : Bool}
    (hsd : 0 < cellCount h c d f X (sideCell right)) :
    ∃ h c d f : ℝ, ∃ Y Z P Q R m, Core h c d f Y Z P Q R m := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hsd
  obtain ⟨r,hr⟩ := Finset.card_pos.mp ht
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
      have hp' := inCell_transpose (k := .central) hp
      have hq' : InCell c h f d (transpose (X q)) (sideCell (!right)) := by
        have eq : (sideCell right).transpose = sideCell (!right) := by cases right <;> rfl
        rw [← eq]
        exact inCell_transpose hq
      have hr' := inCell_transpose (k := .top) hr
      have hpos : 0 < sarea (transpose O) (transpose (X i)) (transpose (X j)) := by
        rw [sarea_transpose,neg_pos]
        exact hn
      have ho' : c*(transpose (X j)).1+h*(transpose (X j)).2 ≤
          c*(transpose (X i)).1+h*(transpose (X i)).2 := by
        simpa only [transpose,add_comm] using ho
      obtain ⟨P,Q,R,m,S⟩ := ordered_frame (X := transpose ∘ X) ha' hs' hm' hi' hj' hij
        (fan_of_order ha' hi' hj' hpos ho') ho' hp' hq' hr'
      exact ⟨c,h,f,d,transpose (X i),transpose (X j),P,Q,R,m,S⟩
    · obtain ⟨P,Q,R,m,S⟩ := ordered_frame ha hs hm hi hj hij
        (fan_of_order ha hi hj hn ho) ho hp hq hr
      exact ⟨h,c,d,f,X i,X j,P,Q,R,m,S⟩
  rcases le_total (h*(X j).1+c*(X j).2) (h*(X i).1+c*(X i).2) with ho | ho
  · exact order hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) ho
  · exact order hij.symm (mem_cellLabels.mp hj) (mem_cellLabels.mp hi) ho

theorem Core.domain {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}
    (S : Core h c d f Y Z P Q R m) :
    Domain (physicalPoint (coordinates h c d f Y Z P Q R)) :=
  ⟨S.toLowerFrame.min_physical,S.toLowerFrame.square_physical⟩

end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
