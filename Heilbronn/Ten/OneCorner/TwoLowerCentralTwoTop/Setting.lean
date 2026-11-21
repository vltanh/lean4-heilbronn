module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Geometry
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! The two-lower fan and its three radial orders with one central point and two top points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open TwoLowerSideTop (LowerFrame make_lower_frame fan_of_order positive_x ray_nonzero coordinates physicalPoint)
open LowerCentralSidePair (Domain)
open Nine.SixBoundary (transpose sarea_transpose)
open Pentagon (ray_trans)

local notation "O" => ((0,0) : Point)

def upperCell (m i : Fin 3) : Cell := if i = m then .central else .top

theorem upperCell_ne_lower (m i : Fin 3) : upperCell m i ≠ .lower := by
  unfold upperCell
  split <;> decide

structure Core (h c d f : ℝ) (Y Z P Q R : Point) (m : Fin 3) : Prop extends LowerFrame h c d f Y Z P Q R where
  order : h*Z.1+c*Z.2 ≤ h*Y.1+c*Y.2
  cell (i : Fin 3) : InCell h c d f ((![P,Q,R] : Fin 3 → Point) i) (upperCell m i)

theorem Core.top_mem {h c d f : ℝ} {Y Z P Q R : Point} {m i : Fin 3}
    (S : Core h c d f Y Z P Q R m) (hi : i ≠ m) :
    InCell h c d f ((![P,Q,R] : Fin 3 → Point) i) .top := by
  simpa [upperCell,hi] using S.cell i

theorem Core.central_mem {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
    (S : Core h c d f Y Z P Q R m) :
    InCell h c d f ((![P,Q,R] : Fin 3 → Point) m) .central := by
  simpa [upperCell] using S.cell m

theorem Core.upper_square {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
    (S : Core h c d f Y Z P Q R m) (i : Fin 3) :
    (![P,Q,R] : Fin 3 → Point) i ∈ unitSquare := by
  fin_cases i
  exacts [S.square 2,S.square 3,S.square 4]

section

variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "W" => config h c d f X

private theorem ordered_frame (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j a b c' : Fin 5}
    (hy : InCell h c d f (X i) .lower) (hz : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hf : InTriangle (X j) (0,h) O (X i)) (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2)
    (ha' : InCell h c d f (X a) .central) (hb' : InCell h c d f (X b) .top) (hc' : InCell h c d f (X c') .top)
    (nab : a ≠ b) (nac : a ≠ c') (nbc : b ≠ c') :
    ∃ P Q R m, Core h c d f (X i) (X j) P Q R m := by
  have pos {u v : Fin 5} (hn : sarea O (X u) (X v) < 0) : 0 < sarea O (X v) (X u) := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hn
  have make {p q r : Fin 5} (m : Fin 3)
      (hc : ∀ k : Fin 3, InCell h c d f ((![X p,X q,X r] : Fin 3 → Point) k) (upperCell m k))
      (hpq : 0 < sarea O (X p) (X q)) (hqr : 0 < sarea O (X q) (X r)) :
      ∃ P Q R m, Core h c d f (X i) (X j) P Q R m := by
    have hpr := ray_trans (positive_x ha hs hm p) (hs q).1 (hs r).1 hpq hqr
    exact ⟨X p,X q,X r,m,⟨make_lower_frame ha hs hm hy hz hij hf (hc 0) (hc 1) (hc 2) hpq hpr hqr
      (upperCell_ne_lower m 0) (upperCell_ne_lower m 1) (upperCell_ne_lower m 2),ho,hc⟩⟩
  rcases lt_or_gt_of_ne (ray_nonzero hm nab) with hab | hab
  · rcases lt_or_gt_of_ne (ray_nonzero hm nac) with hac | hac
    · rcases lt_or_gt_of_ne (ray_nonzero hm nbc) with hbc | hbc
      · exact make (p := c') (q := b) (r := a) 2
          (by intro k; fin_cases k <;> first | exact hc' | exact hb' | exact ha') (pos hbc) (pos hab)
      · exact make (p := b) (q := c') (r := a) 2
          (by intro k; fin_cases k <;> first | exact hb' | exact hc' | exact ha') hbc (pos hac)
    · exact make (p := b) (q := a) (r := c') 1
        (by intro k; fin_cases k <;> first | exact hb' | exact ha' | exact hc') (pos hab) hac
  · rcases lt_or_gt_of_ne (ray_nonzero hm nbc) with hbc | hbc
    · rcases lt_or_gt_of_ne (ray_nonzero hm nac) with hac | hac
      · exact make (p := c') (q := a) (r := b) 1
          (by intro k; fin_cases k <;> first | exact hc' | exact ha' | exact hb') (pos hac) hab
      · exact make (p := a) (q := c') (r := b) 0
          (by intro k; fin_cases k <;> first | exact ha' | exact hc' | exact hb') hac (pos hbc)
    · exact make (p := a) (q := b) (r := c') 0
        (by intro k; fin_cases k <;> first | exact ha' | exact hb' | exact hc') hab hbc

end

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 2 ≤ cellCount h c d f X .lower) (hc : 0 < cellCount h c d f X .central)
    (ht : 2 ≤ cellCount h c d f X .top) :
    ∃ h c d f : ℝ, ∃ Y Z P Q R m, Core h c d f Y Z P Q R m := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨q,hq,r,hr,nqr⟩ := Finset.one_lt_card.mp ht
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  have npq := TopPair.different_cells ha hs hm (by decide : Cell.central ≠ .top) hp hq
  have npr := TopPair.different_cells ha hs hm (by decide : Cell.central ≠ .top) hp hr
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
      have hq' := inCell_transpose (k := .top) hq
      have hr' := inCell_transpose (k := .top) hr
      have hpos : 0 < sarea (transpose O) (transpose (X i)) (transpose (X j)) := by
        rw [sarea_transpose,neg_pos]
        exact hn
      have ho' : c*(transpose (X j)).1+h*(transpose (X j)).2 ≤
          c*(transpose (X i)).1+h*(transpose (X i)).2 := by
        simpa only [transpose,add_comm] using ho
      obtain ⟨P,Q,R,m,S⟩ := ordered_frame (X := transpose ∘ X) ha' hs' hm' hi' hj' hij
        (fan_of_order ha' hi' hj' hpos ho') ho' hp' hq' hr' npq npr nqr
      exact ⟨c,h,f,d,transpose (X i),transpose (X j),P,Q,R,m,S⟩
    · obtain ⟨P,Q,R,m,S⟩ := ordered_frame ha hs hm hi hj hij
        (fan_of_order ha hi hj hn ho) ho hp hq hr npq npr nqr
      exact ⟨h,c,d,f,X i,X j,P,Q,R,m,S⟩
  rcases le_total (h*(X j).1+c*(X j).2) (h*(X i).1+c*(X i).2) with ho | ho
  · exact order hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) ho
  · exact order hij.symm (mem_cellLabels.mp hj) (mem_cellLabels.mp hi) ho

theorem Core.domain {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
    (S : Core h c d f Y Z P Q R m) :
    Domain (physicalPoint (coordinates h c d f Y Z P Q R)) :=
  ⟨S.toLowerFrame.min_physical,S.toLowerFrame.square_physical⟩

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
