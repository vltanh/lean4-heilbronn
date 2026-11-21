module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Geometry
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! Normalize the two lower points and order the three top rays about the occupied corner. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open TwoLowerSideTop (LowerFrame make_lower_frame fan_of_order positive_x ray_nonzero coordinates physicalPoint)
open LowerCentralSidePair (Domain)
open Nine.SixBoundary (transpose sarea_transpose)
open Pentagon (ray_trans)

local notation "O" => ((0,0) : Point)

structure Core (h c d f : ℝ) (Y Z P Q R : Point) : Prop extends LowerFrame h c d f Y Z P Q R where
  order : h*Z.1+c*Z.2 ≤ h*Y.1+c*Y.2
  topP : InCell h c d f P .top
  topQ : InCell h c d f Q .top
  topR : InCell h c d f R .top

section

variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "W" => config h c d f X

private theorem ordered_frame (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j a b c' : Fin 5}
    (hy : InCell h c d f (X i) .lower) (hz : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hf : InTriangle (X j) (0,h) O (X i)) (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2)
    (ha' : InCell h c d f (X a) .top) (hb' : InCell h c d f (X b) .top) (hc' : InCell h c d f (X c') .top)
    (nab : a ≠ b) (nac : a ≠ c') (nbc : b ≠ c') :
    ∃ P Q R, Core h c d f (X i) (X j) P Q R := by
  have pos {u v : Fin 5} (hn : sarea O (X u) (X v) < 0) : 0 < sarea O (X v) (X u) := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hn
  have make {p q r : Fin 5} (hp : InCell h c d f (X p) .top)
      (hq : InCell h c d f (X q) .top) (hr : InCell h c d f (X r) .top)
      (hpq : 0 < sarea O (X p) (X q)) (hqr : 0 < sarea O (X q) (X r)) :
      ∃ P Q R, Core h c d f (X i) (X j) P Q R := by
    have hpr := ray_trans (positive_x ha hs hm p) (hs q).1 (hs r).1 hpq hqr
    exact ⟨X p,X q,X r,⟨make_lower_frame ha hs hm hy hz hij hf hp hq hr hpq hpr hqr
      (by decide) (by decide) (by decide),ho,hp,hq,hr⟩⟩
  rcases lt_or_gt_of_ne (ray_nonzero hm nab) with hab | hab
  · rcases lt_or_gt_of_ne (ray_nonzero hm nac) with hac | hac
    · rcases lt_or_gt_of_ne (ray_nonzero hm nbc) with hbc | hbc
      · exact make hc' hb' ha' (pos hbc) (pos hab)
      · exact make hb' hc' ha' hbc (pos hac)
    · exact make hb' ha' hc' (pos hab) hac
  · rcases lt_or_gt_of_ne (ray_nonzero hm nbc) with hbc | hbc
    · rcases lt_or_gt_of_ne (ray_nonzero hm nac) with hac | hac
      · exact make hc' ha' hb' (pos hac) hab
      · exact make ha' hc' hb' hac (pos hbc)
    · exact make ha' hb' hc' hab hbc

end

theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 2 ≤ cellCount h c d f X .lower) (ht : 3 ≤ cellCount h c d f X .top) :
    ∃ h c d f : ℝ, ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
  obtain ⟨p,hp,q,hq,r,hr,npq,npr,nqr⟩ := Finset.two_lt_card.mp ht
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  have order {i j : Fin 5} (hij : i ≠ j)
      (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower)
      (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2) :
      ∃ h c d f : ℝ, ∃ Y Z P Q R, Core h c d f Y Z P Q R := by
    rcases lt_or_gt_of_ne (ray_nonzero hm hij) with hn | hn
    · have ha' := anchors_transpose ha
      have hs' := fun i => unitSquare_transpose (hs i)
      have hm' : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
        rwa [minTriangleArea_transpose]
      have hi' := inCell_transpose (k := .lower) hi
      have hj' := inCell_transpose (k := .lower) hj
      have hp' := inCell_transpose (k := .top) hp
      have hq' := inCell_transpose (k := .top) hq
      have hr' := inCell_transpose (k := .top) hr
      have hpos : 0 < sarea (transpose O) (transpose (X i)) (transpose (X j)) := by
        rw [sarea_transpose,neg_pos]
        exact hn
      have ho' : c*(transpose (X j)).1+h*(transpose (X j)).2 ≤
          c*(transpose (X i)).1+h*(transpose (X i)).2 := by
        simpa only [transpose,add_comm] using ho
      obtain ⟨P,Q,R,S⟩ := ordered_frame (X := transpose ∘ X) ha' hs' hm' hi' hj' hij
        (fan_of_order ha' hi' hj' hpos ho') ho' hp' hq' hr' npq npr nqr
      exact ⟨c,h,f,d,transpose (X i),transpose (X j),P,Q,R,S⟩
    · obtain ⟨P,Q,R,S⟩ := ordered_frame ha hs hm hi hj hij
        (fan_of_order ha hi hj hn ho) ho hp hq hr npq npr nqr
      exact ⟨h,c,d,f,X i,X j,P,Q,R,S⟩
  rcases le_total (h*(X j).1+c*(X j).2) (h*(X i).1+c*(X i).2) with ho | ho
  · exact order hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) ho
  · exact order hij.symm (mem_cellLabels.mp hj) (mem_cellLabels.mp hi) ho

theorem Core.domain {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R) :
    Domain (physicalPoint (coordinates h c d f Y Z P Q R)) :=
  ⟨S.toLowerFrame.min_physical,S.toLowerFrame.square_physical⟩

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
