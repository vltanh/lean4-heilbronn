module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.CapHull
public import Heilbronn.Ten.OneCorner.Pentagon.Rays
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.SideSigns

/-! The ordered lower fan, followed by the upper labels in order of their rays. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Nine.SixBoundary (transpose sarea_transpose)
open Pentagon (ray_trans reindex_free)
open TopPair (different_cells)
open ThreeLowerTwoTop (top_edges)
open ThreeLowerSide (right_edges left_as_right)

local notation "O" => ((0,0) : Point)

structure LowerFrame (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : (93/2000 : ℝ) ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  lowerY : InTriangle Y (0,0) (c,0) (0,h)
  lowerZ : InTriangle Z (0,0) (c,0) (0,h)
  fan : InTriangle Z (0,h) (0,0) Y
  rayPQ : 0 < sarea (0,0) P Q
  rayPR : 0 < sarea (0,0) P R
  rayQR : 0 < sarea (0,0) Q R

structure Frame (h c d f : ℝ) (Y Z P Q R : Point) (right : Bool) extends
    LowerFrame h c d f Y Z P Q R : Prop where
  caps : if right then InCell h c d f P .right ∧ InCell h c d f Q .top ∧ InCell h c d f R .top
    else InCell h c d f P .top ∧ InCell h c d f Q .top ∧ InCell h c d f R .left

theorem fan_of_order {h c d f : ℝ} {Y Z : Point} (ha : C1Anchors h c d f)
    (hy : InTriangle Y O (c,0) (0,h)) (hz : InTriangle Z O (c,0) (0,h))
    (hr : 0 < sarea O Y Z) (ho : h*Z.1+c*Z.2 ≤ h*Y.1+c*Y.2) :
    InTriangle Z (0,h) O Y := by
  have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have hh := ha.1.trans_le ha.2.1
  have hx : 0 < Y.1 := by
    have hp : 0 < h*Y.1 := by simpa [sarea] using hy.2.2
    exact pos_of_mul_pos_right hp hh.le
  have hY : 0 < h*Y.1+c*Y.2 :=
    add_pos (mul_pos hh hx) (by simpa [sarea] using hy.1)
  have e : c*sarea O Y Z =
      Y.1*((h*Z.1+c*Z.2)-(h*Y.1+c*Y.2))+(Y.1-Z.1)*(h*Y.1+c*Y.2) := by
    simp only [sarea]
    ring
  have hXZ : 0 < Y.1-Z.1 := by
    apply pos_of_mul_pos_left _ hY.le
    nlinarith only [e,mul_pos hc hr,mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr ho)]
  have hdy : 0 < h*c-h*Y.1-c*Y.2 := by
    have h := hy.2.1
    simp only [sarea] at h
    nlinarith only [h]
  have eq : c*sarea Y (0,h) Z =
      Y.1*((h*c-h*Z.1-c*Z.2)-(h*c-h*Y.1-c*Y.2))+(Y.1-Z.1)*(h*c-h*Y.1-c*Y.2) := by
    simp only [sarea]
    ring
  refine ⟨hz.2.2,hr,pos_of_mul_pos_right ?_ hc.le⟩
  nlinarith only [eq,mul_pos hXZ hdy,mul_nonneg hx.le (show 0 ≤
    (h*c-h*Z.1-c*Z.2)-(h*c-h*Y.1-c*Y.2) by linarith only [ho])]

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "W" => config h c d f X
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem positive_x (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) (i : Fin 5) : 0 < (X i).1 :=
  pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 93/1000).trans_le (coord_clearance ha hs hm i).1)
    (ha.1.trans_le ha.2.1).le

theorem ray_nonzero (hm : 93/2000 ≤ minTriangleArea W)
    {i j : Fin 5} (hne : i ≠ j) : sarea O (X i) (X j) ≠ 0 := by
  have hn := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le hm)
    0 (freeIndex i) (freeIndex j) (anchor_ne_free 0 (by decide) i)
    (freeIndex_ne hne) (anchor_ne_free 0 (by decide) j)
  rwa [config_freeIndex,config_freeIndex] at hn

private theorem above_right (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {p q : Fin 5}
    (hp : InCell h c d f (X p) .right) (hq : InCell h c d f (X q) .top) :
    0 < sarea O (X p) (X q) := by
  have hP := (right_edges ha (hs p) hp).od
  rw [sarea_swap₂₃ O (X p) D,neg_lt_zero] at hP
  exact ray_trans (positive_x ha hs hm p) (by norm_num : 0 ≤ D.1) (hs q).1
    hP (top_edges ha (hs q) hq).od

private theorem below_left (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {p q : Fin 5}
    (hp : InCell h c d f (X p) .top) (hq : InCell h c d f (X q) .left) :
    0 < sarea O (X p) (X q) := by
  have hP := (top_edges ha (hs p) hp).of_line
  rw [sarea_swap₂₃ O (X p) F,neg_lt_zero] at hP
  have hQ := (left_as_right ha (hs q) hq).od
  change sarea (transpose O) (transpose F) (transpose (X q)) < 0 at hQ
  rw [sarea_transpose,neg_lt_zero] at hQ
  exact ray_trans (positive_x ha hs hm p) ha.2.2.2.1.le (hs q).1 hP hQ

theorem make_lower_frame (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j p q r : Fin 5} {cp cq cr : Cell}
    (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hfan : InTriangle (X j) (0,h) O (X i))
    (hp : InCell h c d f (X p) cp) (hq : InCell h c d f (X q) cq)
    (hr : InCell h c d f (X r) cr)
    (hpq : 0 < sarea O (X p) (X q)) (hpr : 0 < sarea O (X p) (X r))
    (hqr : 0 < sarea O (X q) (X r))
    (hP : cp ≠ .lower) (hQ : cq ≠ .lower) (hR : cr ≠ .lower)
    : LowerFrame h c d f (X i) (X j) (X p) (X q) (X r) := by
  have sep {a b : Fin 5} {u v : Cell} (he : u ≠ v)
      (ha' : InCell h c d f (X a) u) (hb' : InCell h c d f (X b) v) :=
    different_cells ha hs hm he ha' hb'
  have ip := sep hP.symm hi hp
  have iq := sep hQ.symm hi hq
  have ir := sep hR.symm hi hr
  have jp := sep hP.symm hj hp
  have jq := sep hQ.symm hj hq
  have jr := sep hR.symm hj hr
  have ne_of_pos {a b : Fin 5} (hp : 0 < sarea O (X a) (X b)) : a ≠ b := by
    rintro rfl
    simpa [sarea_self₂₃] using hp
  have npq := ne_of_pos hpq
  have npr := ne_of_pos hpr
  have nqr := ne_of_pos hqr
  let sel : Fin 5 → Fin 5 := ![i,j,p,q,r]
  have hsel : Function.Injective sel := by
    rw [← List.nodup_ofFn]
    simp [sel,List.ofFn_succ,hij,ip,iq,ir,jp,jq,jr,npq,npr,nqr]
  have hmin := hm.trans (reindex_free sel hsel)
  have e : X ∘ sel = ![X i,X j,X p,X q,X r] := by funext k; fin_cases k <;> rfl
  rw [e] at hmin
  refine ⟨ha,?_,hmin,hi,hj,hfan,hpq,hpr,hqr⟩
  intro i
  fin_cases i <;> apply hs

private theorem make_frame (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j p q r : Fin 5} {cp cr : Cell} (right : Bool)
    (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hfan : InTriangle (X j) (0,h) O (X i))
    (hp : InCell h c d f (X p) cp) (hq : InCell h c d f (X q) .top)
    (hr : InCell h c d f (X r) cr)
    (hpq : 0 < sarea O (X p) (X q)) (hpr : 0 < sarea O (X p) (X r))
    (hqr : 0 < sarea O (X q) (X r))
    (hP : cp ≠ .lower) (hR : cr ≠ .lower)
    (hcaps : if right then InCell h c d f (X p) .right ∧ InCell h c d f (X q) .top ∧ InCell h c d f (X r) .top
      else InCell h c d f (X p) .top ∧ InCell h c d f (X q) .top ∧ InCell h c d f (X r) .left) :
    Frame h c d f (X i) (X j) (X p) (X q) (X r) right := by
  exact ⟨make_lower_frame ha hs hm hi hj hij hfan hp hq hr hpq hpr hqr hP (by decide) hR,hcaps⟩

private theorem exists_frame_of_fan (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {i j p q r : Fin 5}
    (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower) (hij : i ≠ j)
    (hfan : InTriangle (X j) (0,h) O (X i))
    (ht : InCell h c d f (X p) .right ∨ InCell h c d f (X p) .left)
    (hq : InCell h c d f (X q) .top) (hr : InCell h c d f (X r) .top) (hqr : q ≠ r) :
    ∃ P Q R right, Frame h c d f (X i) (X j) P Q R right := by
  have ordered {q r : Fin 5} (hq : InCell h c d f (X q) .top) (hr : InCell h c d f (X r) .top)
      (hqR : 0 < sarea O (X q) (X r)) :
      ∃ P Q R right, Frame h c d f (X i) (X j) P Q R right := by
    rcases ht with hp | hp
    · exact ⟨X p,X q,X r,true,make_frame ha hs hm true hi hj hij hfan hp hq hr
        (above_right ha hs hm hp hq) (above_right ha hs hm hp hr) hqR (by decide) (by decide) ⟨hp,hq,hr⟩⟩
    · exact ⟨X q,X r,X p,false,make_frame ha hs hm false hi hj hij hfan hq hr hp
        hqR (below_left ha hs hm hq hp) (below_left ha hs hm hr hp) (by decide) (by decide) ⟨hq,hr,hp⟩⟩
  rcases lt_or_gt_of_ne (ray_nonzero hm hqr) with h | h
  · exact ordered hr hq (by rw [sarea_swap₂₃ O (X q) (X r),neg_pos]; exact h)
  · exact ordered hq hr h

end

theorem exists_frame {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : 1 < cellCount h c d f X .lower) (hr : 0 < cellCount h c d f X .right)
    (ht : 1 < cellCount h c d f X .top) :
    ∃ h c d f : ℝ, ∃ Y Z P Q R right, Frame h c d f Y Z P Q R right := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hr
  obtain ⟨q,hq,r,hr,hqr⟩ := Finset.one_lt_card.mp ht
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  have order {i j : Fin 5} (hij : i ≠ j)
      (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower)
      (ho : h*(X j).1+c*(X j).2 ≤ h*(X i).1+c*(X i).2) :
      ∃ h c d f : ℝ, ∃ Y Z P Q R right, Frame h c d f Y Z P Q R right := by
    rcases lt_or_gt_of_ne (ray_nonzero hm hij) with hn | hn
    · have ha' := anchors_transpose ha
      have hs' := fun i => unitSquare_transpose (hs i)
      have hm' : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
        rwa [minTriangleArea_transpose]
      have hi' := inCell_transpose (k := .lower) hi
      have hj' := inCell_transpose (k := .lower) hj
      have hp' := inCell_transpose (k := .right) hp
      have hq' := inCell_transpose (k := .top) hq
      have hr' := inCell_transpose (k := .top) hr
      have hpos : 0 < sarea (transpose O) (transpose (X i)) (transpose (X j)) := by
        rw [sarea_transpose,neg_pos]
        exact hn
      have ho' : c*(transpose (X j)).1+h*(transpose (X j)).2 ≤
          c*(transpose (X i)).1+h*(transpose (X i)).2 := by
        simpa only [transpose,add_comm] using ho
      obtain ⟨P,Q,R,right,S⟩ := exists_frame_of_fan ha' hs' hm' hi' hj' hij
        (fan_of_order ha' hi' hj' hpos ho') (Or.inr hp') hq' hr' hqr
      exact ⟨c,h,f,d,transpose (X i),transpose (X j),P,Q,R,right,S⟩
    · obtain ⟨P,Q,R,right,S⟩ := exists_frame_of_fan ha hs hm hi hj hij
        (fan_of_order ha hi hj hn ho) (Or.inl hp) hq hr hqr
      exact ⟨h,c,d,f,X i,X j,P,Q,R,right,S⟩
  rcases le_total (h*(X j).1+c*(X j).2) (h*(X i).1+c*(X i).2) with ho | ho
  · exact order hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj) ho
  · exact order hij.symm (mem_cellLabels.mp hj) (mem_cellLabels.mp hi) ho

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
