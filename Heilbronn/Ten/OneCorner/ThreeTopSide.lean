module

public import Heilbronn.Ten.OneCorner.Counts
import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-! Three top points exclude either occupied side cap, by two uses of the five-point endpoint bound. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open Nine.SixBoundary (transpose)
open Nine.TypeII (kEnd endpointTriangleTheorem)

local notation "s" => (93 / 1000 : ℝ)
local notation "G" => (1457 / 250 : ℝ)

private theorem five_endpoint_floor {A B C P Q R : Point}
    (hA : 0 ≤ sarea A B C)
    (hp : P ∈ convexHull ℝ ({A,B,C} : Set Point))
    (hq : Q ∈ convexHull ℝ ({A,B,C} : Set Point))
    (hr : R ∈ convexHull ℝ ({A,B,C} : Set Point))
    (hm : 93/2000 ≤ minTriangleArea ![A,B,P,Q,R]) :
    G*s ≤ sarea A B C := by
  let K := 3 + 2 * Real.sqrt 2
  have hK : 0 < K := by dsimp [K]; positivity
  have he : K*kEnd = 1 := by
    dsimp [K,kEnd]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr₂ : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hG : G < K := by dsimp [K]; linarith only [hr₂]
  have hs := hm.trans (endpointTriangleTheorem _ _ _ _ _ _ hp hq hr)
  rw [triangleArea_eq,abs_of_nonneg hA] at hs
  have hb := mul_le_mul_of_nonneg_left hs hK.le
  rw [← mul_assoc,he,one_mul] at hb
  linarith only [hb,hG]

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "V" => config h c d f X

private theorem top_coordinates {Q : Point} (hA : C1Anchors h c d f) (hQ : Q ∈ unitSquare)
    (ht : InCell h c d f Q .top) : f < Q.1 ∧ d < Q.2 := by
  have hf := hA.2.2.2.2.1.trans_lt hA.2.2.2.2.2
  have hd := hA.2.1.trans_lt hA.2.2.1
  have hs : sarea (1,d) (f,1) Q < 0 := ht
  simp only [sarea] at hs
  constructor
  · have h : 0 < (1-d)*(Q.1-f) := by
      nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr hQ.2.2.2)]
    exact sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr hd.le))
  · have h : 0 < (1-f)*(Q.2-d) := by
      nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hQ.2.1)]
    exact sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr hf.le))

/-- A right cap point cuts the three top points into a smaller endpoint triangle. -/
theorem three_top_not_right (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea V) (ht : 3 ≤ cellCount h c d f X .top)
    (hr : 0 < cellCount h c d f X .right) : False := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hr
  have hpI : InCell h c d f (X p) .right := mem_cellLabels.mp hp
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp ht
  have mins : 93/2000 ≤ minTriangleArea ![(f,1),(1,d),X i,X j,X k] := by
    apply min_selected (m := 2) (n := 3) (by decide) hm ![3,2] ![i,j,k] (by decide)
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ,hij,hik,hjk]
    · intro m
      fin_cases m
      · rfl
      · rfl
      · exact (config_freeIndex h c d f X i).symm
      · exact (config_freeIndex h c d f X j).symm
      · exact (config_freeIndex h c d f X k).symm
  obtain ⟨hx,hcd,hdlo⟩ := right_cap_support hA hX hm p hpI
  have anchors := hA
  obtain ⟨hd,hdh,hh,_,hfc,hc⟩ := anchors
  have hd₁ := hdh.trans_lt hh
  have hf₁ := hfc.trans_lt hc
  have hflo := (exterior_anchor_bounds hA hm).2.1
  have eqTop : sarea (f,1) (1,d) (1,1) = (1-f)*(1-d) := by simp only [sarea]; ring
  have hcap (j : Fin 5) (hj : InCell h c d f (X j) .top) :
      X j ∈ convexHull ℝ ({(f,1),(1,d),(1,1)} : Set Point) := by
    rw [show ({(f,1),(1,d),(1,1)} : Set Point) = {(1,d),(f,1),(1,1)} by
      ext Z
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto]
    exact top_cap_mem hA (hX j) hj
  have hbig := five_endpoint_floor
    (by rw [eqTop]; exact mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr hd₁.le))
    (hcap i (mem_cellLabels.mp hi)) (hcap j (mem_cellLabels.mp hj)) (hcap k (mem_cellLabels.mp hk)) mins
  rw [eqTop] at hbig
  have hdhi : d < 403/1000 := by
    nlinarith only [hbig,mul_nonneg (sub_nonneg.mpr hflo) (sub_nonneg.mpr hd₁.le)]
  have cmp : (2304/10000 : ℝ) * d < s := by linarith only [hdhi]
  have hc_hi : c < 640/1000 := by
    by_contra! h
    nlinarith only [hcd,cmp,mul_nonneg hd.le
      (mul_nonneg (show 0 ≤ c-(360/1000 : ℝ) by linarith only [h])
        (sub_nonneg.mpr h))]
  have px : 960/1000 < (X p).1 := by
    by_contra! h
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (by linarith [(hX p).1] : 0 ≤ 960/1000+(X p).1)
    have h₂ : c*((X p).1-c) ≤ (480/1000)^2 := by nlinarith only [h₁,sq_nonneg ((X p).1-2*c)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
    linarith only [hx,h₃,hdhi]
  have py : d-(X p).2 < 258/1000 := by
    have h₁ := (coord_clearance hA hX hm p).2
    nlinarith only [h₁,hdhi,mul_nonneg (sub_nonneg.mpr hc_hi.le) (hX p).2.2.1]
  have below : ∀ t, InCell h c d f (X t) .top → (X t).1 < 737/1000 := by
    intro t ht
    have pn := TopPair.different_cells hA hX hm (by decide : Cell.right ≠ Cell.top) hpI ht
    have du := (top_coordinates hA (hX t) ht).2
    have dy := (right_point_coordinates hA (hX p) hpI).1
    have eq : sarea (1,d) (X t) (X p) =
        (1-(X p).1)*((X t).2-d)+(d-(X p).2)*(1-(X t).1) := by simp only [sarea]; ring
    have harea := doubled_clearance hm 2 (freeIndex t) (freeIndex p)
      (anchor_ne_free 2 (by decide) t) ((Fin.natAdd_injective 5 5).ne pn.symm)
      (anchor_ne_free 2 (by decide) p)
    rw [config_freeIndex,config_freeIndex] at harea
    change s ≤ |sarea (1,d) (X t) (X p)| at harea
    rw [eq,abs_of_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hX p).2.1) (sub_nonneg.mpr du.le))
      (mul_nonneg (sub_nonneg.mpr dy.le) (sub_nonneg.mpr (hX t).2.1)))] at harea
    by_contra! hl
    have e₁ : (1-(X p).1)*((X t).2-d) ≤ (40/1000 : ℝ)*(628/1000) :=
      mul_le_mul (by linarith only [px]) (by linarith only [(hX t).2.2.2,hdlo])
        (sub_nonneg.mpr du.le) (by norm_num)
    have e₂ : (d-(X p).2)*(1-(X t).1) ≤ (258/1000 : ℝ)*(263/1000) :=
      mul_le_mul py.le (by linarith only [hl]) (sub_nonneg.mpr (hX t).2.1) (by norm_num)
    linarith only [harea,e₁,e₂]
  let W : Point := (737/1000,1)
  have hfhi := (top_coordinates hA (hX i) (mem_cellLabels.mp hi)).1.trans (below i (mem_cellLabels.mp hi))
  have eW : sarea (f,1) (1,d) W = (1-d)*(737/1000-f) := by simp only [W,sarea]; ring
  have hW : 0 < sarea (f,1) (1,d) W := by rw [eW]; exact mul_pos (sub_pos.mpr hd₁) (sub_pos.mpr hfhi)
  have shrink (t : Fin 5) (ht : InCell h c d f (X t) .top) :
      X t ∈ convexHull ℝ ({(f,1),(1,d),W} : Set Point) := by
    have hu := below t ht
    have hs := hX t
    have hArea : sarea (1,d) (f,1) (X t) < 0 := ht
    apply mem_convexHull_of_sarea hW
    · simp only [W,sarea]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁.le) (sub_nonneg.mpr hu.le),hs.2.2.2]
    · simp only [W,sarea]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hfhi.le) (sub_nonneg.mpr hs.2.2.2)]
    · rw [sarea_swap₁₂ (1,d) (f,1)]
      exact neg_nonneg.mpr hArea.le
  have hsmall := five_endpoint_floor hW.le
    (shrink i (mem_cellLabels.mp hi)) (shrink j (mem_cellLabels.mp hj)) (shrink k (mem_cellLabels.mp hk)) mins
  rw [eW] at hsmall
  have hl : (1-d)*(737/1000-f) ≤ (628/1000 : ℝ)*(644/1000) :=
    mul_le_mul (by linarith only [hdlo]) (by linarith only [hflo]) (sub_nonneg.mpr hfhi.le) (by norm_num)
  linarith only [hsmall,hl]

theorem three_top_not_left (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea V) (ht : 3 ≤ cellCount h c d f X .top)
    (hl : 0 < cellCount h c d f X .left) : False := by
  exact three_top_not_right (X := transpose ∘ X) (anchors_transpose hA)
    (fun i => unitSquare_transpose (hX i)) (by rwa [minTriangleArea_transpose])
    ((cellCount_transpose h c d f X .top).symm ▸ ht)
    ((cellCount_transpose h c d f X .left).symm ▸ hl)

end

end Heilbronn.Ten.OneCorner
