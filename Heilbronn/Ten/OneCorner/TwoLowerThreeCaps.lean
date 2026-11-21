module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.SideSigns

/-! Two lower points prevent simultaneous occupancy of the three exterior caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeCaps

open Nine.SixBoundary (transpose sarea_transpose)
open ThreeLowerSide (right_edges)
open ThreeLowerTwoTop (top_edges)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)

private def anchorPolynomial (z : ℝ) : ℝ :=
  23250000*z^4-180614500*z^3+268737713*z^2-125346463*z+11198037

private theorem polynomial_nonnegative {h c d f : ℝ} (ha : C1Anchors h c d f)
    (hc : ρ < h*c) (hhρ : ρ < h)
    (hr : s ≤ d*c*(1-c)) (hl : s ≤ f*h*(1-h)) (ht : s ≤ (1-d)*(1-f)) :
    0 ≤ anchorPolynomial h := by
  have hA := ha
  obtain ⟨hd,hdh,hh,hf,hfc,hc₁⟩ := hA
  have hh₀ := hd.trans_le hdh
  have hd₀ := sub_nonneg.mpr (hdh.trans hh.le)
  have hf₀ := sub_nonneg.mpr (hfc.trans hc₁.le)
  have hhh := mul_nonneg hh₀.le (sub_nonneg.mpr hh.le)
  have hρ := mul_nonneg (show 0 ≤ ρ by norm_num) (sub_nonneg.mpr hhρ.le)
  have hcomp : h^2*(c*(1-c)) ≤ ρ*(h-ρ) := by
    have h := mul_nonneg (sub_nonneg.mpr hc.le)
      (show 0 ≤ h*c+ρ-h by linarith only [hc,hh])
    nlinarith only [h]
  have hd' : s*h^2 ≤ d*(ρ*(h-ρ)) := by
    have h := mul_le_mul_of_nonneg_right hr (sq_nonneg h)
    have hg := mul_le_mul_of_nonneg_left hcomp hd.le
    nlinarith only [h,hg]
  have ha₁ : h*(1-h)*(1-f) ≤ h*(1-h)-s := by nlinarith only [hl]
  have ha₂ : (ρ*(h-ρ))*(1-d) ≤ ρ*(h-ρ)-s*h^2 := by nlinarith only [hd']
  have hmul := mul_le_mul ha₁ ha₂ (mul_nonneg hρ hd₀) ((mul_nonneg hhh hf₀).trans ha₁)
  have harea := mul_le_mul_of_nonneg_right ht (mul_nonneg hhh hρ)
  unfold anchorPolynomial
  nlinarith only [hmul,harea]

private theorem anchor_polynomial_box {z : ℝ} (hρ : ρ < z) (hz : z < 177/200)
    (hP : 0 ≤ anchorPolynomial z) : 807/1000 < z ∧ z < 86/100 := by
  constructor
  · by_contra! hn
    let t := (807/1000 : ℝ)-z
    have ht₀ : 0 ≤ t := sub_nonneg.mpr hn
    have ht₁ : t ≤ 113/1000 := by dsimp [t]; linarith only [hρ]
    have e : anchorPolynomial z =
        t^2*(23250000*t^2+105563500*t-77680756)-(8796113899/2000)*t-15458353653/4000000 := by
      simp only [anchorPolynomial,t]
      ring
    have hquad : t^2 ≤ (113/1000)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁)
        (show 0 ≤ 113/1000+t by positivity)]
    have hneg : 23250000*t^2+105563500*t-77680756 ≤ 0 := by
      linarith only [hquad,ht₁]
    nlinarith only [hP,e,ht₀,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hneg]
  · by_contra! hn
    let t := z-(86/100 : ℝ)
    have ht₀ : 0 ≤ t := sub_nonneg.mpr hn
    have ht₁ : t ≤ 1/40 := by dsimp [t]; linarith only [hz]
    have e : anchorPolynomial z =
        t^2*(23250000*t^2-100634500*t-94073497)-(117796031/25)*t-11263343/2500 := by
      simp only [anchorPolynomial,t]
      ring
    have hquad : t^2 ≤ (1/40)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (show 0 ≤ 1/40+t by positivity)]
    have hneg : 23250000*t^2-100634500*t-94073497 ≤ 0 := by
      linarith only [hquad,ht₀]
    nlinarith only [hP,e,ht₀,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hneg]

structure AnchorBox (h c d f : ℝ) : Prop where
  h_low : 807/1000 < h
  h_high : h < 86/100
  c_low : 807/1000 < c
  c_high : c < 86/100
  d_low : 597/1000 < d
  d_high : d < 77/100
  f_low : 597/1000 < f
  f_high : f < 77/100

theorem AnchorBox.transpose {h c d f : ℝ} (hb : AnchorBox h c d f) : AnchorBox c h f d :=
  ⟨hb.c_low,hb.c_high,hb.h_low,hb.h_high,hb.f_low,hb.f_high,hb.d_low,hb.d_high⟩

theorem anchor_box {h c d f : ℝ} (ha : C1Anchors h c d f) (hc : ρ < h*c)
    (hd₁ : d ≤ 1-s) (hf₁ : f ≤ 1-s)
    (hr : s ≤ d*c*(1-c)) (hl : s ≤ f*h*(1-h)) (ht : s ≤ (1-d)*(1-f)) :
    AnchorBox h c d f := by
  have hA := ha
  obtain ⟨hd,hdh,hh,hf,hfc,hc₁⟩ := hA
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  have hhρ := hc.trans_le (mul_le_of_le_one_right hh₀.le hc₁.le)
  have hcρ := hc.trans_le (mul_le_of_le_one_left hc₀.le hh.le)
  have preliminary {b a : ℝ} (hb : ρ < b) (hb' : b ≤ 1) (ha : a ≤ 1-s)
      (hc : s ≤ a*b*(1-b)) : b < 177/200 := by
    by_contra! hn
    have hcomp : b*(1-b) ≤ (177/200 : ℝ)*(1-177/200) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
        (by linarith only [hb] : 0 ≤ b+177/200-1)]
    have h₀ : 0 ≤ b*(1-b) := mul_nonneg (by linarith only [hb]) (sub_nonneg.mpr hb')
    have hl := mul_le_mul ha hcomp h₀ (by norm_num : 0 ≤ 1-s)
    nlinarith only [hc,hl]
  have hpre := preliminary hhρ hh.le hf₁ hl
  have cpre := preliminary hcρ hc₁.le hd₁ hr
  have hneg := polynomial_nonnegative ha hc hhρ hr hl ht
  have cneg := polynomial_nonnegative (anchors_transpose ha) (by simpa only [mul_comm] using hc) hcρ hl hr
    (by simpa only [mul_comm] using ht)
  obtain ⟨hlow,hhigh⟩ := anchor_polynomial_box hhρ hpre hneg
  obtain ⟨clow,chigh⟩ := anchor_polynomial_box hcρ cpre cneg
  have contact_low {a b : ℝ} (a₀ : 0 ≤ a) (hb : 807/1000 < b) (hc : s ≤ a*b*(1-b)) :
      597/1000 < a := by
    by_contra! hn
    have hcomp : b*(1-b) ≤ (807/1000 : ℝ)*(1-807/1000) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb.le)
        (by linarith only [hb] : 0 ≤ b+807/1000-1)]
    have h := mul_le_mul_of_nonneg_left hcomp a₀
    nlinarith only [hc,h,hn]
  have dlow := contact_low hd.le clow hr
  have flow := contact_low hf.le hlow hl
  have contact_high {a b : ℝ} (ha : a ≤ 1) (hb : 597/1000 < b) (ht : s ≤ (1-a)*(1-b)) :
      a < 77/100 := by
    have h := mul_le_mul_of_nonneg_left (show 1-b ≤ 403/1000 by linarith only [hb]) (sub_nonneg.mpr ha)
    nlinarith only [ht,h]
  exact ⟨hlow,hhigh,clow,chigh,dlow,contact_high (hdh.trans hh.le) flow ht,
    flow,contact_high (hfc.trans hc₁.le) dlow (by simpa only [mul_comm] using ht)⟩

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "V" => config h c d f X
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem top_signed (hm : 93/2000 ≤ minTriangleArea V) (i : Fin 5)
    (hi : InCell h c d f (X i) .top) : s ≤ -sarea D F (X i) := by
  have hs := doubled_clearance hm 2 3 (freeIndex i) (by decide)
    (anchor_ne_free 3 (by decide) i) (anchor_ne_free 2 (by decide) i)
  rw [config_freeIndex] at hs
  change s ≤ |sarea D F (X i)| at hs
  rwa [abs_of_neg (show sarea D F (X i) < 0 from hi)] at hs

private theorem top_support (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea V) (i : Fin 5) (hi : InCell h c d f (X i) .top) :
    s ≤ (1-d)*(1-f) := by
  have hc := top_signed hm i hi
  have hd := sub_nonneg.mpr (ha.2.1.trans ha.2.2.1.le)
  have hf := sub_nonneg.mpr (ha.2.2.2.2.1.trans ha.2.2.2.2.2.le)
  simp only [sarea] at hc
  nlinarith only [hc,mul_nonneg hd (sub_nonneg.mpr (hs i).2.1),
    mul_nonneg hf (sub_nonneg.mpr (hs i).2.2.2)]

/-- The right-cap point bounds the horizontal coordinate of the top-cap point. -/
theorem right_push (ha : C1Anchors h c d f) (hb : AnchorBox h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea V)
    (p q : Fin 5) (hp : InCell h c d f (X p) .right) (hq : InCell h c d f (X q) .top) :
    (X q).1 < 892/1000 := by
  let P := X p
  let Q := X q
  have hP := right_edges ha (hs p) hp
  have hQ := top_edges ha (hs q) hq
  have hcost := (right_cap_support ha hs hm p hp).1
  have cy := (coord_clearance ha hs hm p).2
  have hhP := hs p
  have hhQ := hs q
  have d₀ := ha.1
  have c₀ := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have hcd : c*d ≤ (86/100 : ℝ)*(77/100) :=
    mul_le_mul hb.c_high.le hb.d_high.le d₀.le (by norm_num)
  have hcd₀ := mul_pos c₀ d₀
  have hpx : 1-P.1 < 53/1000 := by
    by_contra! hn
    have hdiff : P.1-c ≤ 14/100 := by linarith only [hn,hb.c_low]
    have hdiff₀ := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hcost) hcd₀
    have hb := mul_le_mul hcd hdiff hdiff₀ (by norm_num : (0:ℝ) ≤ 86/100*(77/100))
    nlinarith only [hcost,hb]
  have hpy : d-P.2 < 663/1000 := by
    by_contra! hn
    have hle : P.2 ≤ 107/1000 := by linarith only [hn,hb.d_high]
    have hh := mul_le_mul hb.c_high.le hle hhP.2.2.1 (by norm_num : (0:ℝ) ≤ 86/100)
    nlinarith only [cy,hh]
  have hy : P.2 < d := by
    have he := hP.od
    simp only [sarea] at he
    nlinarith only [he,mul_nonneg d₀.le (sub_nonneg.mpr hhP.2.1)]
  have hpq : p ≠ q := by
    rintro rfl
    exact hP.cd.not_gt hQ.cd
  have hArea := doubled_clearance hm 2 (freeIndex p) (freeIndex q)
    (anchor_ne_free 2 (by decide) p) (freeIndex_ne hpq) (anchor_ne_free 2 (by decide) q)
  rw [config_freeIndex,config_freeIndex] at hArea
  change s ≤ |sarea D P Q| at hArea
  have e : -sarea D P Q = (1-P.1)*(Q.2-d)+(d-P.2)*(1-Q.1) := by simp only [sarea]; ring
  have hsg : sarea D P Q ≤ 0 := by
    have h : 0 ≤ -sarea D P Q := by
      rw [e]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hhP.2.1) (sub_nonneg.mpr hQ.above_d.le))
        (mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hhQ.2.1))
    exact neg_nonneg.mp h
  rw [abs_of_nonpos hsg,e] at hArea
  by_contra! hu
  have hy₁ : Q.2-d ≤ 403/1000 := by linarith only [hhQ.2.2.2,hb.d_low]
  have hb₁ := mul_le_mul hpx.le hy₁ (sub_nonneg.mpr hQ.above_d.le) (by norm_num : (0:ℝ) ≤ 53/1000)
  have hu₁ : 1-Q.1 ≤ 108/1000 := by linarith only [hu]
  have hb₂ := mul_le_mul hpy.le hu₁ (sub_nonneg.mpr hhQ.2.1) (by norm_num : (0:ℝ) ≤ 663/1000)
  linarith only [hArea,hb₁,hb₂]

theorem not_three_caps (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea V)
    (hlow : 1 < cellCount h c d f X .lower)
    (hr : 0 < cellCount h c d f X .right) (ht : 0 < cellCount h c d f X .top)
    (hl : 0 < cellCount h c d f X .left) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hlow
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hr
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ht
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hl
  have hp := mem_cellLabels.mp hp
  have hq := mem_cellLabels.mp hq
  have hr := mem_cellLabels.mp hr
  have hroot : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhc := lower_pair_area ha hm hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj)
  have hρ : ρ < h*c := by linarith only [hroot,hhc]
  obtain ⟨_,_,hd₁,hf₁⟩ := exterior_anchor_bounds ha hm
  have hR := (right_cap_support ha hs hm p hp).2.1
  have hL := (left_cap_support ha hs hm r hr).2.1
  have hT := top_support ha hs hm q hq
  have hb := anchor_box ha hρ hd₁ hf₁ hR hL hT
  have hu := right_push ha hb hs hm p q hp hq
  have hm' : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rwa [minTriangleArea_transpose]
  have hv : (X q).2 < 892/1000 :=
    right_push (anchors_transpose ha) hb.transpose (fun i => unitSquare_transpose (hs i))
      hm' r q (inCell_transpose (k := .left) hr) (inCell_transpose (k := .top) hq)
  have hc := top_signed hm q hq
  have e := top_edges ha (hs q) hq
  have e₁ := mul_nonneg (sub_nonneg.mpr hb.d_low.le) (sub_nonneg.mpr e.beyond_f.le)
  have e₂ := mul_nonneg (sub_nonneg.mpr hb.f_low.le)
      (sub_nonneg.mpr (hb.d_low.le.trans e.above_d.le))
  simp only [sarea] at hc
  nlinarith only [hc,e₁,e₂,hu,hv]

/-- Two points in the lower triangle and three occupied exterior caps force a smaller triangle. -/
theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hlow : 1 < cellCount h c d f X .lower)
    (hr : 0 < cellCount h c d f X .right) (ht : 0 < cellCount h c d f X .top)
    (hl : 0 < cellCount h c d f X .left) : minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  exact not_three_caps ha hs hm hlow hr ht hl

end


end Heilbronn.Ten.OneCorner.TwoLowerThreeCaps
