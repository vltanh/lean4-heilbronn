module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.InitialGeometry

/-! The rational geometric bounds with both side caps occupied. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Nine.SixBoundary (transpose)
open Nine.QuadrilateralHull (InQuad)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "B" => (22/25 : ℝ)
local notation "b₀" => (347/440 : ℝ)
local notation "a₀" => (93/880 : ℝ)
local notation "δ" => (968/1735 : ℝ)

structure AnchorBox (h c d f : ℝ) : Prop where
  h_low : b₀ < h
  h_high : h < B
  c_low : b₀ < c
  c_high : c < B
  d_low : δ ≤ d
  d_high : d < B
  f_low : δ ≤ f
  f_high : f < B

theorem anchor_box {h c d f : ℝ} (ha : C1Anchors h c d f) (hρ : ρ < h*c)
    (hr : s ≤ d*c*(1-c)) (hl : s ≤ f*h*(1-h)) : AnchorBox h c d f := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := ha
  have hH := hd.trans_le hdh
  have hC := hf.trans_le hfc
  have high {z : ℝ} (hz : z ≤ 1) (ht : s ≤ z^2*(1-z)) : z < B := by
    by_contra! h
    have h₂ : B^2 ≤ z^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z+B by linarith only [h])]
    have ht' : z^2*(1-z) ≤ B^2*(1-B) := by
      have hp : 0 ≤ z*z+z*B+B*B-z-B := by
        nlinarith only [h₂,hz,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B by norm_num)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) hp]
    linarith only [ht,ht']
  have ⟨hh',hc'⟩ : h < B ∧ c < B := by
    rcases le_total c h with h | h
    · have hu := mul_le_mul_of_nonneg_right (hfc.trans h)
        (mul_nonneg hH.le (sub_nonneg.mpr hh.le))
      have hm := high hh.le (by nlinarith only [hu,hl])
      exact ⟨hm,h.trans_lt hm⟩
    · have hu := mul_le_mul_of_nonneg_right (hdh.trans h)
        (mul_nonneg hC.le (sub_nonneg.mpr hc.le))
      have hm := high hc.le (by nlinarith only [hu,hr])
      exact ⟨h.trans_lt hm,hm⟩
  have hl₀ : b₀ < h := by
    nlinarith only [hρ,mul_nonneg hH.le (sub_nonneg.mpr hc'.le)]
  have hc₀ : b₀ < c := by
    nlinarith only [hρ,mul_nonneg hC.le (sub_nonneg.mpr hh'.le)]
  have low {e z : ℝ} (he : 0 ≤ e) (hz : b₀ ≤ z) (hu : s ≤ e*z*(1-z)) : δ ≤ e := by
    have hc : z*(1-z) ≤ b₀*(1-b₀) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+b₀-1 by linarith only [hz])]
    nlinarith only [hu,mul_le_mul_of_nonneg_left hc he]
  exact ⟨hl₀,hh',hc₀,hc',low hd.le hc₀.le hr,hdh.trans_lt hh',low hf.le hl₀.le hl,hfc.trans_lt hc'⟩

theorem AnchorBox.transpose {h c d f : ℝ} (hb : AnchorBox h c d f) : AnchorBox c h f d :=
  ⟨hb.c_low,hb.c_high,hb.h_low,hb.h_high,hb.f_low,hb.f_high,hb.d_low,hb.d_high⟩

structure RightBox (c d : ℝ) (P : Point) : Prop where
  x_low : b₀+a₀ ≤ P.1
  x_high : P.1 ≤ 1
  y_low : a₀ ≤ P.2
  y_high : P.2 ≤ 11/25
  x_gap : s ≤ P.1-c
  y_gap : s ≤ d-P.2

theorem right_box {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hb : AnchorBox h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X)) (i : Fin 5)
    (hi : InCell h c d f (X i) .right) : RightBox c d (X i) := by
  let P := X i
  have hP := hs i
  have hd := ha.1
  have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have hp := (right_cap_support ha hs hm i hi).1
  have hgap : 0 ≤ P.1-c := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hp) (mul_pos hc hd)
  have hcy := (coord_clearance ha hs hm i).2
  have hneg := right_point_signed hm i hi
  have hproj : s ≤ (1-c)*(d-P.2) := by
    simp only [sarea] at hneg
    nlinarith only [hneg,mul_nonneg hd.le (sub_nonneg.mpr hP.2.1)]
  have hgap' : 0 ≤ d-P.2 := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hproj)
    (sub_pos.mpr ha.2.2.2.2.2)
  have hcd : c*d ≤ B := by
    nlinarith only [hb.d_high,mul_nonneg hd.le (sub_nonneg.mpr ha.2.2.2.2.2.le)]
  refine ⟨?_,hP.2.1,?_,?_,?_,?_⟩
  · nlinarith only [hp,hb.c_low,mul_le_mul_of_nonneg_right hcd hgap]
  · nlinarith only [hcy,mul_le_mul_of_nonneg_right hb.c_high.le hP.2.2.1]
  · have h := mul_le_mul (show 1-c ≤ 1-b₀ by linarith only [hb.c_low])
      (show d-P.2 ≤ B-P.2 by linarith only [hb.d_high]) hgap' (by norm_num)
    nlinarith only [h,hproj]
  · nlinarith only [hp,mul_nonneg (show 0 ≤ 1-c*d by linarith only [hcd]) hgap]
  · nlinarith only [hproj,mul_nonneg hc.le hgap']

theorem left_box {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hb : AnchorBox h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X)) (i : Fin 5)
    (hi : InCell h c d f (X i) .left) : RightBox h f (transpose (X i)) := by
  have hm' : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rwa [minTriangleArea_transpose]
  exact right_box (anchors_transpose ha) hb.transpose (fun j => unitSquare_transpose (hs j)) hm'
    i (inCell_transpose (k := .left) hi)

structure CentralBox (P : Point) : Prop where
  x_low : a₀ ≤ P.1
  x_high : P.1 ≤ 1-s
  y_low : a₀ ≤ P.2
  y_high : P.2 ≤ 1-s
  sum_low : (ρ+s)/B ≤ P.1+P.2

theorem central_box {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hb : AnchorBox h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X)) (hh : ρ < h*c) (i : Fin 5)
    (hi : InCell h c d f (X i) .central) : CentralBox (X i) := by
  let U := X i
  let C : Point := (c,0)
  let H : Point := (0,h)
  let D : Point := (1,d)
  let F : Point := (f,1)
  have hU := hs i
  have hI : InQuad U H C D F := hi
  have get (j k : Fin 10) (hj : j.val < 5) (hk : k.val < 5) (hne : j ≠ k)
      (hp : 0 < sarea (config h c d f X j) (config h c d f X k) U) :
      s ≤ sarea (config h c d f X j) (config h c d f X k) U := by
    have hp' : 0 < sarea (config h c d f X j) (config h c d f X k) (config h c d f X (freeIndex i)) := by
      rwa [config_freeIndex]
    have hh := signed_clearance hm j k (freeIndex i) hne (anchor_ne_free k hk i) (anchor_ne_free j hj i) hp'
    rwa [config_freeIndex] at hh
  have hCD : s ≤ sarea C D U := get 1 2 (by decide) (by decide) (by decide) hI.2.1
  have hDF : s ≤ sarea D F U := get 2 3 (by decide) (by decide) (by decide) hI.2.2.1
  have hFH : s ≤ sarea F H U := get 3 4 (by decide) (by decide) (by decide) hI.2.2.2
  have hHC : s ≤ sarea H C U := get 4 1 (by decide) (by decide) (by decide) hI.1
  have ⟨hx,hy⟩ := coord_clearance ha hs hm i
  have dh := ha.2.1
  have fc := ha.2.2.2.2.1
  have h₁ := ha.2.2.1
  have c₁ := ha.2.2.2.2.2
  have d₁ := dh.trans_lt h₁
  have f₁ := fc.trans_lt c₁
  have ex : (1-f)*sarea C D U+(1-c)*sarea D F U = sarea C D F*(1-U.1) := by
    simp only [sarea,C,D,F]; ring
  have ey : (1-d)*sarea F H U+(1-h)*sarea D F U = sarea H D F*(1-U.2) := by
    simp only [sarea,H,D,F]; ring
  have bx : sarea C D F ≤ 1-f := by
    simp only [sarea,C,D,F]
    nlinarith only [mul_nonneg (sub_nonneg.mpr d₁.le) (sub_nonneg.mpr fc)]
  have by' : sarea H D F ≤ 1-d := by
    simp only [sarea,H,D,F]
    nlinarith only [mul_nonneg (sub_nonneg.mpr f₁.le) (sub_nonneg.mpr dh)]
  have cap (a b u : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hu : u ≤ 1)
      {p q r : ℝ} (hp : s ≤ p) (hq : s ≤ q) (hr : r ≤ a) (he : a*p+b*q = r*(1-u)) :
      u ≤ 1-s := by
    have hle := mul_le_mul_of_nonneg_left hp ha.le
    have hneg := mul_nonneg hb ((by norm_num : 0 ≤ s).trans hq)
    have hu' := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)
    have hprod : a*s ≤ a*(1-u) := by linarith only [he,hle,hneg,hu']
    have hle := le_of_mul_le_mul_left hprod ha
    linarith only [hle]
  refine ⟨?_, cap _ _ _ (sub_pos.mpr f₁) (sub_nonneg.mpr c₁.le) hU.2.1 hCD hDF bx ex,
    ?_, cap _ _ _ (sub_pos.mpr d₁) (sub_nonneg.mpr h₁.le) hU.2.2.2 hFH hDF by' ey,?_⟩
  · nlinarith only [hx,mul_le_mul_of_nonneg_right hb.h_high.le hU.1]
  · nlinarith only [hy,mul_le_mul_of_nonneg_right hb.c_high.le hU.2.2.1]
  · simp only [sarea,H,C] at hHC
    nlinarith only [hh,hHC,mul_le_mul_of_nonneg_right hb.h_high.le hU.1,
      mul_le_mul_of_nonneg_right hb.c_high.le hU.2.2.1]

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
