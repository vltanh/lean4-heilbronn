module

public import Heilbronn.Ten.OneCorner.TopPair.Bounds

/-! The anchor, cap, and contact estimates for one side and one top point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open TopPair (SideWitness)
local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "b" => (177/200 : ℝ)
local notation "d₀" => (7750/17697 : ℝ)
local notation "d₁" => (814/907 : ℝ)
local notation "f₁" => (1-s/(1-d₀))

structure RightAnchorBox (h c d f : ℝ) : Prop where
  hl : ρ/b ≤ h
  cl : ρ ≤ c
  ch : c ≤ b
  dl : d₀ ≤ d
  dh : d ≤ d₁
  fl : s ≤ f
  fh : f ≤ f₁

theorem right_anchor_box {h c d f : ℝ} (ha : C1Anchors h c d f) (hc₀ : ρ < h*c)
    (hf₀ : s ≤ f) (hcap : s ≤ (1-d)*(1-f)) (hs : s ≤ d*c*(1-c)) :
    RightAnchorBox h c d f := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := ha
  have hc' := hf.trans_le hfc
  have hh' := hd.trans_le hdh
  have cl : ρ ≤ c := hc₀.le.trans (mul_le_of_le_one_left hc'.le hh.le)
  have hcpos : 0 ≤ c*(1-c) := mul_nonneg hc'.le (sub_nonneg.mpr hc.le)
  have dmax : d ≤ 1-s := by
    nlinarith only [hcap,mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) hf.le]
  have dH : d ≤ d₁ := by
    nlinarith only [hcap,mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hf₀)]
  have cH : c ≤ b := by
    by_contra! hcB
    have compare : c*(1-c) ≤ b*(1-b) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcB.le)
        (show 0 ≤ c+b-1 by linarith only [hcB])]
    have hcB' := mul_le_mul dmax compare hcpos (by norm_num : (0:ℝ) ≤ 1-s)
    nlinarith only [hcB',hs]
  have hL : ρ/b ≤ h := by
    have hh := mul_le_mul_of_nonneg_left cH hh'.le
    nlinarith only [hh,hc₀]
  have cshape : c*(1-c) ≤ ρ*(1-ρ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr cl) (show 0 ≤ c+ρ-1 by linarith only [cl])]
  have dL : d₀ ≤ d := by
    have le' := mul_le_mul_of_nonneg_left cshape hd.le
    nlinarith only [le',hs]
  have fH : f ≤ f₁ := by
    have h' := mul_le_mul_of_nonneg_right (sub_le_sub_left dL 1) (sub_nonneg.mpr (hfc.trans hc.le))
    norm_num
    nlinarith only [hcap,h']
  exact ⟨hL,cl,cH,dL,dH,hf₀,fH⟩

theorem right_point_bounds {h c d f : ℝ} {X : Point} (ha : C1Anchors h c d f)
    (hb : RightAnchorBox h c d f) (hs : SideWitness c d X) :
    (ρ+s/(d₁*ρ) ≤ X.1 ∧ X.1 ≤ 1) ∧ (s/b ≤ X.2 ∧ X.2 ≤ d₁-s/(1-ρ)) := by
  have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have hcd := mul_pos hc ha.1
  have hx : 0 ≤ X.1-c := nonneg_of_mul_nonneg_right
    ((by norm_num : 0 ≤ s).trans hs.support) hcd
  have hy : 0 < d-X.2 := sub_pos.mpr hs.below
  have r₁ : s ≤ d₁*(c*(X.1-c)) := by
    have a := mul_le_mul_of_nonneg_right hb.dh (mul_nonneg hc.le hx)
    nlinarith only [a,hs.support]
  have r₂ : s/d₁ ≤ c*(X.1-c) := (div_le_iff₀ (by norm_num : 0 < d₁)).2 (by
    simpa only [mul_comm d₁] using r₁)
  have r₃ : (ρ+s/(d₁*ρ))*c ≤ c*c+s/d₁ := by
    have a := mul_nonneg (sub_nonneg.mpr hb.cl) (show 0 ≤ c-s/(d₁*ρ) by
      norm_num
      linarith only [hb.cl])
    norm_num at a ⊢
    nlinarith only [a]
  have xl : ρ+s/(d₁*ρ) ≤ X.1 := le_of_mul_le_mul_right (by nlinarith only [r₂,r₃]) hc
  have yl : s/b ≤ X.2 := (div_le_iff₀ (by norm_num : 0 < b)).2 (by
    have h' := mul_le_mul_of_nonneg_right hb.ch hs.square.2.2.1
    nlinarith only [h',hs.vertical])
  have yu : X.2 ≤ d₁-s/(1-ρ) := by
    have a := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.square.2.1 c) ha.1.le
    have b' := mul_le_mul_of_nonneg_right (sub_le_sub_left hb.cl 1) hy.le
    norm_num
    nlinarith only [hs.area,a,b',hb.dh]
  exact ⟨⟨xl,hs.square.2.1⟩,⟨yl,yu⟩⟩

theorem contact_lt {h d f : ℝ} (hf : 0 ≤ f) (hf₁ : f ≤ 1)
    (hcap : s ≤ (1-d)*(1-f))
    (hHDF : s ≤ (1-h)-f*(d-h)) (hHF : s ≤ h*f) : d < 897/1000 := by
  by_contra! hm
  have prod := mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) (sub_nonneg.mpr hf₁)
  have fcap : f ≤ 10/103 := by linarith only [prod,hcap]
  have identity : s ≤ f-d*f^2 := by
    nlinarith only [mul_nonneg hf (sub_nonneg.mpr hHDF),
      mul_nonneg (sub_nonneg.mpr hf₁) (sub_nonneg.mpr hHF)]
  have hdown := mul_le_mul_of_nonneg_right hm (sq_nonneg f)
  have hmono := mul_nonneg (sub_nonneg.mpr fcap)
    (show 0 ≤ 1-(897/1000:ℝ)*(f+10/103) by linarith only [fcap])
  nlinarith only [identity,hdown,hmono]

end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
