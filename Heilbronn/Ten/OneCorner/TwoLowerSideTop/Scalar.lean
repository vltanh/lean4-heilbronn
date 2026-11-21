module

public import Heilbronn.Ten.OneCorner.SidePairs

/-! The scalar box for a side-cap point and a pair of top-cap points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "a" => (841/1000 : ℝ)
local notation "δ" => (7750/17697 : ℝ)
local notation "μ" => (628/907 : ℝ)
local notation "ν" => (5009537/9947000 : ℝ)

structure SideBox (h c d f : ℝ) : Prop where
  hc : ρ < h*c
  h_low : ρ/a ≤ h
  c_low : ρ ≤ c
  c_high : c ≤ a
  d_low : δ ≤ d
  d_high : d ≤ μ
  f_low : s ≤ f
  f_high : f ≤ ν

theorem side_box {h c d f : ℝ} (ha : C1Anchors h c d f) (hprod : ρ < h*c)
    (hf₀ : s ≤ f) (ht : 3*s ≤ (1-d)*(1-f)) (hs : s ≤ d*c*(1-c)) :
    SideBox h c d f := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := ha
  have hc₀ := hf.trans_le hfc
  have hcρ := hprod.trans_le (mul_le_of_le_one_left hc₀.le hh.le)
  have hcomp : c*(1-c) ≤ ρ*(1-ρ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcρ.le)
      (show 0 ≤ c+ρ-1 by linarith only [hcρ])]
  have hd' : δ ≤ d := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left hcomp hd.le]
  have hdμ : d ≤ μ := by
    have h := mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hf₀)
    nlinarith only [h,ht]
  have hfν : f ≤ ν := by
    have h := mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr hd')
    nlinarith only [h,ht]
  have hca : c ≤ a := by
    by_contra! hlarge
    have hcomp : c*(1-c) ≤ a*(1-a) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlarge.le)
        (show 0 ≤ c+a-1 by linarith only [hlarge])]
    have hm := mul_le_mul (show d ≤ 693/1000 by linarith only [hdμ]) hcomp
      (mul_nonneg hc₀.le (sub_nonneg.mpr hc.le)) (by norm_num : (0:ℝ) ≤ 693/1000)
    nlinarith only [hm,hs]
  have hhρ : ρ/a ≤ h := by
    have h := mul_le_mul_of_nonneg_left hca (hd.trans_le hdh).le
    nlinarith only [h,hprod]
  exact ⟨hprod,hhρ,hcρ.le,hca,hd',hdμ,hf₀,hfν⟩

def rightGap (c d : ℝ) : ℝ := 1-c-s/(c*d)
def rightHeight (c d : ℝ) : ℝ := d-s/c
def endpointWidth (c d : ℝ) : ℝ := 1-(s-rightGap c d*(1-d))/rightHeight c d

private def areaUpper (c d : ℝ) : ℝ :=
  (1-d)*(1-s-(s*c*d-((1-c)*(c*d)-s)*(1-d))/(d*(c*d-s)))

private theorem areaUpper_eq {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c*d-s ≠ 0) :
    (1-d)*(endpointWidth c d-s) = areaUpper c d := by
  have hgap : rightGap c d = ((1-c)*(c*d)-s)/(c*d) := by
    unfold rightGap
    field_simp [hc,hd]
  have hheight : rightHeight c d = (c*d-s)/c := by
    unfold rightHeight
    field_simp [hc]
  unfold endpointWidth areaUpper
  rw [hgap,hheight]
  field_simp [hc,hd,hcd]
  ring

private theorem areaUpper_mul {c d : ℝ} (hd : d ≠ 0) (hcd : c*d-s ≠ 0) :
    areaUpper c d*(c*d-s) =
      (1-d)*((1-s)*(c*d-s)-(s*c*d-((1-c)*(c*d)-s)*(1-d))/d) := by
  have cancel (z w : ℝ) (hz : z ≠ 0) :
      (1-d)*(1-s-w/(d*z))*z = (1-d)*((1-s)*z-w/d) := by
    field_simp [hd,hz]
  exact cancel _ _ hcd

theorem SideBox.c_pos {h c d f : ℝ} (hb : SideBox h c d f) : 0 < c :=
  (by norm_num : 0 < ρ).trans_le hb.c_low

theorem SideBox.d_pos {h c d f : ℝ} (hb : SideBox h c d f) : 0 < d :=
  (by norm_num : 0 < δ).trans_le hb.d_low

theorem SideBox.d_range {h c d f : ℝ} (hb : SideBox h c d f) :
    437/1000 ≤ d ∧ d ≤ 693/1000 :=
  ⟨(by norm_num : (437/1000 : ℝ) ≤ δ).trans hb.d_low,
    hb.d_high.trans (by norm_num)⟩

theorem SideBox.cd_gt {h c d f : ℝ} (hb : SideBox h c d f) : 2*s < c*d := by
  have h := mul_le_mul hb.c_low hb.d_range.1 (by norm_num : (0 : ℝ) ≤ 437/1000) hb.c_pos.le
  linarith only [h]

theorem SideBox.height_pos {h c d f : ℝ} (hb : SideBox h c d f) : 0 < rightHeight c d := by
  unfold rightHeight
  apply sub_pos.mpr
  apply (div_lt_iff₀ hb.c_pos).2
  rw [mul_comm]
  linarith only [hb.cd_gt]

theorem SideBox.gap_upper {h c d f : ℝ} (hb : SideBox h c d f) :
    rightGap c d < 147/1000 := by
  have hu := mul_le_mul hb.c_high hb.d_range.2 hb.d_pos.le (by norm_num : 0 ≤ a)
  have hd : (159/1000 : ℝ) < s/(c*d) := by
    apply (lt_div_iff₀ (mul_pos hb.c_pos hb.d_pos)).2
    linarith only [hu]
  unfold rightGap
  linarith only [hd,hb.c_low]

theorem SideBox.endpointWidth_lt_one {h c d f : ℝ} (hb : SideBox h c d f) :
    endpointWidth c d < 1 := by
  have e : rightGap c d*(1-d) < s := by
    have h₀ : 0 ≤ 1-d := by linarith only [hb.d_range.2]
    have h₁ : (147/1000 : ℝ)*(1-d) ≤ (147/1000)*(563/1000) := by
      linarith only [hb.d_range.1]
    nlinarith only [mul_le_mul_of_nonneg_right hb.gap_upper.le h₀,h₁]
  unfold endpointWidth
  linarith only [div_pos (sub_pos.mpr e) hb.height_pos]

private theorem areaUpper_compare {h c d f : ℝ} (hb : SideBox h c d f) :
    areaUpper c d ≤ areaUpper ρ d := by
  have hp : 0 < ρ*d-s := by
    linarith only [hb.d_range.1]
  have hcd : 0 < c*d-s := by linarith only [hb.cd_gt]
  have h := mul_le_mul_of_nonneg_right hb.c_low hp.le
  have h₂ : ρ*(ρ*(437/1000)-2*s) ≤ c*ρ*d-s*(c+ρ) := by
    have hh := mul_le_mul_of_nonneg_left hb.d_range.1 (show 0 ≤ ρ*ρ by norm_num)
    nlinarith only [h,hh]
  have hn : (1-d)*(c*ρ*d-s*(c+ρ)) ≥ s^2 := by
    have hc : 0 ≤ c*ρ*d-s*(c+ρ) := by linarith only [h₂]
    have hd : (307/1000 : ℝ) ≤ 1-d := by linarith only [hb.d_range.2]
    have h := mul_le_mul hd h₂ (by norm_num : (0:ℝ) ≤ ρ*(ρ*(437/1000)-2*s)) (by linarith only [hd])
    linarith only [h]
  have e : (areaUpper c d-areaUpper ρ d)*(c*d-s)*(ρ*d-s) =
      (c-ρ)*(1-d)*(s^2-(1-d)*(c*ρ*d-s*(c+ρ))) := by
    calc
      _ = (areaUpper c d*(c*d-s))*(ρ*d-s)-(areaUpper ρ d*(ρ*d-s))*(c*d-s) := by ring
      _ = _ := by
        rw [areaUpper_mul hb.d_pos.ne' hcd.ne',areaUpper_mul hb.d_pos.ne' hp.ne']
        field_simp [hb.d_pos.ne']
        ring
  have hgt : 0 < (c*d-s)*(ρ*d-s) := mul_pos hcd hp
  have hsub : (areaUpper c d-areaUpper ρ d)*((c*d-s)*(ρ*d-s)) ≤ 0 := by
    rw [← mul_assoc,e]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hb.c_low)
      (by linarith only [hb.d_range.2])) (sub_nonpos.mpr hn)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hsub hgt)

private theorem cubic_pos {d : ℝ} (hd : 437/1000 ≤ d) (hd' : d ≤ 693/1000) :
    0 < (417094*d^3-2455*d^2-284067*d+93000)/1000000 := by
  let t := (d-437/1000)/(32/125)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd) (by norm_num)
  have ht' : 0 ≤ 1-t := by dsimp [t]; linarith only [hd']
  let b0 := (1-t)^4
  let b1 := 4*t*(1-t)^3
  let b2 := 6*t^2*(1-t)^2
  let b3 := 4*t^3*(1-t)
  let b4 := t^4
  have e : (417094*d^3-2455*d^2-284067*d+93000)/1000000 =
      (4802739945873*b0+266106562641*b1+4648189333265*b2+20573116806609*b3+50665017531537*b4)/
        1500000000000000 := by
    dsimp [b0,b1,b2,b3,b4,t]
    ring
  have sum : b0+b1+b2+b3+b4 = 1 := by dsimp [b0,b1,b2,b3,b4]; ring
  have g0 : 0 ≤ b0 := by dsimp [b0]; positivity
  have g2 : 0 ≤ b2 := by dsimp [b2]; positivity
  have g3 : 0 ≤ b3 := by dsimp [b3]; positivity
  have g4 : 0 ≤ b4 := by dsimp [b4]; positivity
  linarith only [e,sum,g0,g2,g3,g4]

theorem SideBox.endpoint_area_lt {h c d f : ℝ} (hb : SideBox h c d f) :
    (1-d)*(endpointWidth c d-f) < 4*s := by
  have hp : 0 < ρ*d-s := by linarith only [hb.d_range.1]
  have e : (4*s-areaUpper ρ d)*d*(ρ*d-s) =
      (417094*d^3-2455*d^2-284067*d+93000)/1000000 := by
    calc
      _ = (4*s*(ρ*d-s)-areaUpper ρ d*(ρ*d-s))*d := by ring
      _ = _ := by
        rw [areaUpper_mul hb.d_pos.ne' hp.ne']
        field_simp [hb.d_pos.ne']
        ring
  have hh := cubic_pos hb.d_range.1 hb.d_range.2
  rw [← e,mul_assoc] at hh
  have hl : areaUpper ρ d < 4*s := sub_pos.mp (pos_of_mul_pos_left hh (mul_nonneg hb.d_pos.le hp.le))
  have hArea : (1-d)*(endpointWidth c d-f) ≤ areaUpper c d := by
    rw [← areaUpper_eq hb.c_pos.ne' hb.d_pos.ne' (by linarith only [hb.cd_gt])]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hb.f_low _) (by linarith only [hb.d_range.2])
  exact (hArea.trans (areaUpper_compare hb)).trans_lt hl

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
