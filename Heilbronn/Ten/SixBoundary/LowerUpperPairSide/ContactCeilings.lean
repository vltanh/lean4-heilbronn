module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaGeometry

/-! Triangle and quadrilateral ceilings from the contact order and coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open IntervalCertificate

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "j" => Prod.fst (X 3)
local notation "k" => Prod.snd (X 3)
local notation "s" => (93/1000 : ℝ)

theorem Setting.contact_caps (S : Setting a h b c e f X) :
    sarea (W 0) (W 1) (W 4) ≤ f ∧ sarea (W 0) (W 1) (W 3) ≤ e ∧
    sarea (W 0) (W 3) (W 4) ≤ 1-a ∧ sarea (W 1) (W 3) (W 4) ≤ 1-b ∧
    sarea (W 3) (W 4) (W 5) ≤ 1-e ∧ sarea (W 2) (W 3) (W 4) ≤ 1-f := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have haU := (hae.trans heh).trans hh.le
  have hfU := hfc.trans hc.le
  norm_num [pointAt,cloud,sarea]
  exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr haU) (sub_nonneg.mpr hbf)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr (hbc.le.trans hc.le)) (sub_nonneg.mpr hae)],
    by nlinarith only [mul_nonneg (hb.le.trans hbf) (sub_nonneg.mpr hae)],
    by nlinarith only [mul_nonneg (ha.le.trans hae) (sub_nonneg.mpr hbf)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hfU) (sub_nonneg.mpr heh)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr (heh.trans hh.le)) (sub_nonneg.mpr hfc)]⟩

theorem Setting.right_gap_caps (S : Setting a h b c e f X) {cL eU : ℝ}
    (hcL : cL ≤ c) (heU : e ≤ eU) : s/(1-cL) ≤ h-k ∧ s/eU ≤ j-f := by
  obtain ⟨ha,_,_,_,_,hc,hae,heh,_,hfc⟩ := S.anchors
  have he := ha.trans_le hae
  have hx := (S.free_open 3).2.1
  have hy := (S.free_open 3).2.2.1
  have heK : s ≤ (1-c)*(e-k) := by
    nlinarith only [S.ear_bounds.cse, mul_nonneg he.le (sub_nonneg.mpr hx.le)]
  have hjC : s ≤ e*(j-c) := by
    nlinarith only [S.ear_bounds.cse, mul_nonneg (sub_nonneg.mpr hc.le) hy.le]
  have hk : 0 ≤ e-k := (pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le heK)
    (sub_nonneg.mpr hc.le)).le
  have hj : 0 ≤ j-c := (pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hjC) he.le).le
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left hcL 1) hk
    have h₂ := (div_le_iff₀ (sub_pos.mpr (hcL.trans_lt hc))).mpr (by linarith only [heK,h₁] : s ≤ (e-k)*(1-cL))
    exact h₂.trans (sub_le_sub_right heh k)
  · have h₁ := mul_le_mul_of_nonneg_right heU hj
    have h₂ := (div_le_iff₀ (he.trans_le heU)).mpr (by linarith only [hjC,h₁] : s ≤ (j-c)*eU)
    exact h₂.trans (sub_le_sub_left hfc j)

theorem Setting.contact_quad_caps (S : Setting a h b c e f X) {B : Box}
    (hb : B.Holds (physical a h b c e f X)) :
    sarea (W 0) (W 1) (W 3)+sarea (W 0) (W 3) (W 4) ≤
      1-max 0 (B.lower 3-B.upper 0 : ℚ)*max 0 (B.lower 4-B.upper 1 : ℚ) ∧
    sarea (W 2) (W 9) (W 4)+sarea (W 2) (W 4) (W 5) ≤
      B.upper 12-max 0 (B.lower 2-B.upper 4 : ℚ)*
        max (max 0 (B.lower 5-B.upper 13 : ℚ) : ℚ) (93/1000/(1-B.lower 2)) ∧
    sarea (W 9) (W 3) (W 4)+sarea (W 9) (W 4) (W 5) ≤
      1-B.lower 13-max (max 0 (B.lower 12-B.upper 4 : ℚ) : ℚ) (93/1000/B.upper 3)*
        max 0 (B.lower 5-B.upper 3 : ℚ) := by
  obtain ⟨ha,_,_,_,_,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hb0 := (hb 0).2
  have hb1 := (hb 1).2
  obtain ⟨hb2,_⟩ := hb 2
  obtain ⟨hb3,hb3'⟩ := hb 3
  obtain ⟨hb4,hb4'⟩ := hb 4
  obtain ⟨hb5,_⟩ := hb 5
  obtain ⟨hb12,hb12'⟩ := hb 12
  obtain ⟨hb13,hb13'⟩ := hb 13
  simp only [physical] at hb0 hb1 hb2 hb3 hb3' hb4 hb4' hb5 hb12 hb12' hb13 hb13'
  obtain ⟨hk,hj⟩ := S.right_gap_caps hb2 hb3'
  have gap (lo hi : ℚ) {x y : ℝ} (hx : (lo : ℝ) ≤ x) (hy : y ≤ (hi : ℝ)) (hxy : y ≤ x) :
      ((max 0 (lo-hi) : ℚ) : ℝ) ≤ x-y := by
    rw [Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
    exact max_le (sub_nonneg.mpr hxy) (by linarith only [hx,hy])
  have hg1 := gap _ _ hb3 hb0 hae
  have hg2 := gap _ _ hb4 hb1 hbf
  have hg3 := gap _ _ hb2 hb4' hfc
  have hk₀ : 0 ≤ s/(1-(B.lower 2 : ℝ)) :=
    div_nonneg (by norm_num) (sub_nonneg.mpr (hb2.trans hc.le))
  have hj₀ : 0 ≤ s/(B.upper 3 : ℝ) := div_nonneg (by norm_num) ((ha.trans_le hae).le.trans hb3')
  have hg4 := gap _ _ hb5 hb13' (sub_nonneg.mp (hk₀.trans hk))
  have hg5 := gap _ _ hb12 hb4' (sub_nonneg.mp (hj₀.trans hj))
  have hg6 := gap _ _ hb5 hb3' heh
  have hk' : ((max (max 0 (B.lower 5-B.upper 13 : ℚ)) (93/1000/(1-B.lower 2))) : ℝ) ≤ h-k := by
    push_cast
    exact max_le (by simpa only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub] using hg4) hk
  have hj' : ((max (max 0 (B.lower 12-B.upper 4 : ℚ)) (93/1000/B.upper 3)) : ℝ) ≤ j-f := by
    push_cast
    exact max_le (by simpa only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub] using hg5) hj
  constructor
  · have hp := mul_le_mul hg1 hg2 (by positivity) (sub_nonneg.mpr hae)
    push_cast at hp
    norm_num [pointAt,cloud,sarea]
    nlinarith only [hp]
  constructor
  · have hp := mul_le_mul hg3 hk' (by positivity) (sub_nonneg.mpr hfc)
    push_cast at hp
    norm_num [pointAt,cloud,sarea]
    nlinarith only [hp,hb12']
  · have hp := mul_le_mul hj' hg6 (by positivity) (hj₀.trans hj)
    push_cast at hp
    norm_num [pointAt,cloud,sarea]
    nlinarith only [hp,hb13]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
