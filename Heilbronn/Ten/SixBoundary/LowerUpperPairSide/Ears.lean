module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Setting

/-! The lower and right ear budgets for the BIIR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)

private theorem rectangle_cost {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h₁ : s ≤ p*q) (h₂ : s ≤ r*t) : 4*s ≤ (p+r)*(q+t) := by
  have hX := mul_le_mul h₁ h₂ (by norm_num : 0 ≤ s) (mul_nonneg hp hq)
  have hC := add_nonneg (mul_nonneg hp ht) (mul_nonneg hr hq)
  have hg : (2*s)^2 ≤ (p*t+r*q)^2 := by
    nlinarith only [hX,sq_nonneg (p*t-r*q)]
  linarith only [h₁,h₂,le_of_sq_le_sq hg hC]

private theorem offset_lt {x : ℝ} (h : s ≤ x*(1-x)) : α < x := by
  by_contra! hx
  have hb := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-x-α by linarith only [hx])
  nlinarith only [h,hb]

structure EarBounds (a h b c e f : ℝ) (Y : Point) : Prop where
  abc : s ≤ a*(c-b)
  abh : s ≤ b*(h-a)
  bcs : s ≤ (c-b)*Y.2
  cse : s ≤ e*(Y.1-c)-(1-c)*Y.2
  efh : s ≤ 1-e-(1-f)*(h-e)
  lower_box_cost : 4*s ≤ h*c
  right_box_cost : 4*s ≤ e*(Y.1-b)
  a_floor : α < a
  b_floor : α < b
  a_ceiling : a < 1-α
  b_ceiling : b < 1-α
  f_floor : α < f
  e_floor : 4*s/(1-α) ≤ e
  e_upper : e ≤ 1-s
  f_upper : f ≤ 1-s
  c_upper : c ≤ 1-s/(1-s)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => (cloud a h b c e f X)

theorem Setting.ear_bounds (S : Setting a h b c e f X) : EarBounds a h b c e f (X 3) := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have hf1 := hfc.trans_lt hc
  have he1 := heh.trans_lt hh
  have hc0 := hb.trans hbc
  have x0 := S.free_open 3
  have h₁ : s ≤ a*(c-b) := by
    have hp : 0 ≤ sarea (V 0) (V 1) (V 2) := by
      change 0 ≤ sarea (0,a) (b,0) (c,0)
      unfold sarea
      nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hbc.le)]
    have hh := S.area_ge 0 1 2 (by decide) (by decide) (by decide) hp
    simp [cloud,sarea] at hh
    linarith only [hh]
  have h₂ : s ≤ b*(h-a) := by
    have hp : 0 ≤ sarea (V 0) (V 1) (V 5) := by
      change 0 ≤ sarea (0,a) (b,0) (0,h)
      unfold sarea
      simpa using mul_nonneg hb.le (sub_nonneg.mpr hah.le)
    simpa [cloud,sarea] using S.area_ge 0 1 5 (by decide) (by decide) (by decide) hp
  have h₃ : s ≤ (c-b)*(X 3).2 := by
    have hp : 0 ≤ sarea (V 1) (V 2) (V 9) := by
      change 0 ≤ sarea (b,0) (c,0) (X 3)
      simpa [sarea] using mul_nonneg (sub_nonneg.mpr hbc.le) x0.2.2.1.le
    simpa [cloud,sarea] using S.area_ge 1 2 9 (by decide) (by decide) (by decide) hp
  have h₄ : s ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by
    have hp : 0 ≤ sarea (V 2) (V 9) (V 3) := by
      change 0 ≤ sarea (c,0) (X 3) (1,e)
      rw [sarea_cycle (1,e) (c,0) (X 3)]
      exact S.right.1.le
    have h := S.area_ge 2 9 3 (by decide) (by decide) (by decide) hp
    simp [cloud,sarea] at h
    linarith only [h]
  have h₅ : s ≤ 1-e-(1-f)*(h-e) := by
    have hp : 0 ≤ sarea (V 3) (V 4) (V 5) := by
      change 0 ≤ sarea (1,e) (f,1) (0,h)
      unfold sarea
      nlinarith only [hh,mul_nonneg hf.le (sub_nonneg.mpr heh)]
    have h := S.area_ge 3 4 5 (by decide) (by decide) (by decide) hp
    simp [cloud,sarea] at h
    linarith only [h]
  have h₆ : s ≤ (1-c)+e*(c-f) := by
    have hp : 0 ≤ sarea (V 2) (V 3) (V 4) := by
      change 0 ≤ sarea (c,0) (1,e) (f,1)
      unfold sarea
      nlinarith only [hc,mul_nonneg he.le (sub_nonneg.mpr hfc)]
    have h := S.area_ge 2 3 4 (by decide) (by decide) (by decide) hp
    simp [cloud,sarea] at h
    linarith only [h]
  have hBot : 4*s ≤ h*c := by
    have h := rectangle_cost ha.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hah.le) hb.le h₁ (by simpa [mul_comm] using h₂)
    linarith only [h]
  have hj : 0 ≤ (X 3).1-c := by
    have h := SidePairCases.right_costs (by norm_num : 0 < s) S.anchors x0.mem
      (show s ≤ sarea (1,e) (c,0) (X 3) by unfold sarea; linarith only [h₄])
    linarith only [h.1]
  have hk : 0 ≤ e-(X 3).2 := by
    have hp := mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr x0.2.2.2.le)
    have h := SidePairCases.right_costs (by norm_num : 0 < s) S.anchors x0.mem
      (show s ≤ sarea (1,e) (c,0) (X 3) by unfold sarea; linarith only [h₄])
    linarith only [h.2.1]
  have hSide : 4*s ≤ e*((X 3).1-b) := by
    have hm : s ≤ (e-(X 3).2)*((X 3).1-c) := by
      nlinarith only [h₄,mul_nonneg (sub_nonneg.mpr x0.2.1.le) x0.2.2.1.le]
    have h := rectangle_cost x0.2.2.1.le (sub_nonneg.mpr hbc.le) hk hj (by linarith only [h₃]) hm
    linarith only [h]
  have ha₁ : s ≤ a*(1-b) := by
    nlinarith only [h₁,mul_nonneg ha.le (sub_nonneg.mpr hc.le)]
  have hb₁ : s ≤ b*(1-a) := by
    nlinarith only [h₂,mul_nonneg hb.le (sub_nonneg.mpr hh.le)]
  have ha₂ : s ≤ a*(1-a) := by
    have h₁' := mul_le_mul_of_nonneg_right ha₁ (sub_nonneg.mpr (hah.trans hh).le)
    have h₂' := mul_le_mul_of_nonneg_left hb₁ ha.le
    linarith only [h₁',h₂']
  have hb₂ : s ≤ b*(1-b) := by
    have h₁' := mul_le_mul_of_nonneg_left ha₁ hb.le
    have h₂' := mul_le_mul_of_nonneg_right hb₁ (sub_nonneg.mpr (hbc.trans hc).le)
    linarith only [h₁',h₂']
  have hbA := offset_lt hb₂
  have hE : 4*s/(1-α) ≤ e := by
    apply (div_le_iff₀ (by norm_num : 0 < 1-α)).2
    have h := hSide.trans (mul_le_mul_of_nonneg_left (show (X 3).1-b ≤ 1-α by linarith only [x0.2.1,hbA]) he.le)
    linarith only [h]
  have heU : e ≤ 1-s := by
    nlinarith only [h₅,mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr heh)]
  have hfU : f ≤ 1-s := by
    nlinarith only [h₆,mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hfc)]
  have hcU : c ≤ 1-s/(1-s) := by
    have h := h₄.trans (show e*((X 3).1-c)-(1-c)*(X 3).2 ≤ (1-s)*(1-c) by
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr x0.2.1.le),
        mul_nonneg (sub_nonneg.mpr hc.le) x0.2.2.1.le,
        mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr heU)])
    norm_num at h ⊢
    linarith only [h]
  have haU : a < 1-α := by
    have h := offset_lt (x := 1-a) (by linarith only [ha₂])
    linarith only [h]
  have hbU : b < 1-α := by
    have h := offset_lt (x := 1-b) (by linarith only [hb₂])
    linarith only [h]
  exact ⟨h₁,h₂,h₃,h₄,h₅,hBot,hSide,offset_lt ha₂,hbA,haU,hbU,hbA.trans_le hbf,hE,heU,hfU,hcU⟩

end
end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
