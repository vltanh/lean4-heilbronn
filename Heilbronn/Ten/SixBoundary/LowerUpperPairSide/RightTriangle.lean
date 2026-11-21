module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Ears

/-! The right point's horizontal bound and the ceiling for the triangle ACS. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Setting.right_vertical_cost (S : Setting a h b c e f X) :
    s ≤ (1-c)*(e-(X 3).2) := by
  obtain ⟨ha,_,_,_,_,_,hae,_,_,_⟩ := S.anchors
  nlinarith only [S.ear_bounds.cse,
    mul_nonneg (ha.trans_le hae).le (sub_nonneg.mpr (S.free_open 3).2.1.le)]

theorem Setting.right_abscissa (S : Setting a h b c e f X) : (71/100 : ℝ) < (X 3).1 := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  let T := S.ear_bounds
  let J := c-b
  have hJ : 0 < J := sub_pos.mpr hbc
  have he := ha.trans_le hae
  have hcα : 0 < c-α := sub_pos.mpr (T.b_floor.trans hbc)
  have hk : s/J ≤ (X 3).2 := (div_le_iff₀ hJ).2 (by simpa only [mul_comm] using T.bcs)
  have hA : s+s/J*(1-c) ≤ e*((X 3).1-c) := by
    nlinarith only [T.cse,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hc.le)]
  have heJ : s*(1-b) ≤ e*J*((X 3).1-c) := by
    have hm := mul_le_mul_of_nonneg_right hA hJ.le
    have hcancel : (s+s/J*(1-c))*J = s*(1-b) := by
      dsimp [J] at hJ ⊢
      field_simp
      ring
    rw [hcancel] at hm
    nlinarith only [hm]
  have hpos : 0 < (X 3).1-c := by
    have hB1 : 0 < 1-b := sub_pos.mpr (hbc.trans hc)
    exact pos_of_mul_pos_right ((mul_pos (by norm_num : 0 < s) hB1).trans_le heJ)
      (mul_nonneg he.le hJ.le)
  have hα : (1-α)*J ≤ (1-b)*(c-α) := by
    dsimp [J]
    nlinarith only [mul_nonneg (sub_nonneg.mpr T.b_floor.le) (sub_nonneg.mpr hc.le)]
  have hM : s*(1-α)*J ≤ (1-s)*J*((X 3).1-c)*(c-α) := by
    have he' := mul_le_mul_of_nonneg_right T.e_upper
      (mul_nonneg (mul_nonneg hJ.le hpos.le) hcα.le)
    have h₁ := mul_le_mul_of_nonneg_left hα (by norm_num : 0 ≤ s)
    have h₂ := mul_le_mul_of_nonneg_right heJ hcα.le
    calc
      s*(1-α)*J ≤ (s*(1-b))*(c-α) := by linarith only [h₁]
      _ ≤ (e*J*((X 3).1-c))*(c-α) := h₂
      _ ≤ (1-s)*J*((X 3).1-c)*(c-α) := by linarith only [he']
  have hP : s*(1-α) ≤ (1-s)*((X 3).1-c)*(c-α) := by
    apply (mul_le_mul_iff_right₀ hJ).mp
    linarith only [hM]
  by_contra! hn
  have hB := mul_le_mul_of_nonneg_right hn hcα.le
  nlinarith only [hP,hB,sq_nonneg ((c-α)-(71/100-α)/2)]

private theorem reciprocal_spread {b p w : ℝ} (hb : 0 < b) (hp : 0 < p) (hw : 0 < w)
    (hw₂ : b+p ≤ w^2) : 1/(b+p)+2/w-1 ≤ p/b+(1-p)/p := by
  let t := b+p
  have ht : 0 < t := add_pos hb hp
  have h₁ : t/w ≤ w := (div_le_iff₀ hw).2 (by simpa [t,pow_two] using hw₂)
  have h₂ : t/w*w = t := div_mul_cancel₀ t hw.ne'
  have h₃ : (t/w)^2 ≤ t := by
    have := mul_le_mul_of_nonneg_left h₁ (div_nonneg ht.le hw.le)
    nlinarith only [this,h₂]
  have hC : (2*t/w)*(b*p) ≤ t*p^2+b^2 := by
    have hq := mul_le_mul_of_nonneg_right h₃ (sq_nonneg p)
    rw [show 2*t/w = 2*(t/w) by ring]
    nlinarith only [hq,sq_nonneg (b-(t/w)*p)]
  have hX : 2*t/w ≤ t*p/b+b/p := by
    apply (mul_le_mul_iff_left₀ (mul_pos hb hp)).mp
    calc
      _ ≤ _ := hC
      _ = (t*p/b+b/p)*(b*p) := by field_simp
  have hL : t*(1/t+2/w-1) = 1+2*t/w-t := by field_simp
  have hR : t*(p/b+(1-p)/p) = 1-t+(t*p/b+b/p) := by
    dsimp [t]
    field_simp
    ring
  change 1/t+2/w-1 ≤ p/b+(1-p)/p
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [hL,hR]
  linarith only [hX]

/-- The actual triangle formed by the lower left contact, lower right contact and right point. -/
theorem Setting.acs_ceiling (S : Setting a h b c e f X) :
    sarea (0,a) (c,0) (X 3) < 347/500 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  let T := S.ear_bounds
  let J := c-b
  let p := 1-c
  let K := p/b+c/p
  have hJ : 0 < J := sub_pos.mpr hbc
  have hp : 0 < p := sub_pos.mpr hc
  have hc₀ := hb.trans hbc
  have hJ₀ : s ≤ J := by
    have hu := mul_le_mul_of_nonneg_right (hah.trans hh).le hJ.le
    nlinarith only [T.abc,hu]
  have ha₀ : s/J ≤ a := (div_le_iff₀ hJ).2 (by simpa only [mul_comm] using T.abc)
  have hk₀ : s/J ≤ (X 3).2 := (div_le_iff₀ hJ).2 (by simpa only [mul_comm] using T.bcs)
  have hh₀ : s/b ≤ h-a := (div_le_iff₀ hb).2 (by simpa only [mul_comm] using T.abh)
  have he₀ : s/p ≤ e-(X 3).2 :=
    (div_le_iff₀ hp).2 (by simpa only [mul_comm] using S.right_vertical_cost)
  have hF : p*h+c*e ≤ 1-s := by
    dsimp [p]
    nlinarith only [T.efh,mul_nonneg (sub_nonneg.mpr hfc) (sub_nonneg.mpr heh)]
  have hEq : s*K = p*(s/b)+c*(s/p) := by dsimp [K]; ring
  have hArea : p*a+c*(X 3).2+s*K ≤ 1-s := by
    rw [hEq]
    nlinarith only [hF,mul_le_mul_of_nonneg_left hh₀ hp.le,mul_le_mul_of_nonneg_left he₀ hc₀.le]
  have hBound : s/J+s*K ≤ 1-s := by
    have hpa := mul_le_mul_of_nonneg_left ha₀ hp.le
    have hck := mul_le_mul_of_nonneg_left hk₀ hc₀.le
    dsimp [p] at hpa hArea
    nlinarith only [hArea,hpa,hck]
  have ht : b+p = 1-J := by dsimp [p,J]; ring
  have hRecip {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (htU : 1-J ≤ u) (huw : u ≤ w^2) :
      1/u+2/w-1 ≤ K := by
    have hl := reciprocal_spread hb hp hw (ht ▸ htU.trans huw)
    rw [ht] at hl
    have ht₀ : 0 < 1-J := by rw [← ht]; exact add_pos hb hp
    have hInv : 1/u ≤ 1/(1-J) := one_div_le_one_div_of_le ht₀ htU
    have hK : p/b+(1-p)/p = K := by dsimp [K,p]; ring
    rw [hK] at hl
    linarith only [hl,hInv]
  have hK₁ : (11/5 : ℝ) < K := by
    have h₁ := hRecip (u := 907/1000) (w := 953/1000) (by norm_num) (by norm_num)
      (by linarith only [hJ₀]) (by norm_num)
    linarith only [h₁]
  have hJ₁ : (13/100 : ℝ) < J := by
    by_contra! hn
    have hD : (93/130 : ℝ) ≤ s/J := (le_div_iff₀ hJ).2 (by linarith only [hn])
    linarith only [hD,hK₁,hBound]
  have hK₂ : (71/31 : ℝ) < K := by
    have h₂ := hRecip (u := 87/100) (w := 933/1000) (by norm_num) (by norm_num)
      (by linarith only [hJ₁]) (by norm_num)
    linarith only [h₂]
  have hfinal : sarea (0,a) (c,0) (X 3) ≤ p*a+c*(X 3).2 := by
    unfold sarea
    dsimp [p]
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr (S.free_open 3).2.1.le)]
  linarith only [hfinal,hArea,hK₂]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
