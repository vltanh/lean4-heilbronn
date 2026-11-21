module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RightTriangle

/-! The width of the two bottom contacts next to the right cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

local notation "s" => (93/1000 : ℝ)

theorem Setting.right_contact_span {a h b c e f : ℝ} {X : Fin 4 → Point}
    (S : Setting a h b c e f X) : (13/100 : ℝ) < c-b := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,heh,_,hfc⟩ := S.anchors
  let J := c-b
  let p := 1-c
  let m : ℝ := 907/1000
  have hJ : 0 < J := sub_pos.mpr hbc
  have hp : 0 < p := sub_pos.mpr hc
  have hJ₀ : s ≤ J := by
    nlinarith only [S.ear_bounds.abc,mul_le_mul_of_nonneg_right (hah.trans hh).le hJ.le]
  have hb' : b ≤ m-p := by dsimp [m,p,J] at *; linarith only [hJ₀]
  have hm : 0 < m-p := hb.trans_le hb'
  have hquad : (11/5 : ℝ) ≤ p/(m-p)+(1-p)/p := by
    apply (mul_le_mul_iff_left₀ (mul_pos hm hp)).mp
    have h := show (p/(m-p)+(1-p)/p)*((m-p)*p) = p^2+(1-p)*(m-p) by
      field_simp [hp.ne',hm.ne']
    rw [h]
    dsimp [m]
    nlinarith only [sq_nonneg (p-813/1750)]
  have hinv := div_le_div_of_nonneg_left hp.le hb hb'
  have hK : (11/5 : ℝ) ≤ p/b+c/p := by
    have he : 1-p = c := by dsimp [p]; ring
    rw [he] at hquad
    linarith only [hquad,hinv]
  have hA : s/J ≤ a := (div_le_iff₀ hJ).2 (by simpa only [mul_comm] using S.ear_bounds.abc)
  have hS : s/J ≤ (X 3).2 := (div_le_iff₀ hJ).2 (by simpa only [mul_comm] using S.ear_bounds.bcs)
  have hH : s/b ≤ h-a := (div_le_iff₀ hb).2 (by simpa only [mul_comm] using S.ear_bounds.abh)
  have hE : s/p ≤ e-(X 3).2 :=
    (div_le_iff₀ hp).2 (by simpa only [mul_comm] using S.right_vertical_cost)
  have hF : p*h+c*e ≤ 1-s := by
    dsimp [p]
    nlinarith only [S.ear_bounds.efh,mul_nonneg (sub_nonneg.mpr hfc) (sub_nonneg.mpr heh)]
  have hc₀ := (hb.trans hbc).le
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hA hp.le) (mul_le_mul_of_nonneg_left hS hc₀)
  have hsum' := add_le_add (mul_le_mul_of_nonneg_left hH hp.le) (mul_le_mul_of_nonneg_left hE hc₀)
  have heq : (p+c)*(s/J)+s*(p/b+c/p) = p*(s/J)+c*(s/J)+p*(s/b)+c*(s/p) := by ring
  have hpc : p+c = 1 := by dsimp [p]; ring
  rw [hpc,one_mul] at heq
  have hbound : s/J+s*(p/b+c/p) ≤ 1-s := by linarith only [hsum,hsum',hF,heq]
  by_contra! hn
  have hD : (93/130 : ℝ) ≤ s/J := (le_div_iff₀ hJ).2 (by linarith only [hn])
  linarith only [hD,hK,hbound]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
