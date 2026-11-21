module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! Coordinate sums and endpoint choices for the retained lower point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "P" => X 0

theorem Setting.lower_ear_sum (S : Setting a h b c e f X) :
    a*(c-b)+b*(h-a)+2*s ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hprod := mul_le_mul S.ear_bounds.abc S.ear_bounds.abh (by norm_num : 0 ≤ s)
    (mul_nonneg ha.le (sub_nonneg.mpr hbc.le))
  have hplus : 0 ≤ a*b+(h-a)*(c-b) :=
    add_nonneg (mul_nonneg ha.le hb.le) (mul_nonneg (sub_pos.mpr hah).le (sub_pos.mpr hbc).le)
  have hsquare : (2*s)^2 ≤ (a*b+(h-a)*(c-b))^2 := by
    nlinarith only [hprod,sq_nonneg (a*b-(h-a)*(c-b))]
  nlinarith only [le_of_sq_le_sq hsquare hplus]

theorem upper_sum_of_floors {h c L H M : ℝ} {T : Point}
    (hM : 0 < M) (hcap : h ≤ M) (ccap : c ≤ M) (hT : 0 ≤ T.1 ∧ 0 ≤ T.2)
    (hL : L ≤ h*c) (hH : H ≤ sarea (0,h) (c,0) T) : (L+H)/M ≤ T.1+T.2 := by
  apply (div_le_iff₀ hM).2
  unfold sarea at hH
  nlinarith only [hL,hH,mul_le_mul_of_nonneg_right hcap hT.1,mul_le_mul_of_nonneg_right ccap hT.2]

theorem Setting.lower_clearances (S : Setting a h b c e f X) :
    s ≤ (h-a)*P.1 ∧ s ≤ (c-b)*P.2 ∧ h*P.1+c*P.2 ≤ h*c-s ∧ a*b+s ≤ a*P.1+b*P.2 := by
  obtain ⟨hHA,hAB,hBC,hCH⟩ := S.lower
  have hp := S.area_ge 5 0 6 (by decide) (by decide) (by decide) hHA.le
  have hq := S.area_ge 1 2 6 (by decide) (by decide) (by decide) hBC.le
  have hdiag := S.area_ge 2 5 6 (by decide) (by decide) (by decide) hCH.le
  have hAB' := S.area_ge 0 1 6 (by decide) (by decide) (by decide) hAB.le
  norm_num [cloud,sarea] at hp hq hdiag hAB' ⊢
  exact ⟨by linarith only [hp],by linarith only [hq],by linarith only [hdiag],by linarith only [hAB']⟩

theorem Setting.lower_budget (S : Setting a h b c e f X) {p₀ q₀ ratio : ℝ}
    (hp : p₀ ≤ P.1) (hq : q₀ ≤ P.2) (hratio : 0 ≤ ratio)
    (hla : a ≤ ratio*h) (hlb : b ≤ ratio*c) :
    let G := h*c-s-h*p₀-c*q₀
    let B := a*p₀+b*q₀-a*b-s
    0 ≤ G ∧ 0 ≤ ratio*G+B := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  obtain ⟨_,_,hd,he⟩ := S.lower_clearances
  dsimp only
  refine ⟨?_,?_⟩
  · nlinarith only [hd,mul_le_mul_of_nonneg_left hp (ha.trans hah).le,
      mul_le_mul_of_nonneg_left hq (hb.trans hbc).le]
  · nlinarith only [he,mul_le_mul_of_nonneg_left hd hratio,
      mul_nonneg (sub_nonneg.mpr hla) (sub_nonneg.mpr hp),
      mul_nonneg (sub_nonneg.mpr hlb) (sub_nonneg.mpr hq)]

theorem Setting.lower_budget_endpoints (S : Setting a h b c e f X) {p₀ q₀ : ℝ}
    (hp : p₀ ≤ P.1) (hq : q₀ ≤ P.2) :
    let G := h*c-s-h*p₀-c*q₀
    let B := a*p₀+b*q₀-a*b-s
    0 ≤ a*G+h*B ∨ 0 ≤ b*G+c*B := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  obtain ⟨_,_,hd,he⟩ := S.lower_clearances
  dsimp only
  rcases le_total (b*h) (a*c) with hr | hr
  · exact Or.inl (by nlinarith only [mul_le_mul_of_nonneg_left he (ha.trans hah).le,
      mul_le_mul_of_nonneg_left hd ha.le,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hq)])
  · exact Or.inr (by nlinarith only [mul_le_mul_of_nonneg_left he (hb.trans hbc).le,
      mul_le_mul_of_nonneg_left hd hb.le,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp)])

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
