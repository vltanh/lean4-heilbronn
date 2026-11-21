module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! One outward refinement of the six right-cap contact coordinates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

theorem refine_height {eL fU cap e f h : ℝ} (heL : eL ≤ e) (heh : e ≤ h)
    (hf : 0 ≤ f) (hfU : f ≤ fU) (hf1 : fU < 1)
    (hcap : cap ≤ 1-e-(1-f)*(h-e)) : h ≤ eL+(1-eL-cap)/(1-fU) := by
  have hprod := mul_nonneg hf (sub_nonneg.mpr heL)
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_left hfU 1) (sub_nonneg.mpr (heL.trans heh))
  have hbound : h-eL ≤ (1-eL-cap)/(1-fU) := (le_div_iff₀ (sub_pos.mpr hf1)).2 (by
    nlinarith only [hcap,hprod,hm])
  linarith only [hbound]

theorem refine_floor {cost delta upper x : ℝ} (hupper : 0 < upper) (hgap : delta ≤ upper)
    (hx : 0 ≤ x) (hc : cost ≤ delta*x) : cost/upper ≤ x := by
  apply (div_le_iff₀ hupper).2
  nlinarith only [hc,mul_le_mul_of_nonneg_right hgap hx]

theorem refine_contact_upper {eL eU jU kL cost c e j k : ℝ}
    (heL₀ : 0 ≤ eL) (heL : eL ≤ e) (heU : e ≤ eU) (hjU : j ≤ jU) (hj : j ≤ 1)
    (hkL : kL ≤ k) (hc : c ≤ 1) (heK : kL < eU)
    (hcost : cost ≤ e*(j-c)-(1-c)*k) :
    c ≤ 1-(cost+eL*(1-jU))/(eU-kL) := by
  have hA := mul_le_mul_of_nonneg_right heL (sub_nonneg.mpr hj)
  have hB := mul_le_mul_of_nonneg_left (sub_le_sub_left hjU 1) heL₀
  have hC := mul_le_mul_of_nonneg_left (sub_le_sub heU hkL) (sub_nonneg.mpr hc)
  have hm : (cost+eL*(1-jU))/(eU-kL) ≤ 1-c :=
    (div_le_iff₀ (sub_pos.mpr heK)).2 (by nlinarith only [hA,hB,hC,hcost])
  linarith only [hm]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
