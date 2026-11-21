module

public import Heilbronn.Ten.SixBoundary.CoordinateBounds

/-! The common upper bound on the actual outer side-cap triangle. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePair

local notation "s" => (93/1000 : ℝ)

private def outerCubic (x : ℝ) : ℝ :=
  (341/1000)*x*(x-s)-(x-x^2-s)*((907/1000)*x-s)

private theorem bernstein_pos {t b₀ b₁ b₂ b₃ : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (h₀ : 0 < b₀) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (h₃ : 0 < b₃) :
    0 < b₀*(1-t)^3+3*b₁*t*(1-t)^2+3*b₂*t^2*(1-t)+b₃*t^3 := by
  rcases lt_or_eq_of_le ht₁ with h | rfl
  · have hpos := mul_pos h₀ (pow_pos (sub_pos.mpr h) 3)
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpos (by positivity))
        (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg t)) (sub_nonneg.mpr ht₁)))
      (by positivity)
  · norm_num
    exact h₃

private theorem outer_cubic_pos {x : ℝ} (hx : 1/10 ≤ x) (hx₁ : x ≤ 1) :
    0 < outerCubic x := by
  by_cases hi : x ≤ 3/10
  · let t := 5*x-1/2
    have h₀ : 0 ≤ t := by dsimp [t]; linarith only [hx]
    have h₁ : t ≤ 1 := by dsimp [t]; linarith only [hi]
    have he : x = 1/10+t/5 := by dsimp [t]; ring
    rw [he]
    convert bernstein_pos h₀ h₁
      (by norm_num : (0:ℝ)<1159/5000000) (by norm_num : (0:ℝ)≤1781/600000)
      (by norm_num : (0:ℝ)≤2731/5000000) (by norm_num : (0:ℝ)<1107/5000000) using 1
    unfold outerCubic
    ring
  by_cases hj : x ≤ 2/5
  · let t := 10*x-3
    have h₀ : 0 ≤ t := by dsimp [t]; linarith only [not_le.mp hi]
    have h₁ : t ≤ 1 := by dsimp [t]; linarith only [hj]
    have he : x = 3/10+t/10 := by dsimp [t]; ring
    rw [he]
    convert bernstein_pos h₀ h₁
      (by norm_num : (0:ℝ)<1107/5000000) (by norm_num : (0:ℝ)≤59/1000000)
      (by norm_num : (0:ℝ)≤3157/7500000) (by norm_num : (0:ℝ)<11071/5000000) using 1
    unfold outerCubic
    ring
  · let t := (5*x-2)/3
    have h₀ : 0 ≤ t := by dsimp [t]; linarith only [not_le.mp hj]
    have h₁ : t ≤ 1 := by dsimp [t]; linarith only [hx₁]
    have he : x = 2/5+3*t/5 := by dsimp [t]; ring
    rw [he]
    convert bernstein_pos h₀ h₁
      (by norm_num : (0:ℝ)<11071/5000000) (by norm_num : (0:ℝ)≤64869/5000000)
      (by norm_num : (0:ℝ)≤376307/5000000) (by norm_num : (0:ℝ)<384989/1000000) using 1
    unfold outerCubic
    ring

variable {a h b c e f : ℝ} {X : Fin 4 → Point} {R : Point}
local notation "U" => sarea (1,e) (c,0) R

/-- The outer triangle has doubled area below 341/1000 with or without a top-cap point. -/
theorem outer_triangle_ceiling (hA : NAnchors a h b c e f)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hE : e ≤ 907/1000) (hU : 3*s ≤ U)
    (houter : U ≤ (1-c)*(e-R.2)) (hbottom : s ≤ (c-b)*R.2) :
    U < 341/1000 := by
  obtain ⟨ha,hB⟩ := lower_ear_bounds hA hm
  obtain ⟨_,_,hh,hb,hbc,hc,_,_,_,_⟩ := hA
  let x := c-b
  have hx : 0 < x := sub_pos.mpr hbc
  have hc₀ := hb.trans hbc
  have hxc : x^2 ≤ (x-s)*c := by
    dsimp [x]
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr ha),
      mul_nonneg hx.le (sub_nonneg.mpr hB),
      mul_nonneg (mul_nonneg hb.le hx.le) (sub_nonneg.mpr hh.le)]
  have hx' : 0 < x-s :=
    pos_of_mul_pos_left ((sq_pos_of_pos hx).trans_le hxc) hc₀.le
  have hu₀ : 0 < U := (by norm_num : 0 < 3*s).trans_le hU
  have hepos : 0 ≤ (907/1000:ℝ)-e := sub_nonneg.mpr hE
  have hu : x*U ≤ (1-c)*((907/1000)*x-s) := by
    have h := mul_le_mul_of_nonneg_left houter hx.le
    have ht := mul_le_mul_of_nonneg_left hbottom (sub_nonneg.mpr hc.le)
    dsimp [x] at h ht ⊢
    nlinarith only [h,ht,mul_nonneg
      (mul_nonneg (sub_pos.mpr hc).le hx.le) hepos]
  have hhpos : 0 < (907/1000)*x-s :=
    pos_of_mul_pos_right ((mul_pos hx hu₀).trans_le hu) (sub_pos.mpr hc).le
  have hr := outer_cubic_pos (show (1/10:ℝ) ≤ x by linarith only [hhpos])
    (show x ≤ 1 by dsimp [x]; linarith only [hc,hb])
  have hm : (x-s)*(1-c) ≤ x-x^2-s := by nlinarith only [hxc]
  have htotal : U*(x*(x-s)) ≤ (x-x^2-s)*((907/1000)*x-s) := by
    calc
      U*(x*(x-s)) = (x*U)*(x-s) := by ring
      _ ≤ ((1-c)*((907/1000)*x-s))*(x-s) := mul_le_mul_of_nonneg_right hu hx'.le
      _ = ((x-s)*(1-c))*((907/1000)*x-s) := by ring
      _ ≤ (x-x^2-s)*((907/1000)*x-s) := mul_le_mul_of_nonneg_right hm hhpos.le
  unfold outerCubic at hr
  exact lt_of_mul_lt_mul_right (by nlinarith only [htotal,hr]) (mul_nonneg hx.le hx'.le)

end Heilbronn.Ten.SixBoundary.SidePair
