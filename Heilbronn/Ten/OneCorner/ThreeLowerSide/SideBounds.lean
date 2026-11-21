module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
public import Heilbronn.Ten.OneCorner.Pentagon.Box
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation

/-! The side-cap coordinate bounds used by the three-lower cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon Cert Expr
open Nine.SixBoundary (transpose)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (823/1000 : ℝ)

structure RightBounds (h c d : ℝ) (R : Point) : Prop where
  x_drop : s ≤ R.1-c
  y_drop : s ≤ d-R.2
  d_lower : 4*s ≤ d
  support : s ≤ d*c*(1-c)
  c_max : c < 177/200
  h_min : 929/1000 < h
  d_min : 319/500 < d
  y_max : R.2 < 191/500

theorem right_bounds {h c d : ℝ} {R : Point}
    (d₀ : 0 < d) (hc : c < 1) (hhc : ρ < h*c) (hcρ : ρ < c) (hd₁ : d ≤ 1-s)
    (hS : R ∈ unitSquare) (hCD : s ≤ d*(R.1-c)-(1-c)*R.2) (hCR : s ≤ c*R.2) :
    RightBounds h c d R := by
  have c₀ : 0 < c := (by norm_num : 0 < ρ).trans hcρ
  have c₁ := sub_pos.mpr hc
  have hproj : s ≤ (1-c)*(d-R.2) := by
    nlinarith only [hCD,mul_nonneg d₀.le (sub_nonneg.mpr hS.2.1)]
  have xproj : s ≤ d*(R.1-c) := by
    nlinarith only [hCD,mul_nonneg c₁.le hS.2.2.1]
  have hx₀ := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans xproj) d₀
  have hy₀ := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hproj) c₁
  have hs : s ≤ d*c*(1-c) := by
    have h := mul_le_mul_of_nonneg_left hCD c₀.le
    have hj := mul_le_mul_of_nonneg_left hCR c₁.le
    have hr := mul_nonneg (mul_nonneg d₀.le c₀.le) (sub_nonneg.mpr hS.2.1)
    nlinarith only [h,hj,hr]
  have dx : s ≤ R.1-c := by
    nlinarith only [xproj,mul_nonneg hx₀ (by linarith only [hd₁] : 0 ≤ 1-d)]
  have dy : s ≤ d-R.2 := by
    nlinarith only [hproj,mul_nonneg c₀.le hy₀]
  have hd : 4*s ≤ d := by
    have hp := mul_nonneg d₀.le (sq_nonneg (c-1/2))
    nlinarith only [hp,hs]
  have cmax : c < 177/200 := by
    by_contra! hn
    have large : c*(1-c) ≤ (177/200 : ℝ)*(1-177/200) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
        (by linarith only [hcρ] : 0 ≤ c+177/200-1)]
    have h := mul_le_mul hd₁ large (mul_nonneg c₀.le c₁.le) (by norm_num : 0 ≤ 1-s)
    nlinarith only [hs,h]
  have hmin : 929/1000 < h := by
    by_contra! hn
    have h := mul_le_mul hn cmax.le c₀.le (by norm_num : (0 : ℝ) ≤ 929/1000)
    nlinarith only [h,hhc]
  have dmin : 319/500 < d := by
    by_contra! hn
    have large : c*(1-c) ≤ ρ*(1-ρ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcρ.le)
        (by linarith only [hcρ] : 0 ≤ c+ρ-1)]
    have h := mul_le_mul hn large (mul_nonneg c₀.le c₁.le) (by norm_num : (0 : ℝ) ≤ 319/500)
    nlinarith only [hs,h]
  have ymax : R.2 < 191/500 := by
    by_contra! hn
    have h := mul_le_mul (show 1-c ≤ 1-ρ by linarith only [hcρ])
      (show d-R.2 ≤ (1-s)-191/500 by linarith only [hd₁,hn]) hy₀ (by norm_num)
    nlinarith only [h,hproj]
  exact ⟨dx,dy,hd,hs,cmax,hmin,dmin,ymax⟩

end Heilbronn.Ten.OneCorner.ThreeLowerSide
