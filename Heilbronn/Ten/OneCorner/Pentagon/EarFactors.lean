module

public import Heilbronn.Ten.OneCorner.Pentagon.GlobalFactors
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.RowGeometry

/-! Scalar relaxations for one or two points in an upper ear. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cert Expr
open SidePairOppositeCentral (pair_triangle_cost)

local notation "s" => (93 / 1000 : ℝ)

/-- Actual interior witnesses required by the corresponding ear factor. -/
def EarSlack.occupied (e : EarSlack) (h c d f : ℝ) (P Q : Point) : Prop :=
  match e with
  | .HDF1_dmax => InTriangle P (0,h) (1,d) (f,1) ∨ InTriangle Q (0,h) (1,d) (f,1)
  | .CDF1_fmax => InTriangle P (c,0) (1,d) (f,1) ∨ InTriangle Q (c,0) (1,d) (f,1)
  | .CDF_dmin | .CDF_fmax => InTriangle P (c,0) (1,d) (f,1) ∧ InTriangle Q (c,0) (1,d) (f,1)
  | .HDF_fmin | .HDF_dmax => InTriangle P (0,h) (1,d) (f,1) ∧ InTriangle Q (0,h) (1,d) (f,1)
  | .HCD_dmin => InTriangle P (0,h) (c,0) (1,d) ∧ InTriangle Q (0,h) (c,0) (1,d)
  | .HCF_fmin => InTriangle P (0,h) (c,0) (f,1) ∧ InTriangle Q (0,h) (c,0) (f,1)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "g" => coordinates h c d f X Y Z P Q

private theorem earCDF_le (hA : C1Anchors h c d f) : sarea C D F ≤ 1-f := by
  have hD := hA.2.1.trans hA.2.2.1.le
  simp only [sarea]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hA.2.2.2.2.1)]

private theorem earHDF_le (hA : C1Anchors h c d f) : sarea H D F ≤ 1-d := by
  have hF := hA.2.2.2.2.1.trans hA.2.2.2.2.2.le
  simp only [sarea]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hA.2.1)]

private theorem ear_side {b e v : ℝ} (hb : 823/1000 ≤ b) (he : 0 ≤ e) (hv : s ≤ v)
    (hc : 347/500 < 1-b+e*(b-v)) : 177/250 ≤ e := by
  have h₁ : b-153/500 < (b-s)*e := by
    nlinarith only [hc,mul_nonneg he (sub_nonneg.mpr hv)]
  have h₂ : (177/250)*(b-s) ≤ b-153/500 := by linarith only [hb]
  have h₃ : 0 < b-s := by linarith only [hb]
  exact (lt_of_mul_lt_mul_right (by simpa [mul_comm] using h₂.trans_lt h₁) h₃.le).le

private theorem ear_central {b e : ℝ} (hb : 823/1000 ≤ b)
    (hc : 347/500 < 1-b+b*e) : 157/250 ≤ e := by
  have h₁ : b-153/500 < e*b := by nlinarith only [hc]
  have h₂ : (157/250)*b ≤ b-153/500 := by linarith only [hb]
  have h₃ : 0 ≤ b := by linarith only [hb]
  exact (lt_of_mul_lt_mul_right (h₂.trans_lt h₁) h₃).le

theorem LowerCore.ear_nonnegative (S : LowerCore h c d f X Y Z P Q) (hb : Box g) (e : EarSlack)
    (hOcc : e.occupied h c d f P Q) : 0 ≤ e.expr.eval (unitCoordinates g) := by
  have hlo : 823/1000 ≤ h := by simpa [coordinates,low] using (hb 0).1
  have clo : 823/1000 ≤ c := by simpa [coordinates,low] using (hb 1).1
  have dlo : s ≤ d := by simpa [coordinates,low,σ] using (hb 2).1
  have flo : s ≤ f := by simpa [coordinates,low,σ] using (hb 3).1
  have hCDF := earCDF_le S.anchors
  have hHDF := earHDF_le S.anchors
  have cdf (hP : InTriangle P C D F) (hQ : InTriangle Q C D F) : 347/500 < sarea C D F :=
    pair_triangle_cost hP hQ
      (min_sub S.clearance _ ![1,2,3,8,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have hdf (hP : InTriangle P H D F) (hQ : InTriangle Q H D F) : 347/500 < sarea H D F :=
    pair_triangle_cost hP hQ
      (min_sub S.clearance _ ![4,2,3,8,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  cases e <;> norm_num [EarSlack.expr,coordinates,σ]
  · have h : 3*s ≤ sarea H D F := by
      rcases hOcc with hk | hk
      · exact S.occupied_triangle 4 2 3 8 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hk
      · exact S.occupied_triangle 4 2 3 9 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hk
    linarith only [h,hHDF]
  · have h : 3*s ≤ sarea C D F := by
      rcases hOcc with hk | hk
      · exact S.occupied_triangle 1 2 3 8 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hk
      · exact S.occupied_triangle 1 2 3 9 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hk
    linarith only [h,hCDF]
  · have h := cdf hOcc.1 hOcc.2
    have h₁ : 347/500 < 1-c+d*(c-f) := by simp only [sarea] at h; linarith only [h]
    exact ear_side clo S.anchors.1.le flo h₁
  · have h := cdf hOcc.1 hOcc.2
    linarith only [h,hCDF]
  · have hhdf := hdf hOcc.1 hOcc.2
    have h₁ : 347/500 < 1-h+f*(h-d) := by simp only [sarea] at hhdf; linarith only [hhdf]
    exact ear_side hlo S.anchors.2.2.2.1.le dlo h₁
  · have h := hdf hOcc.1 hOcc.2
    linarith only [h,hHDF]
  · have h := pair_triangle_cost hOcc.1 hOcc.2
      (min_sub S.clearance _ ![4,1,2,8,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hh := mul_nonneg (sub_nonneg.mpr S.anchors.2.2.1.le)
      (sub_nonneg.mpr S.anchors.2.2.2.2.2.le)
    change 347/500 < sarea H C D at h
    simp only [sarea] at h
    have h₁ : 347/500 < 1-c+c*d := by nlinarith only [h,hh]
    exact ear_central clo h₁
  · have hhcf := pair_triangle_cost hOcc.1 hOcc.2
      (min_sub S.clearance _ ![4,1,3,8,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hh := mul_nonneg (sub_nonneg.mpr S.anchors.2.2.1.le)
      (sub_nonneg.mpr S.anchors.2.2.2.2.2.le)
    change 347/500 < sarea H C F at hhcf
    simp only [sarea] at hhcf
    have h₁ : 347/500 < 1-h+h*f := by nlinarith only [hhcf,hh]
    exact ear_central hlo h₁

theorem Core.ear_nonnegative (S : Core h c d f X Y Z P Q) (hb : Box g) (e : EarSlack)
    (hOcc : e.occupied h c d f P Q) : 0 ≤ e.expr.eval (unitCoordinates g) :=
  S.lowerCore.ear_nonnegative hb e hOcc

end

end Heilbronn.Ten.OneCorner.Pentagon
