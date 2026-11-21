module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Setting

/-! The side bounds for either upper label and the resulting ray tests. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon
open Nine.SixBoundary (transpose sarea_transpose)

local notation "s" => (93 / 1000 : ℝ)
local notation "ρ" => (823 / 1000 : ℝ)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem LowerCore.negative_cost (S : LowerCore h c d f X Y Z P Q) (i j : Fin 10)
    (hij : i ≠ j) (hi : i.val < 8) (hj : j.val < 8) (r : Fin 2)
    (hs : sarea (W i) (W j) (W (upperIndex r)) < 0) :
    s ≤ -sarea (W i) (W j) (W (upperIndex r)) := by
  have h := doubled_clearance S.clearance i j (upperIndex r) hij
    (by intro e; rw [e] at hj; change 8+r.val < 8 at hj; omega)
    (by intro e; rw [e] at hi; change 8+r.val < 8 at hi; omega)
  rwa [abs_of_neg hs] at h

theorem right_at (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hr : InCell h c d f (W (upperIndex r)) .right) : RightBounds h c d (W (upperIndex r)) := by
  let R := W (upperIndex r)
  have a := S.anchors
  have ⟨hd,hf,hd₁,hf₁⟩ := exterior_anchor_bounds a S.clearance
  have hc := a.2.2.2.2.2
  have hh := a.2.2.1
  have hc₀ := a.2.2.2.1.trans_le a.2.2.2.2.1
  have hprod := S.lower_factors.2.2.2.2.2
  have hcρ := hprod.trans_le (mul_le_of_le_one_left hc₀.le hh.le)
  have hs := S.square (upperIndex r)
  have hCD : s ≤ -sarea C D R := LowerCore.negative_cost S 1 2 (by decide) (by decide) (by decide) r hr
  have hCR : s ≤ c*R.2 := by
    fin_cases r
    · exact (S.coordinate_clearance 3).2
    · exact (S.coordinate_clearance 4).2
  apply right_bounds a.1 hc hprod hcρ (by linarith only [hd₁]) hs _ hCR
  simp only [sarea] at hCD
  nlinarith only [hCD]

theorem left_at (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hr : InCell h c d f (W (upperIndex r)) .left) : RightBounds c h f (transpose (W (upperIndex r))) := by
  let R := W (upperIndex r)
  have a := S.anchors
  have ⟨hd,hf,hd₁,hf₁⟩ := exterior_anchor_bounds a S.clearance
  have hc := a.2.2.2.2.2
  have hh := a.2.2.1
  have hh₀ := a.1.trans_le a.2.1
  have hprod := S.lower_factors.2.2.2.2.2
  have hhρ := hprod.trans_le (mul_le_of_le_one_right hh₀.le hc.le)
  have hs := unitSquare_transpose (S.square (upperIndex r))
  have hFH : s ≤ -sarea F H R := LowerCore.negative_cost S 3 4 (by decide) (by decide) (by decide) r hr
  have hCR : s ≤ h*(transpose R).2 := by
    fin_cases r
    · exact (S.coordinate_clearance 3).1
    · exact (S.coordinate_clearance 4).1
  apply right_bounds a.2.2.2.1 hh (by simpa only [mul_comm] using hprod) hhρ
    (by linarith only [hf₁]) hs _ hCR
  simp only [sarea,transpose] at hFH ⊢
  nlinarith only [hFH]

private theorem y_axis (S : LowerCore h c d f X Y Z P Q) :
    3*s ≤ Y.1 ∧ Y.1 ≤ 1-4*s ∧ 3*s ≤ Y.2 ∧ Y.2 ≤ 1-4*s := by
  obtain ⟨hu,hv,_,_,_,_,hrest,_,_⟩ := S.axis_mesh
  have a := S.anchors
  have hh := a.2.2.1.le
  have hc := a.2.2.2.2.2.le
  have hh₀ := (a.1.trans_le a.2.1).le
  have hc₀ := (a.2.2.2.1.trans_le a.2.2.2.2.1).le
  have hY : Y ∈ unitSquare := S.square 6
  have reduce (a b t : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : b ≤ 1) (hg : 4*s ≤ a*(b-t)) :
      t ≤ 1-4*s := by
    have he := nonneg_of_mul_nonneg_right (show 0 ≤ a*(b-t) by linarith only [hg]) ha
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) he,hg,hb]
  exact ⟨by nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hh) hY.1],
    reduce h c Y.1 (a.1.trans_le a.2.1) hh hc (by nlinarith only [hrest,hv]),
    by nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hc) hY.2.2.1],
    reduce c h Y.2 (a.2.2.2.1.trans_le a.2.2.2.2.1) hc hh (by nlinarith only [hrest,hu])⟩

private theorem right_ray {a b d : ℝ} {T R : Point} (hc : ρ < b)
    (hs : R ∈ unitSquare) (hr : RightBounds a b d R)
    (hy₁ : T.1 ≤ 1-4*s) (hy₂ : 3*s ≤ T.2) :
    sarea O T R < 0 := by
  have hx : ρ+s < R.1 := by linarith only [hc,hr.x_drop]
  have ub := mul_le_mul hy₁ hr.y_max.le hs.2.2.1 (by norm_num : (0 : ℝ) ≤ 1-4*s)
  have lb := mul_le_mul hy₂ hx.le (by norm_num : (0 : ℝ) ≤ ρ+s)
    (by linarith only [hy₂] : 0 ≤ T.2)
  simp only [sarea]
  nlinarith only [ub,lb]

theorem ray_right_at (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hr : InCell h c d f (W (upperIndex r)) .right) : sarea O Y (W (upperIndex r)) < 0 := by
  have a := S.anchors
  have hc₀ := a.2.2.2.1.trans_le a.2.2.2.2.1
  have hcρ := S.lower_factors.2.2.2.2.2.trans_le (mul_le_of_le_one_left hc₀.le a.2.2.1.le)
  have hy := y_axis S
  exact right_ray hcρ (S.square (upperIndex r)) (right_at S r hr) hy.2.1 hy.2.2.1

theorem ray_left_at (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hr : InCell h c d f (W (upperIndex r)) .left) : 0 < sarea O Y (W (upperIndex r)) := by
  have a := S.anchors
  have hh₀ := a.1.trans_le a.2.1
  have hhρ := S.lower_factors.2.2.2.2.2.trans_le (mul_le_of_le_one_right hh₀.le a.2.2.2.2.2.le)
  have hy := y_axis S
  have hn := right_ray (T := transpose Y) hhρ (unitSquare_transpose (S.square (upperIndex r)))
    (left_at S r hr) hy.2.2.2 hy.1
  change sarea (transpose O) (transpose Y) (transpose (W (upperIndex r))) < 0 at hn
  rwa [sarea_transpose,neg_lt_zero] at hn

end

end Heilbronn.Ten.OneCorner.ThreeLowerSide
