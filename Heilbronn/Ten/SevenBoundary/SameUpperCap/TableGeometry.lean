module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Box
public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Tables

/-! Interpret the row factors on the actual outer and inner points of the cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

open Cert Cert.Expr

section
variable {a h b c d e f : ℝ} {G X : Point}

local notation "V" => capNine a h b c d e f G X
local notation "q" => physical a h b c d e f G X
local notation "u" => unitCoordinates q

private theorem eval_point (i : Fin 9) : ((point i).1.eval u, (point i).2.eval u) = V i := by
  fin_cases i <;> simp [point, physical] <;> rfl

private theorem eval_tri (i j k : Fin 9) : (tri i j k).eval u = sarea (V i) (V j) (V k) := by
  simp only [tri, eval_esarea, eval_point]

private theorem eval_signed (sg : Bool) (ex : Expr) (z : ℕ → ℝ) :
    (signed sg ex).eval z = if sg then ex.eval z else -ex.eval z := by cases sg <;> simp [signed]

theorem Setting.area_ne (B : Setting a h b c d e f G X) (i j k : Fin 9)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 :=
  sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le B.clearance) i j k hij hjk hik

/-- The polynomial factor for a signed actual triangle is nonnegative. -/
theorem Setting.triangle_nonneg (B : Setting a h b c d e f G X) (sg : Bool) (i j k : Fin 9)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hsg : if sg then 0 < sarea (V i) (V j) (V k) else sarea (V i) (V j) (V k) < 0) :
    0 ≤ (triangleFactor sg i j k).eval u := by
  cases sg
  · simp only [Bool.false_eq_true, ite_false] at hsg
    have hs := B.area_neg i j k hij hjk hik hsg
    simpa [triangleFactor, eval_signed, eval_tri, σ] using sub_nonneg.mpr hs
  · simp only [ite_true] at hsg
    have hs := B.area_pos i j k hij hjk hik hsg
    simpa [triangleFactor, eval_signed, eval_tri, σ] using sub_nonneg.mpr hs

/-- The factors from the eleven coordinate intervals. -/
theorem Setting.box_factor (B : Setting a h b c d e f G X) (i : ℕ) (hi : i < 22) :
    0 ≤ (affineFactor i).eval u := by
  unfold affineFactor
  rw [ite_eq_left hi]
  split
  · simpa using sub_nonneg.mpr (B.box (i / 2)).1
  · simpa using sub_nonneg.mpr (B.box (i / 2)).2

/-- The span, overlap and cap factors beyond the coordinate box. -/
theorem Setting.extra_factor (B : Setting a h b c d e f G X) (i : ℕ) (hi : 22 ≤ i) (hi' : i < 36) :
    0 ≤ (affineFactor i).eval u := by
  obtain ⟨⟨_, hah, _, hb, hbc, hc, _, hde, _, hbf, hfc⟩, hae, hdh⟩ := B.bounds.anchors
  obtain ⟨-, habh, -, -, hcde⟩ := B.ears
  obtain ⟨-, hG, hX, hxf, -⟩ := B.cap_coordinates
  have hL := habh.trans (show b*(h-a) ≤ h-a by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbc.trans hc).le (sub_nonneg.mpr hah.le))
  have hR := hcde.trans (show (1-c)*(e-d) ≤ e-d by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith only [hb, hbc] : 1-c ≤ 1) (sub_nonneg.mpr hde.le))
  interval_cases i <;> norm_num [affineFactor, physical, σ]
  all_goals first
    | linarith only [hL]
    | linarith only [B.bounds.leftSpan]
    | linarith only [hR]
    | linarith only [B.bounds.rightSpan]
    | linarith only [B.bounds.bottomLower]
    | linarith only [B.bounds.bottomUpper]
    | linarith only [hbf]
    | linarith only [hfc]
    | linarith only [hxf]
    | linarith only [hdh]
    | linarith only [hae]
    | linarith only [hG]
    | linarith only [hX]
    | linarith only [B.height_order]

theorem Setting.cap_factor (B : Setting a h b c d e f G X) : 0 ≤ capFactor.eval u := by
  have he : (tri 5 6 7).eval u = sarea (f,1) G (0,h) := eval_tri 5 6 7
  simp only [capFactor, eval_minus, eval_k, he]
  norm_num [σ]
  linarith only [B.cap_area]

theorem Setting.endpoint_factor (B : Setting a h b c d e f G X) : 0 ≤ endpointFactor.eval u := by
  norm_num [endpointFactor, physical, K, σ]
  linarith only [B.endpoint]

theorem Setting.left_ear_factor (B : Setting a h b c d e f G X) : 0 ≤ leftEarFactor.eval u := by
  norm_num [leftEarFactor, physical, σ]
  linarith only [B.ear_products.1]

theorem Setting.right_ear_factor (B : Setting a h b c d e f G X) : 0 ≤ rightEarFactor.eval u := by
  norm_num [rightEarFactor, physical, σ]
  linarith only [B.ear_products.2]

theorem Setting.support_factor (B : Setting a h b c d e f G X) : 0 ≤ supportFactor.eval u := by
  norm_num [supportFactor, physical, K, σ]
  linarith only [B.support]

end
end Heilbronn.Ten.SevenBoundary.SameUpperCap
