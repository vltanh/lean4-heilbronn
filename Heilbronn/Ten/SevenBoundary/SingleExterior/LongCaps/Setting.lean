module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Caps

/-! Common geometry for the eight long triangle caps of the seven-contact octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open SameUpperCap (capHull)
open EightBoundary (sarea_AEF_lt_of_six_ears sarea_symmetry_caps_of_ears)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)

/-- All long triangle bounds follow from projection when the upper left contact is higher. -/
theorem areas_of_height (S : Setting a h b c d e f G O P) (hh : e ≤ h) :
    sarea (V 2) (V 3) (V 7) < 69/100 ∧
    sarea (V 3) (V 6) (V 7) < 69/100 ∧
    sarea (V 0) (V 1) (V 4) < 69/100 ∧
    sarea (V 1) (V 4) (V 5) < 69/100 ∧
    sarea (V 2) (V 6) (V 7) < 69/100 ∧
    sarea (V 2) (V 3) (V 6) < 69/100 ∧
    sarea (V 0) (V 1) (V 5) < 69/100 := by
  have B := S.projection_of_height hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := sarea_symmetry_caps_of_ears B.anchors B.ears
  have hz := S.G_open.2.2.2
  have hc := B.anchors.2.2.2.2.2.1
  have hc₀ := B.anchors.2.2.2.1.trans B.anchors.2.2.2.2.1
  refine ⟨h₁,?_,h₃,h₄,?_,?_,h₇⟩
  · simp [capHull,sarea] at h₂ ⊢
    linarith only [h₂,hz]
  · simp [capHull,sarea] at h₅ ⊢
    nlinarith only [h₅,mul_nonneg hc₀.le (sub_nonneg.mpr hz.le)]
  · simp [capHull,sarea] at h₆ ⊢
    nlinarith only [h₆,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hz.le)]

/-- The left exterior abscissa is bounded by both actual top-ear clearances. -/
theorem exterior_abscissa_lt (S : Setting a h b c d e f G O P) : G.1 < 3/5 := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have ht : 0 < f-G.1 := sub_pos.mpr hgf
  have hF : 0 < 1-f := sub_pos.mpr hf₁
  let W := (1-f)*(1-h)+f*(1-e)
  have hW : 0 < W :=
    add_pos (mul_pos hF (sub_pos.mpr hh)) (mul_pos hf (sub_pos.mpr he))
  have hFG := S.hull_area 5 6 7 (by decide) (by decide)
  have hEF := S.hull_area 4 5 6 (by decide) (by decide)
  change s ≤ sarea (f,1) G (0,h) at hFG
  change s ≤ sarea (1,e) (f,1) G at hEF
  have hTop : s ≤ (f-G.1)*W := by
    have heq : (1-f)*sarea (f,1) G (0,h)+f*sarea (1,e) (f,1) G = (f-G.1)*W := by
      unfold W sarea
      ring
    have hA := mul_le_mul_of_nonneg_left hFG hF.le
    have hB := mul_le_mul_of_nonneg_left hEF hf.le
    linarith only [heq,hA,hB]
  have hLeft := S.ear_metrics.1
  have hh₀ : 4*s ≤ h := by
    nlinarith only [hLeft,mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hc.le)]
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  simp [capHull,sarea] at hCDE
  have hED : s ≤ (e-d)*(1-f) := by
    nlinarith only [hCDE,mul_le_mul_of_nonneg_right (sub_le_sub_left hfc 1) (sub_nonneg.mpr hde.le)]
  have he₀' := (div_le_iff₀ hF).mpr hED
  have B := boundaryBounds_of_min S.anchors (threshold_lt_Astar.le.trans S.clearance)
  have he₀ : (117/1000:ℝ)+s/(1-f) ≤ e := by linarith only [he₀',B.rightLower]
  let J := (1-f)*(1-4*s)+f*(1-((117/1000:ℝ)+s/(1-f)))
  have hJ : W ≤ J := by
    apply add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hh₀ 1) hF.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left he₀ 1) hf.le)
  by_contra! hg
  have hk : (3/5:ℝ) < f := hg.trans_lt hgf
  have hz := hTop.trans (mul_le_mul (show f-G.1 ≤ f-3/5 by linarith only [hg])
    hJ hW.le (sub_nonneg.mpr hk.le))
  have hz' := mul_le_mul_of_nonneg_right hz hF.le
  have hEq : (f-3/5)*J*(1-f)-s*(1-f) =
      -(1275*f^3+1565*f^2-5003*f+2349)/5000 := by
    unfold J
    field_simp [hF.ne']
    ring
  have hp : (0:ℝ) ≤ -(1275*f^3+1565*f^2-5003*f+2349)/5000 := by
    rw [← hEq]
    exact sub_nonneg.mpr hz'
  let q := f-4/5
  have hq : -(1/5:ℝ) ≤ q := by dsimp [q]; linarith only [hk]
  have hpoly : -(1275*f^3+1565*f^2-5003*f+2349)/5000 =
      -(37/40+51*q/200)*q^2+51*q/5000-1/5000 := by unfold q; ring
  have hQ : (437/500:ℝ) ≤ 37/40+51*q/200 := by linarith only [hq]
  have hprod := mul_le_mul_of_nonneg_right hQ (sq_nonneg q)
  have hbound : -(437/500:ℝ)*q^2+51*q/5000-1/5000 ≤ -14879/87400000 := by
    nlinarith only [sq_nonneg (q-51/8740)]
  linarith only [hp,hpoly,hprod,hbound]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
