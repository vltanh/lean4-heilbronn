module

public import Heilbronn.Ten.Corners.Endpoint
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-!
# Two central points in the anchored half-square

The line signs give the central quadratic from TYPE_II_R4_NONTRIANGULAR.
At doubled clearance `31/299`, the height cap and quartic from
TYPE_II_R4_CENTRAL exclude the pair.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EndpointCentral

open Nine.OppositeCorners
open Nine.TypeII (HSNormal hsNormal_five_cells)

section CentralQuadratic

variable {h f σ : ℝ} {P Q : Point}

private theorem central_triangle_costs (hh : 0 < h) (hh1 : h < 1)
    (hf : 0 < f) (hf1 : f < 1) (hσ : 0 < σ)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hp : CellII h f P) (hq : CellII h f Q) :
    (4 + 2 * Real.sqrt 3) * σ ≤ h ∧ (4 + 2 * Real.sqrt 3) * σ ≤ 1 - f := by
  have hmP := hmin.trans (min_anchor_le h f P Q).1
  have hmQ := hmin.trans (min_anchor_le h f P Q).2
  have hNP : HSNormal h f P := ⟨hh, hh1, hf, hf1, hP⟩
  have hNQ : HSNormal h f Q := ⟨hh, hh1, hf, hf1, hQ⟩
  obtain ⟨hPF, hPH⟩ := (hsNormal_five_cells hNP hσ hmP).2.2.1 hp
  obtain ⟨hQF, hQH⟩ := (hsNormal_five_cells hNQ hσ hmQ).2.2.1 hq
  have hmF : σ / 2 ≤ minTriangleArea ![(0, 0), (1, 1), (f, 1), P, Q] :=
    hmin.trans (Nine.OppositeCorners.min_sub (halfSquareConfig h f P Q) 0 1 3 4 5 (by decide))
  have hmH : σ / 2 ≤ minTriangleArea ![(0, 0), (1, 1), (0, h), P, Q] :=
    hmin.trans (Nine.OppositeCorners.min_sub (halfSquareConfig h f P Q) 0 1 2 4 5 (by decide))
  have hF := twoInteriorPointLemma (0, 0) (1, 1) (f, 1) P Q
    (Or.inl hPF) (Or.inl hQF) (σ / 2) (by linarith) hmF
  have hH := twoInteriorPointLemma (0, 0) (1, 1) (0, h) P Q
    (Or.inl hPH) (Or.inl hQH) (σ / 2) (by linarith) hmH
  rw [triangleArea_eq, show sarea (0, 0) (1, 1) (f, 1) = 1 - f by unfold sarea; ring,
    abs_of_pos (sub_pos.mpr hf1)] at hF
  rw [triangleArea_eq, show sarea (0, 0) (1, 1) (0, h) = h by unfold sarea; ring,
    abs_of_pos hh] at hH
  exact ⟨by linarith only [hH], by linarith only [hF]⟩

private def ProductCondition (h f σ : ℝ) : Prop :=
  let U := h * (1 - f)
  let S := h + (1 - f)
  0 < U - σ * S ∧ 4 * σ * U * (S - U) ≤ (U - σ * S) ^ 2

private theorem productCondition_of_positive (hh : 0 < h) (hh1 : h < 1)
    (hf : 0 < f) (hf1 : f < 1) (hσ : 0 < σ) (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hp : CellII h f P) (hE : 0 < sarea P Q (1, 1)) (hH : 0 < sarea P Q (0, h)) :
    ProductCondition h f σ := by
  obtain ⟨_, hp, hc⟩ := cellII_bounds_of_dH_dE_pos h f σ hh hh1 hf hf1
    hσ P Q hP hQ hmin hp hE hH
  have hd := mul_nonneg hσ.le (mul_nonneg hh.le hf.le)
  have hlarge : h * (1 - f) - σ * ((1 - f) + 2 * h - h * (1 - f)) ≤
      h * (1 - f) - σ * (h + (1 - f)) := by nlinarith only [hd]
  exact ⟨hp.trans_le hlarge, by
    rw [mul_assoc (4 * σ), mul_comm (h * (1 - f)), ← mul_assoc]
    exact hc.trans (pow_le_pow_left₀ hp.le hlarge 2)⟩

private theorem not_anchor_alternation (hh : 0 < h) (hh1 : h < 1)
    (hf : 0 < f) (hf1 : f < 1)
    (ha : sarea P Q (0, 0) < 0) (he : 0 < sarea P Q (1, 1))
    (hhp : 0 < sarea P Q (0, h)) (hfp : sarea P Q (f, 1) < 0) : False := by
  have hi : (1 - h) * (1 - f) * sarea P Q (0, 0) - h * f * sarea P Q (1, 1) +
      h * sarea P Q (f, 1) - (1 - f) * sarea P Q (0, h) = 0 := by
    unfold sarea
    ring
  linarith only [hi, mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hh1) (sub_pos.mpr hf1)) ha,
    mul_pos (mul_pos hh hf) he, mul_neg_of_pos_of_neg hh hfp, mul_pos (sub_pos.mpr hf1) hhp]

private theorem nested_clearance_small {x y t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 2 / 3 ≤ y) (ht : 0 < t) (h : t * (2 * x + 2 * y - x * y) ≤ x * y * (1 - y)) :
    t ≤ 1 / 12 := by
  have hkey : x * (t * (2 + y)) ≤ x * (y * (1 - y)) := by
    nlinarith only [h, mul_nonneg (mul_nonneg ht.le (show 0 ≤ y by linarith only [hy]))
      (sub_nonneg.mpr hx1)]
  have he := le_of_mul_le_mul_left hkey hx
  have hpoly : y * (1 - y) ≤ (2 + y) / 12 := by
    nlinarith only [mul_nonneg (show 0 ≤ 3 * y - 2 by linarith only [hy])
      (show 0 ≤ 4 * y - 1 by linarith only [hy])]
  by_contra! ht'
  have hp := mul_pos (sub_pos.mpr ht') (show 0 < 2 + y by linarith only [hy])
  nlinarith only [he, hpoly, hp]

/-- A central pair cannot have one point nested in the triangle of the other
point and the two support contacts at doubled clearance greater than `1/11`. -/
theorem central_nested_false {h f σ : ℝ} {Y Z : Point}
    (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1) (hσ : 1 / 11 < σ)
    (hy : Y ∈ halfSquare) (hz : Z ∈ halfSquare)
    (hm : σ / 2 ≤ minTriangleArea (halfSquareConfig h f Y Z))
    (hY : CellII h f Y) (hZ : CellII h f Z)
    (hin : InTriangle Y (0,h) Z (f,1)) : False := by
  have hs : 0 < σ := by linarith only [hσ]
  have hroot : (69 / 40 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  obtain ⟨hlo, hb⟩ := central_triangle_costs hh hh1 hf hf1 hs hy hz hm hY hZ
  have hcost : (149 / 20) * σ ≤ (4 + 2 * Real.sqrt 3) * σ :=
    mul_le_mul_of_nonneg_right (by linarith only [hroot]) hs.le
  have hh2 : (2 / 3 : ℝ) ≤ h := by linarith only [hσ, hcost.trans hlo]
  have hb2 : (2 / 3 : ℝ) ≤ 1 - f := by linarith only [hσ, hcost.trans hb]
  rcases le_total h (1 - f) with hsplit | hsplit
  · have hhK := inTriangle_HFQ_bound_reflected h f σ hh hh1 hf hf1 hs Y Z hy hz hm hZ hin hsplit
    have hs' := nested_clearance_small (sub_pos.mpr hf1) (by linarith only [hf]) hh2 hs (by
      nlinarith only [hhK])
    linarith only [hσ, hs']
  · have hhK := (inTriangle_HFQ_bounds h f σ hh hh1 hf hf1 hs Y Z hy hz hm hZ hin hsplit).2
    have hs' := nested_clearance_small hh hh1.le hb2 hs (by
      nlinarith only [hhK] : σ * (2 * h + 2 * (1 - f) - h * (1 - f)) ≤
        h * (1 - f) * (1 - (1 - f)))
    linarith only [hσ, hs']

private theorem central_product_condition (hh : 0 < h) (hh1 : h < 1)
    (hf : 0 < f) (hf1 : f < 1) (hσ : 1 / 11 < σ)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hp : CellII h f P) (hq : CellII h f Q) :
    ProductCondition h f σ := by
  have hs : 0 < σ := by linarith only [hσ]
  have ha : sarea P Q (0, 0) ≠ 0 := ne_zero_of_abs_ge hs (abs_sarea_ge hmin 4 5 0)
  have he : sarea P Q (1, 1) ≠ 0 := ne_zero_of_abs_ge hs (abs_sarea_ge hmin 4 5 1)
  have same {Y Z : Point} (hy : Y ∈ halfSquare) (hz : Z ∈ halfSquare)
      (hm : σ / 2 ≤ minTriangleArea (halfSquareConfig h f Y Z))
      (hY : CellII h f Y) (hZ : CellII h f Z)
      (hyA : sarea Y Z (0, 0) < 0) (hyE : sarea Y Z (1, 1) < 0) :
      ProductCondition h f σ := by
    obtain ⟨_, _, _, hp, hc⟩ := pair_II_II_same_sign_bounds h f σ hh hh1 hf hf1
      hs Y Z hy hz hm hY hZ hyA hyE
    exact ⟨hp, hc⟩
  have opposite {Y Z : Point} (hy : Y ∈ halfSquare) (hz : Z ∈ halfSquare)
      (hm : σ / 2 ≤ minTriangleArea (halfSquareConfig h f Y Z))
      (hY : CellII h f Y) (hZ : CellII h f Z)
      (hyA : sarea Y Z (0, 0) < 0) (hyE : 0 < sarea Y Z (1, 1)) :
      ProductCondition h f σ := by
    have hh' : sarea Y Z (0, h) ≠ 0 := ne_zero_of_abs_ge hs (abs_sarea_ge hm 4 5 2)
    have hf' : sarea Y Z (f, 1) ≠ 0 := ne_zero_of_abs_ge hs (abs_sarea_ge hm 4 5 3)
    rcases lt_or_gt_of_ne hh' with hn | hp
    · rcases lt_or_gt_of_ne hf' with fn | fp
      · have hyR := rho_symmetry h f Y Y Z
        have hzR := rho_symmetry h f Z Y Z
        have hmR : σ / 2 ≤ minTriangleArea (halfSquareConfig (1 - f) (1 - h) (rho Y) (rho Z)) :=
          hyR.2.2.2.2.2.2.2.symm ▸ hm
        have hpE : 0 < sarea (rho Y) (rho Z) (1, 1) := by
          rw [← rho_A, sarea_rho]
          exact neg_pos.mpr hyA
        have hpH : 0 < sarea (rho Y) (rho Z) (0, 1 - f) := by
          rw [← rho_F, sarea_rho]
          exact neg_pos.mpr fn
        have hr := productCondition_of_positive (h := 1 - f) (f := 1 - h)
          (by linarith only [hf1]) (by linarith only [hf]) (by linarith only [hh1])
          (by linarith only [hh]) hs (hyR.1.mpr hy) (hzR.1.mpr hz) hmR
          (hyR.2.2.2.2.2.2.1.mp hY) hpE hpH
        dsimp [ProductCondition] at hr ⊢
        rwa [sub_sub_cancel, mul_comm (1 - f), add_comm (1 - f)] at hr
      · exfalso
        have hin : InTriangle Y (0, h) Z (f, 1) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [sarea_cycle, sarea_swap₂₃]; exact neg_pos.mpr hn
          · rw [sarea_cycle]; exact fp
          · have hN := hY.2.2
            change sarea (0, h) (f, 1) Y < 0 at hN
            rw [sarea_swap₁₂]
            exact neg_pos.mpr hN
        exact central_nested_false hh hh1 hf hf1 hσ hy hz hm hY hZ hin
    · rcases lt_or_gt_of_ne hf' with fn | _
      · exact (not_anchor_alternation hh hh1 hf hf1 hyA hyE hp fn).elim
      · exact productCondition_of_positive hh hh1 hf hf1 hs hy hz hm hY hyE hp
  have hm' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f Q P) := (min_swap h f P Q).symm ▸ hmin
  rcases lt_or_gt_of_ne ha with han | hap <;> rcases lt_or_gt_of_ne he with hen | hep
  · exact same hP hQ hmin hp hq han hen
  · exact opposite hP hQ hmin hp hq han hep
  · exact opposite hQ hP hm' hq hp (by rwa [sarea_swap₁₂, neg_neg_iff_pos])
      (by rw [sarea_swap₁₂]; exact neg_pos.mpr hen)
  · exact same hQ hP hm' hq hp (by rw [sarea_swap₁₂]; exact neg_neg_of_pos hap)
      (by rw [sarea_swap₁₂]; exact neg_neg_of_pos hep)

/-- The squared product restriction for a central pair at any applicable threshold. -/
theorem central_quadratic (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hσ : 1 / 11 < σ) (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hp : CellII h f P) (hq : CellII h f Q) :
    let r := Real.sqrt (h * (1 - f))
    2 * σ < r ∧ 0 ≤ (1 + 4 * σ) * r ^ 2 - 12 * σ * r + 4 * σ ^ 2 := by
  have hs : 0 < σ := by linarith only [hσ]
  obtain ⟨ha, hb⟩ := central_product_condition hh hh1 hf hf1 hσ hP hQ hmin hp hq
  let U := h * (1 - f)
  let S := h + (1 - f)
  let r := Real.sqrt U
  have hU : 0 < U := mul_pos hh (sub_pos.mpr hf1)
  have hr : 0 < r := Real.sqrt_pos.mpr hU
  have hr2 : r ^ 2 = U := Real.sq_sqrt hU.le
  have hS : 2 * r ≤ S := by
    have hsq : (2 * r) ^ 2 ≤ S ^ 2 := by
      dsimp only [U, S] at hr2 ⊢
      nlinarith only [hr2, sq_nonneg (h - (1 - f))]
    exact (pow_le_pow_iff_left₀ (by linarith only [hr])
      (by dsimp only [S]; linarith only [hh, hf1]) (by decide : (2 : ℕ) ≠ 0)).mp hsq
  change 0 < U - σ * S at ha
  change 4 * σ * U * (S - U) ≤ (U - σ * S) ^ 2 at hb
  have hr' : 2 * σ < r := by
    by_contra! hf
    nlinarith only [ha, mul_le_mul_of_nonneg_left hS hs.le, hr2,
      mul_le_mul_of_nonneg_right hf hr.le]
  have he : r ^ 2 * ((1 + 4 * σ) * r ^ 2 - 12 * σ * r + 4 * σ ^ 2) =
      (r ^ 2 - σ * S) ^ 2 - 4 * σ * r ^ 2 * (S - r ^ 2) +
        (S - 2 * r) * (σ * (6 * r ^ 2 - σ * S - 2 * σ * r)) := by ring
  have hnonneg : 0 ≤ σ * (6 * r ^ 2 - σ * S - 2 * σ * r) := by
    apply mul_nonneg hs.le
    nlinarith only [ha, hr2, sq_nonneg r, mul_lt_mul_of_pos_right hr' hr]
  have hc : 0 ≤ r ^ 2 * ((1 + 4 * σ) * r ^ 2 - 12 * σ * r + 4 * σ ^ 2) := by
    rw [he]
    rw [← hr2] at hb
    nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hS) hnonneg]
  exact ⟨hr', nonneg_of_mul_nonneg_right hc (sq_pos_of_pos hr)⟩

/-- A negative endpoint of the central quadratic lies below every admissible
square root on its increasing branch. -/
theorem quadratic_floor {t r u : ℝ} (ht : 0 < t) (ht1 : t < 1) (hr : 2 * t < r)
    (hrq : 0 ≤ (1 + 4 * t) * r ^ 2 - 12 * t * r + 4 * t ^ 2)
    (huq : (1 + 4 * t) * u ^ 2 - 12 * t * u + 4 * t ^ 2 < 0) : u < r := by
  by_contra! hle
  let q (x : ℝ) := (1 + 4 * t) * x ^ 2 - 12 * t * x + 4 * t ^ 2
  let l := 2 * t
  have hlu : l < u := hr.trans_le hle
  have hql : q l < 0 := by
    have he : q l = 16 * t ^ 2 * (t - 1) := by dsimp [q, l]; ring
    rw [he]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos ht)) (sub_neg.mpr ht1)
  have hqu : q u < 0 := huq
  have hpoly : (u - l) * q r = (u - r) * q l + (r - l) * q u +
      (u - l) * (1 + 4 * t) * (r - l) * (r - u) := by
    dsimp only [q]
    ring
  have hp₁ : (u - r) * q l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hql.le
  have hp₂ : (r - l) * q u < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hr) hqu
  have hp₃ : (u - l) * (1 + 4 * t) * (r - l) * (r - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hlu.le)
        (by linarith only [ht] : 0 ≤ 1 + 4 * t)) (sub_nonneg.mpr hr.le)) (sub_nonpos.mpr hle)
  have hnon : 0 ≤ (u - l) * q r := mul_nonneg (sub_nonneg.mpr hlu.le) hrq
  rw [hpoly] at hnon
  exact (not_lt_of_ge hnon) (add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg hp₁ hp₂) hp₃)

end CentralQuadratic

private def threshold : ℝ := 31 / 299

private theorem threshold_pos : 0 < threshold := by norm_num [threshold]

private def heightCap (m : ℝ) : ℝ := m - threshold / (1 - m)

private theorem central_parameter_floors {h f : ℝ} {P Q : Point}
    (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : threshold / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hp : CellII h f P) (hq : CellII h f Q) :
    407 / 500 < h ∧ 407 / 500 < 1 - f := by
  obtain ⟨hrlo, hnonneg⟩ := central_quadratic hh hh1 hf hf1
    (by norm_num [threshold]) hP hQ hmin hp hq
  let r := Real.sqrt (h * (1 - f))
  change 2 * threshold < r at hrlo
  have hrhi : (843 / 1000 : ℝ) < r :=
    quadratic_floor threshold_pos (by norm_num [threshold]) hrlo hnonneg (by norm_num [threshold])
  have hrsq : r ^ 2 = h * (1 - f) := Real.sq_sqrt (mul_nonneg hh.le (sub_nonneg.mpr hf1.le))
  have hsq : (843 / 1000 : ℝ) ^ 2 < r ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hrhi) (show 0 < r + 843 / 1000 by linarith only [hrhi])]
  obtain ⟨_, _, _, _, _, _, h₁, h₂⟩ := anchor_area_bounds h f threshold hh hh1 hf hf1
    threshold_pos P hP (hmin.trans (min_anchor_le h f P Q).1)
  have hk : (407 / 500 : ℝ) < (843 / 1000 : ℝ) ^ 2 + threshold := by norm_num [threshold]
  exact ⟨by nlinarith only [hsq, hrsq, h₁, hk], by nlinarith only [hsq, hrsq, h₂, hk]⟩

private theorem central_height {h f : ℝ} {P : Point}
    (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1) (hP : P ∈ halfSquare)
    (hmin : threshold / 2 ≤ minTriangleArea (anchorConfig h f P)) (hp : CellII h f P) :
    threshold ≤ P.2 - P.1 ∧ P.2 - P.1 ≤ heightCap (min h (1 - f)) := by
  obtain ⟨hw, _, _, hL, hK, hN, _, _⟩ :=
    anchor_area_bounds h f threshold hh hh1 hf hf1 threshold_pos P hP hmin
  rw [abs_of_neg hp.1, (lineL_lineK_lineN_eq h f P).1] at hL
  rw [abs_of_pos hp.2.1, (lineL_lineK_lineN_eq h f P).2.1] at hK
  rw [abs_of_neg hp.2.2, (lineL_lineK_lineN_eq h f P).2.2] at hN
  refine ⟨hw, ?_⟩
  rcases le_total h (1 - f) with hle | hle
  · rw [min_eq_left hle, heightCap]
    have hu : (1 - f) * threshold ≤ (1 - f) * ((1 - h) * (h - (P.2 - P.1))) := by
      nlinarith only [mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hle),
        mul_le_mul_of_nonneg_right hN hh.le]
    have ht := (div_le_iff₀ (sub_pos.mpr hh1)).mpr (by
      have hx := le_of_mul_le_mul_left hu (sub_pos.mpr hf1)
      nlinarith only [hx] : threshold ≤ (h - (P.2 - P.1)) * (1 - h))
    linarith only [ht]
  · rw [min_eq_right hle, heightCap]
    have hu : h * threshold ≤ h * (f * ((1 - f) - (P.2 - P.1))) := by
      nlinarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hle),
        mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hf1.le)]
    have ht := (div_le_iff₀ hf).mpr (by
      have hx := le_of_mul_le_mul_left hu hh
      nlinarith only [hx] : threshold ≤ ((1 - f) - (P.2 - P.1)) * f)
    rw [show (1 : ℝ) - (1 - f) = f by ring]
    linarith only [ht]

private theorem heightCap_lt_three {m : ℝ} (hm : 407 / 500 < m) (hm1 : m < 1) :
    heightCap m < 3 * threshold := by
  have hconst : (4 / 5 - 3 * threshold) * (1 - 4 / 5) < threshold := by norm_num [threshold]
  have hmono : (m - 3 * threshold) * (1 - m) ≤ (4 / 5 - 3 * threshold) * (1 - 4 / 5) := by
    have hp : 0 ≤ m + 4 / 5 - 1 - 3 * threshold := by norm_num [threshold]; linarith only [hm]
    nlinarith only [mul_nonneg (show 0 ≤ m - 4 / 5 by linarith only [hm]) hp]
  have hq := (lt_div_iff₀ (sub_pos.mpr hm1)).mpr (hmono.trans_lt hconst)
  unfold heightCap
  linarith only [hq]

private theorem no_opposite_endpoints {h f : ℝ} {P Q : Point}
    (hmin : threshold / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hP : P.2 - P.1 < 3 * threshold) (hQ : threshold ≤ Q.2 - Q.1)
    (ha : sarea P Q (0, 0) < 0) (he : 0 < sarea P Q (1, 1)) : False := by
  have htri : InTriangle Q (0, 0) (1, 1) P := by
    refine ⟨?_, ?_, ?_⟩
    · unfold sarea
      nlinarith only [threshold_pos, hQ]
    · rw [← sarea_cycle (1, 1) P Q]
      exact he
    · rw [sarea_swap₂₃ P Q (0, 0)]
      exact neg_pos.mpr ha
  have hc := three_le_of_inTriangle htri
    (abs_sarea_ge hmin 0 1 5) (abs_sarea_ge hmin 1 4 5) (abs_sarea_ge hmin 4 0 5)
  unfold sarea at hc
  nlinarith only [hP, hc]

private theorem reciprocal_bound {m n : ℝ} (hm : threshold < m) (hn : 0 < n)
    (hclear : threshold ≤ m * (1 - n)) : m / (m - threshold) ≤ 1 / n := by
  rw [div_le_div_iff₀ (sub_pos.mpr hm) hn]
  nlinarith only [hclear]

private theorem sharp_scalar {m S x : ℝ}
    (hm : 407 / 500 < m) (hm1 : m < 1)
    (hS : 1 / m + m / (m - threshold) ≤ S)
    (hx : 0 < x) (hxW : x ≤ heightCap m)
    (hineq : threshold ≤ x * (1 - threshold * S) - (S - 1) * x ^ 2) : False := by
  have hm0 : 0 < m := by linarith only [hm]
  have hmT : threshold < m := by norm_num [threshold]; linarith only [hm]
  have hmT0 := sub_pos.mpr hmT
  have h1m := sub_pos.mpr hm1
  let T := 1 / m + m / (m - threshold)
  let W := heightCap m
  have hT : 0 < T - 1 := by
    have hd : (1 : ℝ) < 1 / m := (lt_div_iff₀ hm0).mpr (by simpa using hm1)
    have he : 0 < m / (m - threshold) := div_pos hm0 hmT0
    dsimp only [T]
    linarith only [hd, he]
  have hineq' : threshold ≤ x * (1 - threshold * T) - (T - 1) * x ^ 2 := by
    nlinarith only [hineq, mul_nonneg (sub_nonneg.mpr hS)
      (mul_nonneg hx.le (add_nonneg threshold_pos.le hx.le))]
  have hM : 0 < 299 * m - 31 := by norm_num [threshold] at hmT; linarith only [hmT]
  have hder : 0 < 1 - threshold * T - (T - 1) * (2 * W) := by
    have he :
        1 - threshold * T - (T - 1) * (2 * W) =
          (117208 * m ^ 3 - 117208 * m ^ 2 + 19499 * m - 961) /
            (299 * m * (299 * m - 31) * (1 - m)) := by
      dsimp [T, W, heightCap, threshold]
      field_simp [hm0.ne', h1m.ne', hM.ne']
      ring
    rw [he]
    let z := m - 407 / 500
    have hz : 0 ≤ z := sub_nonneg.mpr hm.le
    have hpoly : 117208 * m ^ 3 - 117208 * m ^ 2 + 19499 * m - 961 =
        117208 * z ^ 3 + (21126742 / 125) * z ^ 2 +
          (1927157247 / 31250) * z + 7283395843 / 15625000 := by
      dsimp only [z]
      ring
    rw [hpoly]
    have hden : 0 < 299 * m * (299 * m - 31) * (1 - m) := by positivity
    apply div_pos _ hden
    positivity
  have hinW : threshold ≤ W * (1 - threshold * T) - (T - 1) * W ^ 2 := by
    have hfactor : 0 ≤ 1 - threshold * T - (T - 1) * (W + x) := by
      nlinarith only [hder, mul_nonneg hT.le (sub_nonneg.mpr hxW)]
    nlinarith only [hineq', mul_nonneg (sub_nonneg.mpr hxW) hfactor]
  let p := 2 * m ^ 4 - 2 * m ^ 3 + (threshold - 1) * m ^ 2 + (threshold + 1) * m - threshold
  have hquartic : W * (1 - threshold * T) - (T - 1) * W ^ 2 - threshold =
        -(threshold * p) / ((m - threshold) * (1 - m) ^ 2) := by
    dsimp only [W, T, heightCap, p]
    field_simp [hm0.ne', hmT0.ne', h1m.ne']
    ring
  have hp : 0 < p := by
    let z := m - 407 / 500
    have hz : 0 ≤ z := sub_nonneg.mpr hm.le
    have he : p = 2 * z ^ 4 + (564 / 125) * z ^ 3 + (40567403 / 18687500) * z ^ 2 -
        (9508796 / 583984375) * z + 1659390599 / 9343750000000 := by
      dsimp [p, z, threshold]
      ring
    rw [he]
    have h₄ : 0 ≤ z ^ 4 := pow_nonneg hz _
    have h₃ : 0 ≤ z ^ 3 := pow_nonneg hz _
    nlinarith only [h₄, h₃, hz, sq_nonneg z, sq_nonneg (z - 17 / 4000)]
  have hneg := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos threshold_pos hp))
    (mul_pos hmT0 (sq_pos_of_pos h1m))
  linarith only [hinW, hquartic, hneg]

/-- In the anchored half-square, a central pair has ordinary least triangle
area strictly below `31/598`. -/
theorem minTriangleArea_lt {h f : ℝ} {P Q : Point}
    (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hp : CellII h f P) (hq : CellII h f Q) :
    minTriangleArea (halfSquareConfig h f P Q) < 31 / 598 := by
  by_contra! hmin
  have hm : threshold / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by
    unfold threshold
    linarith only [hmin]
  have hmP := hm.trans (min_anchor_le h f P Q).1
  have hmQ := hm.trans (min_anchor_le h f P Q).2
  obtain ⟨hfloor, bfloor⟩ := central_parameter_floors hh hh1 hf hf1 hP hQ hm hp hq
  let m := min h (1 - f)
  have hm0 : 407 / 500 < m := lt_min hfloor bfloor
  have hm1 : m < 1 := (min_le_left _ _).trans_lt hh1
  have hmT : threshold < m := by norm_num [threshold]; linarith only [hm0]
  obtain ⟨hPlo, hPhi⟩ := central_height hh hh1 hf hf1 hP hmP hp
  obtain ⟨hQlo, hQhi⟩ := central_height hh hh1 hf hf1 hQ hmQ hq
  have hw : heightCap m < 3 * threshold := heightCap_lt_three hm0 hm1
  have hm' := (min_swap h f P Q).symm ▸ hm
  have hE : sarea P Q (1, 1) ≠ 0 := ne_zero_of_abs_ge threshold_pos (abs_sarea_ge hm 4 5 1)
  have hA : sarea P Q (0, 0) ≠ 0 := ne_zero_of_abs_ge threshold_pos (abs_sarea_ge hm 4 5 0)
  have hbound :
      let S := 1 / h + 1 / (1 - f)
      let x := min (P.2 - P.1) (Q.2 - Q.1)
      threshold ≤ (1 - threshold * S) * x - (S - 1) * x ^ 2 := by
    rcases lt_or_gt_of_ne hA with hA | hA <;> rcases lt_or_gt_of_ne hE with hE | hE
    · exact (pair_II_II_same_sign_bounds h f threshold hh hh1 hf hf1 threshold_pos P Q hP hQ
        hm hp hq hA hE).1
    · exact (no_opposite_endpoints hm (hPhi.trans_lt hw) hQlo hA hE).elim
    · have hA' : sarea Q P (0, 0) < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hA
      have hE' : 0 < sarea Q P (1, 1) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hE
      exact (no_opposite_endpoints hm' (hQhi.trans_lt hw) hPlo hA' hE').elim
    · have hA' : sarea Q P (0, 0) < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hA
      have hE' : sarea Q P (1, 1) < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hE
      have hb := (pair_II_II_same_sign_bounds h f threshold hh hh1 hf hf1 threshold_pos Q P hQ hP
        hm' hq hp hA' hE').1
      simpa only [min_comm] using hb
  obtain ⟨_, _, _, _, _, _, h₁, h₂⟩ :=
    anchor_area_bounds h f threshold hh hh1 hf hf1 threshold_pos P hP hmP
  have hS : 1 / m + m / (m - threshold) ≤ 1 / h + 1 / (1 - f) := by
    rcases le_total h (1 - f) with hle | hle
    · change 1 / min h (1 - f) + min h (1 - f) / (min h (1 - f) - threshold) ≤ _
      rw [min_eq_left hle]
      have hz : threshold ≤ h * (1 - (1 - f)) := by rw [sub_sub_cancel]; exact h₁
      exact add_le_add le_rfl (reciprocal_bound (hmT.trans_le (min_le_left _ _))
        (sub_pos.mpr hf1) hz)
    · change 1 / min h (1 - f) + min h (1 - f) / (min h (1 - f) - threshold) ≤ _
      rw [min_eq_right hle]
      have hz : threshold ≤ (1 - f) * (1 - h) := by rwa [mul_comm]
      rw [add_comm (1 / h)]
      exact add_le_add le_rfl (reciprocal_bound (hmT.trans_le (min_le_right _ _)) hh hz)
  let x := min (P.2 - P.1) (Q.2 - Q.1)
  have hx : 0 < x := threshold_pos.trans_le (le_min hPlo hQlo)
  have hxW : x ≤ heightCap m := (min_le_left _ _).trans hPhi
  refine sharp_scalar hm0 hm1 hS hx hxW ?_
  change threshold ≤ (1 - threshold * (1 / h + 1 / (1 - f))) * x -
    (1 / h + 1 / (1 - f) - 1) * x ^ 2 at hbound
  rw [mul_comm x]
  exact hbound

end Heilbronn.Ten.EndpointCentral
