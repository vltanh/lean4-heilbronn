module

public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle
public import Heilbronn.Ten.Corners.EndpointCentral

/-!
# Support inequalities for occupied quadrilaterals

Sections 1–3 of QUADRILATERAL_SUPPORT.md. Positive area difference gives
the supporting triangle over AB. The inequalities cover every sign.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralSupport

open Nine.QuadrilateralHull (ConvexQuad InQuad)
open Nine.TypeII (kEnd min_le_of_support sixPoint_support_case)

private structure SupportApex (A B C D : Point) where
  apex : Point
  positive : 0 < sarea A B apex
  area : sarea A B apex = (sarea A B C * sarea A B D) /
    (sarea A B D - sarea A C D)
  left : D ∈ openSegment ℝ A apex
  right : C ∈ openSegment ℝ B apex
  onLeft : sarea apex A D = 0
  onRight : sarea B apex C = 0
  contains : ∀ {P : Point}, InQuad P A B C D → P ∈ convexHull ℝ ({A, B, apex} : Set Point)

private theorem supportApex {A B C D : Point} (hq : ConvexQuad A B C D)
    (hd : 0 < sarea A B D - sarea A C D) : Nonempty (SupportApex A B C D) := by
  let X := sarea A B C
  let Y := sarea A B D
  let Δ := Y - sarea A C D
  have hΔ : 0 < Δ := hd
  have hx : 0 < X := hq.1
  have hy : 0 < Y := by
    dsimp [Y]
    rw [sarea_cycle]
    exact hq.2.2.2
  have heX : X - Δ = sarea B C D := by dsimp [X, Δ, Y]; unfold sarea; ring
  have heY : Y - Δ = sarea A C D := by dsimp [Δ]; ring
  have hx₁ : Δ < X := sub_pos.mp (heX.symm ▸ hq.2.1)
  have hy₁ : Δ < Y := by
    apply sub_pos.mp
    rw [heY, ← sarea_cycle]
    exact hq.2.2.1
  let R : Point := (A.1 + (X / Δ) * (D.1 - A.1), A.2 + (X / Δ) * (D.2 - A.2))
  have hR : R = (B.1 + (Y / Δ) * (C.1 - B.1), B.2 + (Y / Δ) * (C.2 - B.2)) := by
    ext
    · dsimp [R]
      field_simp
      dsimp [X, Δ, Y]
      unfold sarea
      ring
    · dsimp [R]
      field_simp
      dsimp [X, Δ, Y]
      unfold sarea
      ring
  have eA (P : Point) : sarea R A P = (X / Δ) * sarea D A P := by dsimp [R, sarea]; ring
  have eB (P : Point) : sarea B R P = (Y / Δ) * sarea B C P := by rw [hR]; dsimp [sarea]; ring
  have eR : sarea A B R = X * Y / Δ := by
    dsimp [R, Y, sarea]
    ring
  have hRpos : 0 < sarea A B R := by rw [eR]; positivity
  refine ⟨⟨R, hRpos, eR, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hFraction : Δ / X < 1 := (div_lt_iff₀ hx).2 (by simpa using hx₁)
    refine ⟨1 - Δ / X, Δ / X, sub_pos.mpr hFraction, div_pos hΔ hx, by ring, ?_⟩
    ext <;> simp [R] <;> field_simp <;> ring
  · have hFraction : Δ / Y < 1 := (div_lt_iff₀ hy).2 (by simpa using hy₁)
    refine ⟨1 - Δ / Y, Δ / Y, sub_pos.mpr hFraction, div_pos hΔ hy, by ring, ?_⟩
    rw [hR]
    ext <;> simp <;> field_simp <;> ring
  · rw [eA, sarea_self₁₃, mul_zero]
  · rw [eB, sarea_self₂₃, mul_zero]
  · intro P hP
    refine mem_convexHull_of_sarea hRpos ?_ ?_ hP.1.le
    · rw [eB]
      exact mul_nonneg (div_nonneg hy.le hΔ.le) hP.2.1.le
    · rw [eA]
      exact mul_nonneg (div_nonneg hx.le hΔ.le) hP.2.2.2.le

private theorem automatic {A B C D : Point} {s q : ℝ} (hquad : ConvexQuad A B C D)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hdelta : sarea A B D - sarea A C D ≤ 0) :
    q * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D := by
  have hY : 0 ≤ sarea A B D := by rw [sarea_cycle]; exact hquad.2.2.2.le
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq hs) hdelta).trans (mul_nonneg hquad.1.le hY)

/-- A quadrilateral containing one actual point has support multiplier 29/5. -/
theorem one_support {A B C D P : Point} {s : ℝ} (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hm : s / 2 ≤ minTriangleArea ![A, B, D, C, P]) :
    (29 / 5) * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D := by
  rcases le_or_gt (sarea A B D - sarea A C D) 0 with hd | hd
  · exact automatic hq hs.le (by norm_num) hd
  obtain ⟨R⟩ := supportApex hq hd
  have hminpos := (show 0 < s / 2 by positivity).trans_le hm
  have hv := min_le_of_support ⟨R.positive, R.left, R.right, R.contains hP⟩ hminpos
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hroot : 0 < 3 + 2 * Real.sqrt 2 := by positivity
  have hinv : (3 + 2 * Real.sqrt 2) * kEnd = 1 := by
    unfold kEnd
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (hm.trans hv) hroot.le
  have e : (3 + 2 * Real.sqrt 2) * (kEnd * (sarea A B R.apex / 2)) = sarea A B R.apex / 2 := by
    rw [← mul_assoc, hinv, one_mul]
  rw [e] at h
  have hbound : (29 / 5) * s ≤ sarea A B R.apex := by
    nlinarith only [h, mul_lt_mul_of_pos_right hsqrt hs]
  rw [R.area] at hbound
  exact (le_div_iff₀ hd).mp hbound

/-- A quadrilateral containing two actual points has support multiplier 9. -/
theorem two_support {A B C D P Q : Point} {s : ℝ} (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D)
    (hm : s / 2 ≤ minTriangleArea ![A, B, D, C, P, Q]) :
    9 * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D := by
  rcases le_or_gt (sarea A B D - sarea A C D) 0 with hd | hd
  · exact automatic hq hs.le (by norm_num) hd
  obtain ⟨R⟩ := supportApex hq hd
  have hY : 0 < sarea A B D := by rw [sarea_cycle]; exact hq.2.2.2
  have hADC : sarea A D C < 0 := by rw [sarea_swap₁₃]; exact neg_neg_of_pos hq.2.2.1
  have hADP : sarea A D P < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hP.2.2.2
  have hADQ : sarea A D Q < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hQ.2.2.2
  have h := sixPoint_support_case R.positive hY (R.onLeft.ge) hq.1 (R.onRight.ge)
    hP.1 hQ.1 hADC hADP hADQ hq.2.1 hP.2.1 hQ.2.1
  have he : triangleArea A B R.apex = sarea A B R.apex / 2 := by
    rw [triangleArea_eq, abs_of_pos R.positive]
  rw [he, R.area] at h
  apply (le_div_iff₀ hd).mp
  have hbound := hm.trans h
  linarith only [hbound, hs]

/-- The six-point endpoint bound supplies the support multiplier 1142/125. -/
theorem two_support_refined {A B C D P Q : Point} {s : ℝ} (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D)
    (hm : s / 2 ≤ minTriangleArea ![A, B, D, C, P, Q]) :
    (1142/125) * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D := by
  rcases le_or_gt (sarea A B D - sarea A C D) 0 with hd | hd
  · exact automatic hq hs.le (by norm_num) hd
  obtain ⟨R⟩ := supportApex hq hd
  have hY : 0 < sarea A B D := by rw [sarea_cycle]; exact hq.2.2.2
  have hADC : sarea A D C < 0 := by rw [sarea_swap₁₃]; exact neg_neg_of_pos hq.2.2.1
  have hADP : sarea A D P < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hP.2.2.2
  have hADQ : sarea A D Q < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hQ.2.2.2
  have h := sixPoint_support_case R.positive hY (R.onLeft.ge) hq.1 (R.onRight.ge)
    hP.1 hQ.1 hADC hADP hADQ hq.2.1 hP.2.1 hQ.2.1
  have he : triangleArea A B R.apex = sarea A B R.apex / 2 := by
    rw [triangleArea_eq, abs_of_pos R.positive]
  rw [he, R.area] at h
  apply (le_div_iff₀ hd).mp
  have hbound := hm.trans h
  linarith only [hbound, hs]

/-- Support with independent area floors for the two opposite triangles. -/
theorem opposite_areas_core {A B C D : Point} {s q k l : ℝ}
    (hs : 0 < s) (hq : ConvexQuad A B C D) (hq₀ : 0 ≤ q) (hk : 0 < k)
    (hdisc : (q - k - l)^2 ≤ 4 * k * l)
    (hZ : k * s ≤ sarea A C D) (hW : l * s ≤ sarea B C D) :
    q * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D := by
  rcases le_or_gt (sarea A B D - sarea A C D) 0 with hd | hd
  · exact automatic hq hs.le hq₀ hd
  let Δ := sarea A B D - sarea A C D
  have hΔ : 0 < Δ := hd
  have e : sarea A B C = sarea B C D + Δ := by dsimp [Δ]; unfold sarea; ring
  have hY : sarea A B D = sarea A C D + Δ := by dsimp [Δ]; ring
  have he : sarea A B C * sarea A B D = (sarea B C D + Δ) * (sarea A C D + Δ) := by rw [e, hY]
  have hlo : (l * s + Δ) * (k * s + Δ) ≤ sarea A B C * sarea A B D := by
    rw [he]
    exact mul_le_mul (add_le_add_left hW _) (add_le_add_left hZ _) (add_nonneg (mul_nonneg hk.le hs.le) hΔ.le)
      (add_nonneg hq.2.1.le hΔ.le)
  have hP : l * k * s^2 + Δ^2 ≥ (q - k - l) * s * Δ := by
    have hm := mul_le_mul_of_nonneg_left hdisc (sq_nonneg s)
    have hsq := sq_nonneg (2 * Δ - (q - k - l) * s)
    nlinarith only [hm, hsq]
  apply le_trans _ hlo
  nlinarith only [hP]

/-- With a point in one of the two opposite triangles, the multiplier is 149/20. -/
theorem one_opposite_support {A B C D : Point} {s : ℝ} (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hZ : 3 * s ≤ sarea A C D ∧ s ≤ sarea B C D ∨ s ≤ sarea A C D ∧ 3 * s ≤ sarea B C D) :
    (149 / 20) * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D := by
  rcases hZ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact opposite_areas_core (k := 3) (l := 1) hs hq (by norm_num) (by norm_num)
      (by norm_num) h₁ (by simpa using h₂)
  · exact opposite_areas_core (k := 1) (l := 3) hs hq (by norm_num) (by norm_num)
      (by norm_num) (by simpa using h₁) h₂

/-- With a point in each opposite triangle, the multiplier is 12. -/
theorem both_opposite_support {A B C D : Point} {s : ℝ} (hs : 0 < s) (hq : ConvexQuad A B C D)
    (hZ : 3 * s ≤ sarea A C D) (hW : 3 * s ≤ sarea B C D) :
    12 * s * (sarea A B D - sarea A C D) ≤ sarea A B C * sarea A B D :=
  opposite_areas_core hs hq (by norm_num) (by norm_num) (by norm_num) hZ hW

/-- Both occupants in the overlap of the support triangles give multiplier 299/31. -/
theorem two_central_support {A B C D P Q : Point} {s : ℝ} (hs : 0 < s)
    (hq : ConvexQuad A B C D) (hP : InQuad P A B C D) (hQ : InQuad Q A B C D)
    (p₁ : InTriangle P A B C) (p₂ : InTriangle P A B D)
    (q₁ : InTriangle Q A B C) (q₂ : InTriangle Q A B D)
    (hm : s/2 ≤ minTriangleArea ![A,B,D,C,P,Q]) :
    (299/31) * s * (sarea A B D-sarea A C D) ≤ sarea A B C*sarea A B D := by
  rcases le_or_gt (sarea A B D-sarea A C D) 0 with hd | hd
  · exact automatic hq hs.le (by norm_num) hd
  obtain ⟨R⟩ := supportApex hq hd
  obtain ⟨a,b,c,d,e,g,hdet,hmap⟩ := Nine.TypeII.hsMap_affine A B R.apex R.positive.ne'
  obtain ⟨h,hh,hh₁,hH⟩ := Nine.TypeII.hsMap_of_openSegment_UW (V := B) R.positive R.left
  obtain ⟨f,hf,hf₁,hF⟩ := Nine.TypeII.hsMap_of_openSegment_VW (U := A) R.positive R.right
  let M := Nine.TypeII.hsMap A B R.apex
  have hA : M A = Nine.TypeII.hsA := Nine.TypeII.hsMap_U R.positive.ne'
  have hB : M B = Nine.TypeII.hsE := Nine.TypeII.hsMap_V R.positive.ne'
  have eM (X Y Z : Point) : sarea (M X) (M Y) (M Z) = (1/sarea A B R.apex)*sarea X Y Z := by
    dsimp [M]
    rw [← hmap,← hmap,← hmap,sarea_affineMap,hdet]
  have hM : 0 < 1/sarea A B R.apex := one_div_pos.mpr R.positive
  have cell {X : Point} (hX : InQuad X A B C D)
      (h₁ : InTriangle X A B C) (h₂ : InTriangle X A B D) :
      Nine.OppositeCorners.CellII h f (M X) := by
    refine ⟨?_,?_,?_⟩
    · change sarea Nine.TypeII.hsA (Nine.TypeII.hsF f) (M X) < 0
      rw [← hA,← show M C = Nine.TypeII.hsF f from hF,eM,sarea_swap₁₂ C A]
      exact mul_neg_of_pos_of_neg hM (neg_neg_of_pos h₁.2.2)
    · change 0 < sarea Nine.TypeII.hsE (Nine.TypeII.hsH h) (M X)
      rw [← hB,← show M D = Nine.TypeII.hsH h from hH,eM]
      exact mul_pos hM h₂.2.1
    · change sarea (Nine.TypeII.hsH h) (Nine.TypeII.hsF f) (M X) < 0
      rw [← show M D = Nine.TypeII.hsH h from hH,← show M C = Nine.TypeII.hsF f from hF,eM,
        sarea_swap₁₂ C D]
      exact mul_neg_of_pos_of_neg hM (neg_neg_of_pos hX.2.2.1)
  have hp' := Nine.TypeII.hsMap_mem_halfSquare R.positive (R.contains hP)
  have hq' := Nine.TypeII.hsMap_mem_halfSquare R.positive (R.contains hQ)
  have hm' := EndpointCentral.minTriangleArea_lt hh hh₁ hf hf₁ hp' hq'
    (cell hP p₁ p₂) (cell hQ q₁ q₂)
  have cfg : affineMap a b c d e g ∘ ![A,B,D,C,P,Q] = Nine.OppositeCorners.halfSquareConfig h f (M P) (M Q) := by
    funext i
    fin_cases i
    · exact (hmap A).trans hA
    · exact (hmap B).trans hB
    · exact (hmap D).trans hH
    · exact (hmap C).trans hF
    · exact hmap P
    · exact hmap Q
  rw [← cfg,minTriangleArea_affineMap,hdet,abs_of_pos hM] at hm'
  have hh' : (s/2) / sarea A B R.apex < 31/598 := by
    rw [div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul_of_nonneg_left hm hM.le).trans_lt hm'
  have hrate := (div_lt_iff₀ R.positive).mp hh'
  rw [R.area] at hrate
  have hb : (299/31)*s < sarea A B C*sarea A B D/(sarea A B D-sarea A C D) := by
    linarith only [hrate]
  exact ((lt_div_iff₀ hd).mp hb).le

end Heilbronn.Ten.QuadrilateralSupport
