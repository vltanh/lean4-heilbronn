module

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Box
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-! Nonnegativity of the affine and occupancy factors in both rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Nine.TypeII (endpointTriangleTheorem kEnd)
open Nine.QuadrilateralHull (InQuad quadArea)
open SignTrace Cert.Expr Cover

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => vertices a h b c d e f G O P
local notation "z" => physical a h b c d e f G O P
local notation "s" => (93 / 1000 : ℝ)

theorem Setting.lower_floor (S : Setting a h b c d e f G O P) : (29/5)*s ≤ h*c := by
  obtain ⟨⟨ha,hah,_,hb,hbc,_,_,_,_,_,_⟩,_,_⟩ := S.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hhC : 0 < sarea (c,0) (0,h) (0,0) := by simp [sarea]; positivity
  have contains (T : Point) (hx : 0 ≤ T.1) (hy : 0 ≤ T.2) (hd : 0 ≤ sarea (c,0) (0,h) T) :
      T ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) := by
    apply mem_convexHull_of_sarea hhC _ _ hd
    · simp [sarea]
      exact mul_nonneg hh.le hx
    · simp [sarea]
      exact mul_nonneg hc.le hy
  have hA := contains (0,a) le_rfl ha.le (by
    simp [sarea]
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hah.le)])
  have hB := contains (b,0) hb.le le_rfl (by
    simp [sarea]
    nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hbc.le)])
  have hG := contains G S.G_open.1.le S.G_open.2.2.1.le S.lower.2.2.2.le
  let sel : Fin 5 → Fin 10 := ![3,1,0,2,7]
  have hm : 93 / 2000 ≤ minTriangleArea ![(c,0),(0,h),(0,a),(b,0),G] :=
    min_sub S.minimum _ sel (by decide) (by decide) (fun i => by fin_cases i <;> simp [sel,sevenConfig])
  have he := endpointTriangleTheorem _ _ _ _ _ _ hA hB hG
  have ht : triangleArea (c,0) (0,h) (0,0) = h*c/2 := by
    rw [triangleArea_eq,abs_of_pos hhC]
    simp [sarea]
  rw [ht] at he
  have hr : (140/99 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hk : kEnd ≤ 5/29 := by unfold kEnd; linarith only [hr]
  linarith only [he,hm,mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ h*c/2)]

private theorem quad_clearance (S : Setting a h b c d e f G O P) (j : Fin 10)
    (hj : j = 5 ∨ j = 7 ∨ j = 8) :
    s/2 ≤ minTriangleArea ![V 2,V 3,V 4,V j.val,V 9] := by
  let selection : Fin 5 → Fin 10 := ![2,3,4,j,9]
  have hsel : Function.Injective selection := by rcases hj with rfl | rfl | rfl <;> decide
  have hm : s/2 ≤ minTriangleArea (sevenConfig a h b c d e f G O P) := by
    norm_num at *
    exact S.minimum
  apply min_sub hm _ (indexOrder ∘ selection) (by decide) (indexOrder_injective.comp hsel)
  intro i
  fin_cases i <;> simp [selection,vertices,indexOrder,sevenConfig,j.isLt]

theorem Setting.quad_floor (S : Setting a h b c d e f G O P) {j : ℕ}
    (hj : j = 5 ∨ j = 7 ∨ j = 8)
    (hE : 0 < sarea (V 4) (V j) (V 9)) (hC : 0 < sarea (V j) (V 2) (V 9)) :
    (24/5)*s ≤ sarea (V 2) (V 3) (V 4) + sarea (V 2) (V 4) (V j) := by
  have hJ : j < 10 := by omega
  have ht : InQuad (V 9) (V 2) (V 3) (V 4) (V j) := by
    refine ⟨?_,?_,hE,hC⟩
    · simpa [vertices,indexOrder,sevenConfig] using S.ear.1
    · simpa [vertices,indexOrder,sevenConfig] using S.ear.2.1
  have hh := QuadrilateralOccupancy.oneInteriorPoint (by norm_num : 0 < s) ht
    (quad_clearance S ⟨j,hJ⟩ (by
      rcases hj with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)))
  have hs : (7/5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold quadArea at hh
  linarith only [hh,hs]

theorem Setting.affine_nonneg (S : Setting a h b c d e f G O P) (i : ℕ) (hi : i < 36) :
    0 ≤ (affineFactor i).eval (unitCoordinates z) := by
  by_cases hsmall : i < 26
  · unfold affineFactor
    rw [ite_eq_left hsmall]
    by_cases he : i % 2 = 0
    · simpa [he,sub_nonneg] using (S.box (i/2)).1
    · simpa [he,sub_nonneg] using (S.box (i/2)).2
  have B := boundaryBounds_of_min S.anchors S.minimum
  obtain ⟨⟨_,ha,_,hb,hbc,hc,_,hd,_,hbf,hfc⟩,he,_⟩ := S.anchors
  obtain ⟨_,hABH,_,hCDE,_⟩ := S.ears
  have hL : s ≤ h-a := hABH.trans (by
    simpa using mul_le_mul_of_nonneg_right (hbc.trans hc).le (sub_nonneg.mpr ha.le))
  have hR : s ≤ e-d := hCDE.trans (by
    simpa using mul_le_mul_of_nonneg_right (show 1-c ≤ 1 by linarith only [hb,hbc]) (sub_nonneg.mpr hd.le))
  have hi' : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
      i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [affineFactor,physical,σ]
  all_goals linarith only [hL,hR,B.leftSpan,B.rightSpan,B.bottomLower,B.bottomUpper,hbf,hfc,S.height,he]

end
end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
