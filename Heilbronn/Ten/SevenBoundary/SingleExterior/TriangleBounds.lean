module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

/-! Doubled-area bounds for hull triangles and four consecutive hull vertices. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open Nine.QuadrilateralHull (ConvexQuad quadArea)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)

theorem triangle_le_quad {A B C D : Point} (h : ConvexQuad A B C D) :
    sarea A B C ≤ 2*quadArea A B C D ∧ sarea A B D ≤ 2*quadArea A B C D ∧
      sarea A C D ≤ 2*quadArea A B C D ∧ sarea B C D ≤ 2*quadArea A B C D := by
  have h₁ := h.1
  have h₂ := h.2.1
  have h₃ := h.2.2.1
  have h₄ := h.2.2.2
  rw [sarea_cycle A C D] at h₃
  rw [sarea_cycle B D A,sarea_cycle A B D] at h₄
  have he : sarea A B C+sarea A C D = sarea A B D+sarea B C D := by unfold sarea; ring
  unfold quadArea
  exact ⟨by linarith only [h₃],by linarith only [he,h₂],by linarith only [h₁],
    by linarith only [he,h₄]⟩

theorem convex_quad_of_cyclic (S : Setting a h b c d e f G O P) (q : Fin 4 → Fin 8)
    (ho : ∀ i j k : Fin 4, i < j → j < k →
      (q i < q j ∧ q j < q k) ∨ (q j < q k ∧ q k < q i) ∨ (q k < q i ∧ q i < q j)) :
    ConvexQuad (V (q 0)) (V (q 1)) (V (q 2)) (V (q 3)) := by
  have ha := Metric.cyclic_pos S (ho 0 1 2 (by decide) (by decide))
  have hb := Metric.cyclic_pos S (ho 1 2 3 (by decide) (by decide))
  have hc := Metric.cyclic_pos S (ho 0 2 3 (by decide) (by decide))
  have hd := Metric.cyclic_pos S (ho 0 1 3 (by decide) (by decide))
  refine ⟨ha,hb,?_,?_⟩
  · simpa only [sarea_cycle (V (q 0)) (V (q 2)) (V (q 3))] using hc
  · rw [sarea_cycle (V (q 1)) (V (q 3)) (V (q 0)),sarea_cycle (V (q 0)) (V (q 1)) (V (q 3))]
    exact hd

theorem lower_left_quad_le (S : Setting a h b c d e f G O P) :
    2*quadArea (V 7) (V 0) (V 1) (V 2) ≤ (1-s)^2 := by
  obtain ⟨⟨ha,_,_,hbp,hbc,_⟩,_,_⟩ := S.anchors
  have hb := Metric.box S
  have hh : h ≤ 1-s := by simpa [Metric.high,Metric.physical,Metric.hMax,Metric.σ] using (hb 7).2
  have hc : c ≤ 1-s := by
    have hu : c ≤ 1-(Metric.ell : ℝ) := by simpa [Metric.high,Metric.physical] using (hb 2).2
    norm_num [Metric.ell] at hu
    linarith only [hu]
  have he : 2*quadArea (V 7) (V 0) (V 1) (V 2) = h*c-a*b := by
    simp [quadArea,capHull,sarea]
    ring
  have hprod := mul_le_mul hh hc (hbp.trans hbc).le (by norm_num : (0 : ℝ) ≤ 1-s)
  rw [he,pow_two]
  linarith only [hprod,mul_nonneg ha.le hbp.le]

theorem upper_left_quad_le (S : Setting a h b c d e f G O P) :
    2*quadArea (V 5) (V 6) (V 7) (V 0) ≤ (1-s)^2 := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,_,_,_,hbf,_⟩,_,_⟩ := S.anchors
  have hB := Metric.box S
  have hf : f ≤ 1-s := by
    have hu : f ≤ 1-(Metric.ell : ℝ) := by simpa [Metric.high,Metric.physical] using (hB 5).2
    norm_num [Metric.ell] at hu
    linarith only [hu]
  have ha' : s ≤ a := by
    have hl : (Metric.eta : ℝ) ≤ a := (hB 0).1
    norm_num [Metric.eta] at hl
    linarith only [hl]
  have hprod := mul_le_mul hf (show 1-a ≤ 1-s by linarith only [ha'])
    (sub_nonneg.mpr (hah.trans hh).le) (by norm_num : (0 : ℝ) ≤ 1-s)
  have he : 2*quadArea (V 5) (V 6) (V 7) (V 0) = f*(G.2-a)-G.1*(1-h) := by
    simp [quadArea,capHull,sarea]
    ring
  rw [he,pow_two]
  linarith only [hprod,mul_nonneg (hb.trans_le hbf).le (sub_nonneg.mpr S.G_open.2.2.2.le),
    mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le)]

theorem lower_right_quad_lt (S : Setting a h b c d e f G O P) :
    2*quadArea (V 1) (V 2) (V 3) (V 4) < 9*s := by
  obtain ⟨⟨_,_,_,_,_,hc,hd,_,_,_,_⟩,_,_⟩ := S.anchors
  have he : 2*quadArea (V 1) (V 2) (V 3) (V 4) = e*(1-b)-d*(1-c) := by
    simp [quadArea,capHull,sarea]
    ring
  rw [he]
  linarith only [Metric.bottom_right_area_lt S,mul_nonneg hd.le (sub_nonneg.mpr hc.le)]

theorem upper_right_quad_lt (S : Setting a h b c d e f G O P) :
    2*quadArea (V 3) (V 4) (V 5) (V 6) < 9*s := by
  obtain ⟨⟨_,_,_,hb,_,hc,_,_,he,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hw : 2*quadArea (V 3) (V 4) (V 5) (V 6) = (1-d)*(1-G.1)+(1-f)*(e-G.2) := by
    simp [quadArea,capHull,sarea]
    ring
  have hf := hfc.trans_lt hc
  have hz := S.G_open.2.2.2
  have hsub : (e-G.2)*(f-G.1) ≤ (1-G.2)*(1-G.1) := by
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right he.le G.2) (sub_nonneg.mpr hgf.le)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hf.le G.1) (sub_nonneg.mpr hz.le))
  have hv := mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hf.le)
  have hcap := Metric.top_right_area_lt S
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hgf.le)
  rw [hw]
  linarith only [hcap,hv]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
