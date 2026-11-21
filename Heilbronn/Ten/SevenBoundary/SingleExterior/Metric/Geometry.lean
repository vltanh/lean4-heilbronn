module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Box
public import Heilbronn.Ten.Hulls.PentagonSupport

/-! Every common factor is supplied by an actual octagon triangle or support. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

open SameUpperCap (capHull)
open Cert Cert.Expr

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)

theorem eval_point (i : Fin 8) :
    ((point i.val).1.eval (unitCoordinates u), (point i.val).2.eval (unitCoordinates u)) = V i := by
  fin_cases i <;> simp [point,physical,capHull]

theorem eval_tri (i j k : Fin 8) :
    (tri i.val j.val k.val).eval (unitCoordinates u) = sarea (V i) (V j) (V k) := by
  rw [← eval_point i, ← eval_point j, ← eval_point k]
  simp [tri,esarea,sarea]

theorem cyclic_pos (S : Setting a h b c d e f G O P) {i j k : Fin 8}
    (ho : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) :
    0 < sarea (V i) (V j) (V k) := by
  rcases ho with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact S.hull_convex i j k a b
  · simpa only [sarea_cycle (V i) (V j) (V k)] using S.hull_convex j k i a b
  · rw [sarea_cycle (V k) (V i) (V j)]
    exact S.hull_convex k i j a b

theorem pentagon_product (S : Setting a h b c d e f G O P) (t : Fin 5 → Fin 8)
    (ht : Function.Injective t)
    (ho : ∀ i j k : Fin 5, i < j → j < k →
      (t i < t j ∧ t j < t k) ∨ (t j < t k ∧ t k < t i) ∨ (t k < t i ∧ t i < t j)) :
    11*s*(sarea (V (t 0)) (V (t 1)) (V (t 4))-sarea (V (t 0)) (V (t 1)) (V (t 3))) ≤
      sarea (V (t 0)) (V (t 1)) (V (t 4))*sarea (V (t 0)) (V (t 3)) (V (t 4)) := by
  let T : Fin 5 → Point := ![V (t 0),V (t 1),V (t 2),V (t 3),V (t 4)]
  have hT (i : Fin 5) : T i = V (t i) := by fin_cases i <;> rfl
  have hc : IsConvexPolygon T := by
    intro i j k hi hj
    rw [hT,hT,hT]
    exact cyclic_pos S (ho i j k hi hj)
  have hm : 93/2000 ≤ minTriangleArea T :=
    min_sub (threshold_lt_Astar.le.trans S.clearance) T (hullIndex ∘ t) (by decide)
      (hullIndex_injective.comp ht) (fun i => (hT i).trans (hullIndex_spec (t i)))
  apply PentagonSupport.product_bound (by norm_num : 0 < s) hc
  norm_num
  exact hm

theorem five_support_factors (S : Setting a h b c d e f G O P) :
    0 ≤ f*(1-e)+(1-f)*(1-a-11*s) ∧
    0 ≤ e*(1-f)+(1-e)*(1-b-11*s) ∧
    0 ≤ G.1*(h-d)+G.2-h-11*s*G.1 ∧
    0 ≤ (h-11*s)*(1-c)+d*c ∧
    0 ≤ (e-11*s)*b+a*(1-b) := by
  obtain ⟨⟨_,hah,_,_,hbc,_,_,hde,_,_,_⟩,_,_⟩ := S.anchors
  have ht₁ := pentagon_product S ![4,5,6,7,0] (by decide) (by decide +kernel)
  have ht₂ := pentagon_product S ![1,2,3,4,5] (by decide) (by decide +kernel)
  have ht₃ := pentagon_product S ![3,4,5,6,7] (by decide) (by decide +kernel)
  have ht₄ := pentagon_product S ![7,0,1,2,3] (by decide) (by decide +kernel)
  have ht₅ := pentagon_product S ![0,1,2,3,4] (by decide) (by decide +kernel)
  simp [capHull,sarea] at ht₁ ht₂ ht₃ ht₄ ht₅
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact nonneg_of_mul_nonneg_right
      (show 0 ≤ (h-a)*(f*(1-e)+(1-f)*(1-a-11*s)) by nlinarith only [ht₁]) (sub_pos.mpr hah)
  · exact nonneg_of_mul_nonneg_right
      (show 0 ≤ (c-b)*(e*(1-f)+(1-e)*(1-b-11*s)) by nlinarith only [ht₂]) (sub_pos.mpr hbc)
  · exact nonneg_of_mul_nonneg_right
      (show 0 ≤ (e-d)*(G.1*(h-d)+G.2-h-11*s*G.1) by nlinarith only [ht₃]) (sub_pos.mpr hde)
  · exact nonneg_of_mul_nonneg_right
      (show 0 ≤ (h-a)*((h-11*s)*(1-c)+d*c) by nlinarith only [ht₄]) (sub_pos.mpr hah)
  · exact nonneg_of_mul_nonneg_right
      (show 0 ≤ (e-d)*((e-11*s)*b+a*(1-b)) by nlinarith only [ht₅]) (sub_pos.mpr hde)

theorem affine_nonneg (S : Setting a h b c d e f G O P) (i : Fin 31)
    (hh : i = 30 → h ≤ e) : 0 ≤ (affineExpr i.val).eval (unitCoordinates u) := by
  have B := boundaryBounds_of_min S.anchors (threshold_lt_Astar.le.trans S.clearance)
  obtain ⟨⟨ha,hah,h₁,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,hae,hdh⟩ := S.anchors
  by_cases hi : i.val < 18
  · unfold affineExpr
    rw [ite_eq_left hi]
    rcases em (i.val % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((box S (i.val/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((box S (i.val/2)).2)
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hab := S.hull_area 0 1 7 (by decide) (by decide)
  have hcd := S.hull_area 2 3 4 (by decide) (by decide)
  have hfg := S.hull_area 5 6 7 (by decide) (by decide)
  simp [capHull,sarea] at hab hcd hfg
  have hleft : s ≤ h-a := by
    nlinarith only [hab,mul_nonneg (sub_nonneg.mpr (hbc.trans hc).le) (sub_nonneg.mpr hah.le)]
  have hright : s ≤ e-d := by
    nlinarith only [hcd,mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hde.le)]
  have hheight : s ≤ G.2-h := by
    have hp : 0 < (G.2-h)*f := by
      nlinarith only [hfg,mul_nonneg S.G_open.1.le (sub_nonneg.mpr h₁.le)]
    have hz := pos_of_mul_pos_left hp (hb.le.trans hbf)
    nlinarith only [hfg,mul_nonneg S.G_open.1.le (sub_nonneg.mpr h₁.le),
      mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) hz.le]
  have hiw := i.isLt
  rcases i with ⟨i,hiw⟩
  change ¬ i < 18 at hi
  interval_cases i <;> norm_num [affineExpr,physical,σ] at * <;>
    first | linarith only [hleft,B.leftSpan,hright,B.rightSpan,B.bottomLower,B.bottomUpper,hbf,hfc,hgf,
      hae,hdh,hheight] | linarith only [hh]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
