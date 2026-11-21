module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerCuts

/-! The lower ears and the shared lower central-strip inequalities. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "P" => X 0

theorem Setting.lower_support_cost (S : Setting a h b c e f X) : (1457/250)*s ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have ht : 0 < sarea (c,0) (0,h) (0,0) := by
    unfold sarea
    nlinarith only [mul_pos hh hc]
  have hA : (0,a) ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea ht (by simp [sarea]) (by simp [sarea]; positivity)
      (by unfold sarea; nlinarith only [mul_pos hc (sub_pos.mpr hah)])
  have hB : (b,0) ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea ht (by simp [sarea]; positivity) (by simp [sarea])
      (by unfold sarea; nlinarith only [mul_pos hh (sub_pos.mpr hbc)])
  have hP : P ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea ht
      (by unfold sarea; nlinarith only [mul_nonneg hh.le (S.free_open 0).1.le])
      (by unfold sarea; nlinarith only [mul_nonneg hc.le (S.free_open 0).2.2.1.le]) S.lower.2.2.2.le
  have hm : 93/2000 ≤ minTriangleArea ![(c,0),(0,h),(0,a),(b,0),P] :=
    min_sub S.cloud_clearance _ ![2,5,0,1,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hbnd := Nine.TypeII.endpointTriangleTheorem _ _ _ _ _ _ hA hB hP
  rw [triangleArea_eq,abs_of_pos ht] at hbnd
  unfold sarea at hbnd
  have hcost : s ≤ Nine.TypeII.kEnd*(h*c) := by nlinarith only [hm,hbnd]
  have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hinv : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hsq]
  have hscale := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 3+2*Real.sqrt 2)
  rw [← mul_assoc,hinv,one_mul] at hscale
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hscale,hroot]

theorem Setting.lower_coordinate_sum (S : Setting a h b c e f X) {M : ℝ}
    (hcM : c ≤ M) (hhM : h ≤ M) : P.1+P.2 ≤ M-s/M := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hM := hh.trans_le hhM
  have hx := (S.free_open 0).1.le
  have hy := (S.free_open 0).2.2.1.le
  have hbudget := S.lower_clearances.2.2.1
  have hn := lt_min hh hc
  have hmin : 0 < min h c := hn
  have hleft := mul_le_mul_of_nonneg_right (min_le_left h c) hx
  have hright := mul_le_mul_of_nonneg_right (min_le_right h c) hy
  have hbound : h*c ≤ min h c*M := by
    rcases le_total h c with H | H
    · rw [min_eq_left H]
      exact mul_le_mul_of_nonneg_left hcM hh.le
    · rw [min_eq_right H,mul_comm h c]
      exact mul_le_mul_of_nonneg_left hhM hc.le
  have hprod : s ≤ min h c*(M-(P.1+P.2)) := by nlinarith only [hleft,hright,hbound,hbudget]
  have hd := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hprod) hmin.le
  have hclear := hprod.trans (mul_le_mul_of_nonneg_right ((min_le_left h c).trans hhM) hd.le)
  have he := (div_le_iff₀ hM).2 (show s ≤ (M-(P.1+P.2))*M by linarith only [hclear])
  linarith only [he]

theorem Setting.lower_ear_cost (S : Setting a h b c e f X) {U V k : ℝ}
    (hU : U ≤ a*(c-b)) (hV : V ≤ b*(h-a)) (hV₀ : 0 ≤ V)
    (hk : 0 ≤ k) (hsq : k^2 ≤ 4*U*V) : U+V+k ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hab := mul_nonneg ha.le hb.le
  have hj := mul_nonneg (sub_pos.mpr hah).le (sub_pos.mpr hbc).le
  have hm := mul_le_mul hU hV hV₀ (mul_nonneg ha.le (sub_pos.mpr hbc).le)
  have hcross : k ≤ a*b+(h-a)*(c-b) := le_of_sq_le_sq
    (by nlinarith only [hsq,hm,sq_nonneg (a*b-(h-a)*(c-b))]) (add_nonneg hab hj)
  nlinarith only [hU,hV,hcross]

theorem Setting.central_strip (S : Setting a h b c e f X)
    (hAC : 0 < sarea (0,a) (c,0) P) (hHB : 0 < sarea (0,h) (b,0) P) :
    s*(c+b) ≤ h*(c-b)*P.1 ∧ s*(h+a) ≤ c*(h-a)*P.2 ∧
    s*(3*h*c-a*c-b*h-a*b) ≤ (h*c)*(h-a)*(c-b) := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := S.anchors
  have hac := S.area_ge 0 2 6 (by decide) (by decide) (by decide) hAC.le
  have hhb := S.area_ge 5 1 6 (by decide) (by decide) (by decide) hHB.le
  obtain ⟨_,_,hbudget,_⟩ := S.lower_clearances
  norm_num [cloud,sarea] at hac hhb
  have hP : s*(c+b) ≤ h*(c-b)*P.1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hhb (hb.trans hbc).le,mul_le_mul_of_nonneg_left hbudget hb.le]
  have hQ : s*(h+a) ≤ c*(h-a)*P.2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hac (ha.trans hah).le,mul_le_mul_of_nonneg_left hbudget ha.le]
  have hd := (sub_pos.mpr hah).le
  have hj := (sub_pos.mpr hbc).le
  refine ⟨hP,hQ,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hP hd,mul_le_mul_of_nonneg_left hQ hj,
    mul_le_mul_of_nonneg_left hbudget (mul_nonneg hd hj)]

theorem central_coordinate_floor {h c b x u v w : ℝ}
    (hh : h ≤ u) (hc : c ≤ v) (hb : w ≤ b) (hw : 0 ≤ w) (hbu : b < c)
    (hu : 0 < u) (hx : 0 ≤ x) (hstrip : s*(c+b) ≤ h*(c-b)*x) :
    s*(v+w)/(u*(v-w)) ≤ x := by
  have hv : 0 ≤ v := hw.trans (hb.trans (hbu.le.trans hc))
  have hd : 0 < v-w := sub_pos.mpr (hb.trans_lt (hbu.trans_le hc))
  have hratio : (v+w)*(c-b) ≤ (c+b)*(v-w) := by
    nlinarith only [mul_le_mul_of_nonneg_left hb hv,mul_le_mul_of_nonneg_left hc hw]
  apply (div_le_iff₀ (mul_pos hu hd)).2
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hbu)).mp
  have h₁ := mul_le_mul_of_nonneg_left hratio (show 0 ≤ s by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hstrip hd.le
  have h₃ := mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hx hd.le) (sub_pos.mpr hbu).le)
  nlinarith only [h₁,h₂,h₃]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
