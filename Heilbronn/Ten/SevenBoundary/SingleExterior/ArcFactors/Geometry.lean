module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Geometry

/-! Geometric validation independent of the rational coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors

open Cert Cert.Expr Cover SignTrace
open SameUpperCap (capHull)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.Pentagon (hasSign labelsOK separate separate_sound)
open TopThreeFive (coordinates realPoint triangleOK quadOK tri_area tri_one_area tri_two_area quad_data spread_area)

local notation "s" => (93/1000 : ℝ)

def strongMesh (q : Quad) : Prop := q = (0,1,4,5) ∨ q = (2,3,6,7)

instance (q : Quad) : Decidable (strongMesh q) := by unfold strongMesh; infer_instance

def Factor.valid (affines : ℕ) (tb : List SFact) : Factor → Bool
  | .affine i => decide (i < affines)
  | .tri (a,b,c) sg => labelsOK [a,b,c] && hasSign tb (a,b,c) sg
  | .triOne t r => triangleOK tb t [r]
  | .triTwo t => triangleOK tb t [8,9]
  | .quadOne q p => OppositeCornerLine.quadOneOK tb q p
  | .quadBoth q => quadOK tb q
  | .spread (a,b,c,d) i j _ strong =>
    quadOK tb (a,b,c,d) && separate tb a c 8 9 && separate tb b d 8 9 &&
      decide ((i=a ∧ j=c) ∨ (i=b ∧ j=d)) && (!strong || decide (strongMesh (a,b,c,d)))
  | .occupiedEar e p => triangleOK tb e.triple [p]
  | .triangleCap t b => OppositeCornerLine.triangleCapOK t b
  | .chain t forY b => fiveChainOK t forY b
  | _ => true

theorem eval_point {C : ℕ → Expr} {x z : ℕ → ℝ} (hC : ∀ i, (C i).eval x = z i) (i : ℕ) :
    ((point C i).1.eval x,(point C i).2.eval x) = realPoint z i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [point,realPoint,hC]

@[simp] theorem eval_triangle {C : ℕ → Expr} {x z : ℕ → ℝ} (hC : ∀ i, (C i).eval x = z i) (t : Bracket) :
    (triangle C t).eval x = t.eval (realPoint z) := by
  unfold Bracket.eval
  rw [← eval_point hC t.1,← eval_point hC t.2.1,← eval_point hC t.2.2]
  simp [triangle,esarea,sarea]

@[simp] theorem eval_quad {C : ℕ → Expr} {x z : ℕ → ℝ} (hC : ∀ i, (C i).eval x = z i) (q : Quad) :
    (quad C q).eval x = 2*quadArea (realPoint z q.1) (realPoint z q.2.1)
      (realPoint z q.2.2.1) (realPoint z q.2.2.2) := by
  rcases q with ⟨a,b,c,d⟩
  simp [quad,eval_triangle hC,Bracket.eval,quadArea]
  ring

private theorem paired_budget {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hl : s ≤ p*q) (hh : s ≤ r*t) (hocc : 3*s ≤ p*q ∨ 3*s ≤ r*t) :
    (149/20)*s ≤ (p+r)*(q+t) := by
  have hprod : s*(3*s) ≤ (p*q)*(r*t) := by
    rcases hocc with he | he
    · have ht₀ := mul_le_mul he hh (by norm_num : 0 ≤ s) (mul_nonneg hp hq)
      nlinarith only [ht₀]
    · exact mul_le_mul hl he (by norm_num : 0 ≤ 3*s) (mul_nonneg hp hq)
  have hsum : 4*s ≤ p*q+r*t := by rcases hocc with he | he <;> linarith only [hl,hh,he]
  have hsq : (69/20*s)^2 ≤ (p*t+r*q)^2 := by
    nlinarith only [hprod,sq_nonneg (p*t-r*q)]
  have hcross := le_of_sq_le_sq hsq (add_nonneg (mul_nonneg hp ht) (mul_nonneg hr hq))
  linarith only [hsum,hcross]

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint u)
local notation "V" => (capHull a h b c d e f G)

private theorem ear_budget (S : Setting a h b c d e f G O P)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) (ear : Ear) (p : ℕ)
    (ho : triangleOK tb ear.triple [p] = true) :
    (149/20)*s ≤ if ear.left then h*c else e*(1-b) := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,_,_⟩,_,_⟩ := S.anchors
  have abc := S.hull_area 0 1 2 (by decide) (by decide)
  have abh := S.hull_area 0 1 7 (by decide) (by decide)
  have bcd := S.hull_area 1 2 3 (by decide) (by decide)
  have cde := S.hull_area 2 3 4 (by decide) (by decide)
  simp [capHull,sarea] at abc abh bcd cde
  have hl₁ : s ≤ a*(c-b) := by linarith only [abc]
  have hl₂ : s ≤ (h-a)*b := by linarith only [abh]
  have hr₁ : s ≤ d*(c-b) := by linarith only [bcd]
  have hr₂ : s ≤ (e-d)*(1-c) := by linarith only [cde]
  have left_pair (hocc : 3*s ≤ a*(c-b) ∨ 3*s ≤ (h-a)*b) : (149/20)*s ≤ h*c := by
    have hh := paired_budget ha.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hah.le) hb.le hl₁ hl₂ hocc
    linarith only [hh]
  have right_pair (hocc : 3*s ≤ d*(c-b) ∨ 3*s ≤ (e-d)*(1-c)) : (149/20)*s ≤ e*(1-b) := by
    have hh := paired_budget hd.le (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hde.le) (sub_nonneg.mpr hc.le)
      hr₁ hr₂ hocc
    linarith only [hh]
  cases ear
  · exact left_pair (Or.inl (by
      have h := tri_one_area S ht ho
      simp [realPoint,coordinates,Metric.physical,sarea] at h
      linarith only [h]))
  · exact left_pair (Or.inr (by
      have h := tri_one_area S ht ho
      simp [realPoint,coordinates,Metric.physical,sarea] at h
      linarith only [h]))
  · exact right_pair (Or.inl (by
      have h := tri_one_area S ht ho
      simp [realPoint,coordinates,Metric.physical,sarea] at h
      linarith only [h]))
  · exact right_pair (Or.inr (by
      have h := tri_one_area S ht ho
      simp [realPoint,coordinates,Metric.physical,sarea] at h
      linarith only [h]))

private theorem strong_area_le (S : Setting a h b c d e f G O P) (q : Quad) (hq : strongMesh q) :
    2*quadArea (W q.1) (W q.2.1) (W q.2.2.1) (W q.2.2.2) ≤ 1 := by
  rcases hq with rfl | rfl
  · change 2*quadArea (0,a) (b,0) (1,e) (f,1) ≤ 1
    have he : 2*quadArea (0,a) (b,0) (1,e) (f,1) = 1-(e-a)*(f-b) := by
      unfold quadArea sarea
      ring
    rw [he]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
      (sub_nonneg.mpr S.anchors.1.2.2.2.2.2.2.2.2.2.1))
  · change 2*quadArea (V 2) (V 3) (V 6) (V 7) ≤ 1
    rw [OppositeCornerLine.quad_area (a := a) (b := b) (e := e) (f := f)]
    obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hgf.le.trans S.anchors.1.2.2.2.2.2.2.2.2.2.2))
      (sub_nonneg.mpr S.anchors.2.2))).trans S.G_open.2.2.2.le

private theorem strong_spread_area (S : Setting a h b c d e f G O P)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {i j k l m n : ℕ}
    (hQ : quadOK tb (i,j,k,l) = true) (hAC : separate tb i k 8 9 = true)
    (hBD : separate tb j l 8 9 = true) (hs : strongMesh (i,j,k,l))
    (hd : (m=i ∧ n=k) ∨ (m=j ∧ n=l)) :
    6*s+|sarea (W m) (W n) (W 8)-sarea (W m) (W n) (W 9)| ≤ 2*quadArea (W i) (W j) (W k) (W l) := by
  obtain ⟨hq,hO,hP,hm⟩ := quad_data S ht hQ
  have hAC₀ := separate_sound ht hAC
  have hBD₀ := separate_sound ht hBD
  have hArea := strong_area_le S _ hs
  have hrat : 1/11 ≤ s/(2*quadArea (W i) (W j) (W k) (W l)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hq.quadArea_pos)).mpr
    linarith only [hArea]
  have hm₀ : s/2 ≤ minTriangleArea ![W i,W j,W k,W l,W 8,W 9] := by norm_num; exact hm
  have ident (A B : Point) : sarea A (W 8) (W 9)-sarea B (W 8) (W 9) = sarea A B (W 9)-sarea A B (W 8) := by
    unfold sarea
    ring
  rcases hd with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · subst m
    subst n
    have hm' : s/2 ≤ minTriangleArea ![W j,W k,W l,W i,W 8,W 9] :=
      min_sub hm₀ _ ![1,2,3,0,4,5] (by decide) (by decide) (fun t => by fin_cases t <;> rfl)
    have hCA : sarea (W k) (W i) (W 8)*sarea (W k) (W i) (W 9) < 0 := by
      rw [sarea_swap₁₂ (W i),sarea_swap₁₂ (W i),neg_mul_neg]
      exact hAC₀
    have h := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hq.rotate
      ⟨hO.2.1,hO.2.2.1,hO.2.2.2,hO.1⟩ ⟨hP.2.1,hP.2.2.1,hP.2.2.2,hP.1⟩ hCA hBD₀ hm').2
      (by rwa [Nine.QuadrilateralHull.quadArea_rotate])
    rw [ident,Nine.QuadrilateralHull.quadArea_rotate,abs_sub_comm] at h
    exact h
  · subst m
    subst n
    have h := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hq hO hP hBD₀ hAC₀ hm₀).2 hrat
    rw [abs_sub_comm,ident,abs_sub_comm] at h
    exact h

theorem factor_nonneg (S : Setting a h b c d e f G O P) {C affine : ℕ → Expr} {x : ℕ → ℝ}
    (hC : ∀ i, (C i).eval x = u i) {n : ℕ}
    (hAffine : ∀ i < n, 0 ≤ (affine i).eval x)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {v : Factor} (hv : v.valid n tb = true) :
    0 ≤ (v.expr C affine).eval x := by
  obtain ⟨hL,hR,hT,_⟩ := S.ear_metrics
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Metric.five_support_factors S
  cases v with
  | affine i => exact hAffine i (of_decide_eq_true hv)
  | tri t sg =>
    rcases t with ⟨i,j,k⟩
    simp only [Factor.valid,Bool.and_eq_true] at hv
    have hl := tri_area S ht hv.1 hv.2
    cases sg <;> norm_num [Factor.expr,eval_triangle hC,eval_quad hC,signed,Bracket.eval,sgArea,σ,Metric.σ] at hl ⊢ <;>
      linarith only [hl]
  | triOne t r =>
    rcases t with ⟨i,j,k⟩
    have hl := tri_one_area S ht hv
    norm_num [Factor.expr,eval_triangle hC,eval_quad hC,Bracket.eval,σ,Metric.σ]
    linarith only [hl]
  | triTwo t =>
    rcases t with ⟨i,j,k⟩
    have hl := tri_two_area S ht hv
    norm_num [Factor.expr,eval_triangle hC,eval_quad hC,Bracket.eval,σ,Metric.σ]
    linarith only [hl]
  | quadOne q r =>
    rcases q with ⟨i,j,k,l⟩
    have ha := OppositeCornerLine.quad_one_area S ht hv
    norm_num [Factor.expr,eval_triangle hC,eval_quad hC,σ,Metric.σ]
    linarith only [ha]
  | quadBoth q =>
    rcases q with ⟨i,j,k,l⟩
    obtain ⟨hq,hO,hP,hm⟩ := quad_data S ht hv
    have ha := ThresholdCosts.quad_two hq hO hP hm
    norm_num [Factor.expr,eval_triangle hC,eval_quad hC,σ,Metric.σ]
    linarith only [ha]
  | spread q i j sg strong =>
    rcases q with ⟨a,b,c,d⟩
    simp only [Factor.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    let Δ := sarea (W i) (W j) (W 8)-sarea (W i) (W j) (W 9)
    have hcost : (if strong then 6 else 29/5)*s+|Δ| ≤ 2*quadArea (W a) (W b) (W c) (W d) := by
      cases strong
      · exact spread_area S ht hv.1.1.1.1 hv.1.1.1.2 hv.1.1.2 hv.1.2
      · have hMesh : strongMesh (a,b,c,d) := by simpa using hv.2
        exact strong_spread_area S ht hv.1.1.1.1 hv.1.1.1.2 hv.1.1.2 hMesh hv.1.2
    cases strong <;> cases sg <;>
      norm_num [Factor.expr,signed,eval_triangle hC,eval_quad hC,Bracket.eval,σ,Metric.σ] at hcost ⊢ <;>
      first | linarith only [hcost,neg_le_abs Δ] | linarith only [hcost,le_abs_self Δ]
  | EP => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hT]
  | EL => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hL]
  | ER => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hR]
  | SUP =>
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [Metric.upper_support_cost S]
  | pairBL =>
    have h := (LongCaps.paired_costs S).lower_left
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,Bracket.eval,realPoint,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [h]
  | pairBR =>
    have h := (LongCaps.paired_costs S).lower_right
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,Bracket.eval,realPoint,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [h]
  | occupiedEar ear r =>
    have he := ear_budget S ht ear r hv
    cases ear <;>
      norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,Ear.left,hC,coordinates,Metric.physical,σ,Metric.σ] at he ⊢ <;>
      linarith only [he]
  | AHGFE => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₁]
  | BCDEF => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₂]
  | DEFGH => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₃]
  | HABCD => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₄]
  | ABCDE => norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₅]
  | UABCD =>
    have h := Metric.bottom_area_lt S
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UCDEF =>
    have h := Metric.right_area_lt S
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UGHAB =>
    have h := Metric.left_area_lt S
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UEFGH =>
    have h := S.top_cap_area
    norm_num [Factor.expr,hC,eval_triangle hC,eval_quad hC,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UBR =>
    norm_num [Factor.expr,hC,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [Metric.bottom_right_area_lt S]
  | triangleCap t b₀ =>
    have h := OppositeCornerLine.cap_area S hv
    simpa [Factor.expr,eval_triangle hC,sub_nonneg] using h
  | chain t forY b₀ =>
    have he (i : Fin 5) : W (t i).val = V (t i) := TopThreeFive.realPoint_hull (t i)
    cases forY <;>
      simpa [Factor.expr,eval_triangle hC,Bracket.eval,he,σ,Metric.σ] using five_chain_cost S t _ b₀ hv
  | square den constant coeffs =>
    simp only [Factor.expr,eval_times]
    exact mul_self_nonneg _

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors
