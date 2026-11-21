module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Box
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Geometry

/-! Actual geometric witnesses for the AB/EF polynomial factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open Cover SignTrace Cert.Expr
open SameUpperCap (capHull)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.Pentagon (hasSign labelsOK separate)
open TopThreeFive (coordinates realPoint triangleOK quadOK tri_area tri_one_area tri_two_area quad_data spread_area)

local notation "s" => (93/1000 : ℝ)

private theorem eval_point (z : ℕ → ℝ) (i : ℕ) :
    ((point i).1.eval (unitCoordinates z),(point i).2.eval (unitCoordinates z)) =
      realPoint z i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [point,realPoint]

@[simp] theorem eval_triangle (z : ℕ → ℝ) (t : Bracket) :
    (triangle t).eval (unitCoordinates z) = t.eval (realPoint z) := by
  unfold Bracket.eval
  rw [← eval_point z t.1,← eval_point z t.2.1,← eval_point z t.2.2]
  simp [triangle,esarea,sarea]

@[simp] theorem eval_quad (z : ℕ → ℝ) (q : Quad) :
    (quad q).eval (unitCoordinates z) =
      2*Nine.QuadrilateralHull.quadArea (realPoint z q.1) (realPoint z q.2.1)
        (realPoint z q.2.2.1) (realPoint z q.2.2.2) := by
  rcases q with ⟨a,b,c,d⟩
  simp [quad,Bracket.eval,Nine.QuadrilateralHull.quadArea]
  ring

def Factor.valid (tb : List SFact) : Factor → Bool
  | .tri (a,b,c) sg => labelsOK [a,b,c] && hasSign tb (a,b,c) sg
  | .triOne t r => triangleOK tb t [r]
  | .triTwo t => triangleOK tb t [8,9]
  | .quadBoth q => quadOK tb q
  | .spread (a,b,c,d) i j _ =>
    quadOK tb (a,b,c,d) && separate tb a c 8 9 && separate tb b d 8 9 &&
      decide ((i=a ∧ j=c) ∨ (i=b ∧ j=d))
  | .ELK => triangleOK tb (0,1,7) [8]
  | _ => true

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)

private theorem paired_left (S : Setting a h b c d e f G O P)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb)
    (ho : triangleOK tb (0,1,7) [8] = true) : (149/20)*s ≤ h*c := by
  have hABH := tri_one_area S ht ho
  have hABC := S.hull_area 0 1 2 (by decide) (by decide)
  change 3*s ≤ sarea (0,a) (b,0) (0,h) at hABH
  change s ≤ sarea (0,a) (b,0) (c,0) at hABC
  obtain ⟨⟨ha,hah,_,hb,hbc,_⟩,_,_⟩ := S.anchors
  let p := a
  let q := c-b
  let r := h-a
  let t := b
  have hp : 0 ≤ p := ha.le
  have hq : 0 ≤ q := sub_nonneg.mpr hbc.le
  have hr : 0 ≤ r := sub_nonneg.mpr hah.le
  have ht₀ : 0 ≤ t := hb.le
  have h₁ : s ≤ p*q := by dsimp [p,q] at *; unfold sarea at hABC; linarith only [hABC]
  have h₂ : 3*s ≤ r*t := by dsimp [r,t] at *; unfold sarea at hABH; linarith only [hABH]
  have hprod := mul_le_mul h₁ h₂ (by norm_num : 0 ≤ 3*s) (mul_nonneg hp hq)
  have hsq : (69/20*s)^2 ≤ (p*t+r*q)^2 := by
    nlinarith only [hprod,sq_nonneg (p*t-r*q)]
  have hcross := le_of_sq_le_sq hsq (add_nonneg (mul_nonneg hp ht₀) (mul_nonneg hr hq))
  have he : p*q+r*t+(p*t+r*q) = h*c := by dsimp [p,q,r,t]; ring
  linarith only [h₁,h₂,hcross,he]

private theorem affine_nonneg (S : Setting a h b c d e f G O P)
    (F : Placement a h b e f G O P) (hb : Box z) (i : Fin 40) :
    0 ≤ (affine i.val).eval (unitCoordinates z) := by
  by_cases h₀ : i.val < 26
  · unfold affine
    dsimp only
    rw [ite_eq_left h₀]
    rcases em (i.val % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).2)
  obtain ⟨hx,hy⟩ := coordinate_gaps S F
  have hcommon (j : Fin 31) (hj : j ≠ 30) : 0 ≤ (Metric.affineExpr j.val).eval
      (Metric.unitCoordinates (Metric.physical a h b c d e f G)) :=
    Metric.affine_nonneg S j (fun e => (hj e).elim)
  rcases i with ⟨i,hiw⟩
  change ¬ i < 26 at h₀
  interval_cases i
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 18 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 19 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 20 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 21 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 22 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 23 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 24 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 25 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 26 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 27 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 28 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 29 (by decide)
  · norm_num [affine,coordinates,σ,Metric.σ]; linarith only [hx]
  · norm_num [affine,coordinates,σ,Metric.σ]; linarith only [hy]

theorem factor_nonneg (S : Setting a h b c d e f G O P)
    (F : Placement a h b e f G O P) (hb : Box z)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {v : Factor} (hv : v.valid tb = true) :
    0 ≤ v.expr.eval (unitCoordinates z) := by
  obtain ⟨hL,hR,hT,_⟩ := S.ear_metrics
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Metric.five_support_factors S
  cases v with
  | affine i => exact affine_nonneg S F hb i
  | tri t sg =>
    rcases t with ⟨i,j,k⟩
    simp only [Factor.valid,Bool.and_eq_true] at hv
    have hl := tri_area S ht hv.1 hv.2
    cases sg <;> norm_num [Factor.expr,signed,Bracket.eval,sgArea,σ,Metric.σ] at hl ⊢ <;>
      linarith only [hl]
  | triOne t r =>
    rcases t with ⟨i,j,k⟩
    have hl := tri_one_area S ht hv
    norm_num [Factor.expr,Bracket.eval,σ,Metric.σ]
    linarith only [hl]
  | triTwo t =>
    rcases t with ⟨i,j,k⟩
    have hl := tri_two_area S ht hv
    norm_num [Factor.expr,Bracket.eval,K,σ,Metric.σ]
    linarith only [hl]
  | quadBoth q =>
    rcases q with ⟨i,j,k,l⟩
    obtain ⟨hq,hO,hP,hm⟩ := quad_data S ht hv
    have ha := ThresholdCosts.quad_two hq hO hP hm
    norm_num [Factor.expr,σ,Metric.σ]
    linarith only [ha]
  | spread q i j sg =>
    rcases q with ⟨a,b,c,d⟩
    simp only [Factor.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hl := spread_area S ht hv.1.1.1 hv.1.1.2 hv.1.2 hv.2
    let Δ := sarea (W i) (W j) (W 8)-sarea (W i) (W j) (W 9)
    cases sg <;> norm_num [Factor.expr,signed,Bracket.eval,σ,Metric.σ]
    · linarith only [hl, neg_le_abs Δ]
    · linarith only [hl, le_abs_self Δ]
  | EP => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hT]
  | EL => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hL]
  | ER => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hR]
  | SUP =>
    norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [Metric.upper_support_cost S]
  | ELK =>
    norm_num [Factor.expr,coordinates,Metric.physical,K,σ,Metric.σ]
    linarith only [paired_left S ht hv]
  | AHGFE => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₁]
  | BCDEF => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₂]
  | DEFGH => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₃]
  | HABCD => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₄]
  | ABCDE => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₅]
  | UABCD =>
    have h := Metric.bottom_area_lt S
    norm_num [Factor.expr,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UCDEF =>
    have h := Metric.right_area_lt S
    norm_num [Factor.expr,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UGHAB =>
    have h := Metric.left_area_lt S
    norm_num [Factor.expr,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UAEF =>
    have h := (LongCaps.areas S).1
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,capHull] at h ⊢
    linarith only [h]
  | UABE =>
    have h := (LongCaps.areas S).2.2.2.1
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,capHull] at h ⊢
    linarith only [h]
  | strongAE =>
    norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [(strong_spreads S F).2]
  | strongBF =>
    norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [(strong_spreads S F).1]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
