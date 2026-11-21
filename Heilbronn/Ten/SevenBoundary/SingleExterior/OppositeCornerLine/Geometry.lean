module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Box
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Geometry
public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Spread
public import Heilbronn.Ten.SevenBoundary.SingleExterior.FiveChain

/-! Actual geometric witnesses for the CD/GH polynomial factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine

open Cover SignTrace Cert.Expr
open SameUpperCap (capHull)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.Pentagon (hasSign labelsOK quadConvex quadInside quadInside_sound separate)
open TopThreeFive (coordinates realPoint triangleOK quadOK tri_area tri_one_area tri_two_area quad_data spread_area realPoint_hull)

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

def quadOneOK (tb : List SFact) (q : Quad) (p : ℕ) : Bool :=
  let (a,b,c,d) := q
  labelsOK [a,b,c,d,p] && quadConvex tb q && quadInside tb q p

def triangleCapOK (t : Bracket) (b : ℚ) : Bool :=
  decide (t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8) &&
    TriangleCeilings.allowed (Fin.ofNat 8 t.1,Fin.ofNat 8 t.2.1,Fin.ofNat 8 t.2.2) b

def Factor.valid (tb : List SFact) : Factor → Bool
  | .tri (a,b,c) sg => labelsOK [a,b,c] && hasSign tb (a,b,c) sg
  | .triOne t r => triangleOK tb t [r]
  | .triTwo t => triangleOK tb t [8,9]
  | .quadOne q p => quadOneOK tb q p
  | .quadBoth q => quadOK tb q
  | .spread (a,b,c,d) i j _ =>
    quadOK tb (a,b,c,d) && separate tb a c 8 9 && separate tb b d 8 9 &&
      decide ((i=a ∧ j=c) ∨ (i=b ∧ j=d))
  | .triangleCap t b => triangleCapOK t b
  | .chain t forY b => fiveChainOK t forY b
  | _ => true

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)

theorem quad_one_area (S : Setting a h b c d e f G O P) {tb : List SFact}
    (ht : AllHold (SFact.Holds W) tb) {i j k l p : ℕ} (ho : quadOneOK tb (i,j,k,l) p = true) :
    (24/5)*s ≤ 2*quadArea (W i) (W j) (W k) (W l) := by
  simp only [quadOneOK,Bool.and_eq_true] at ho
  obtain ⟨hL,hN⟩ := OneCorner.Pentagon.labelsOK_sound ho.1.1
  let q : List ℕ := [i,j,k,l,p]
  have he : W ∘ q.get = ![W i,W j,W k,W l,W p] := by
    funext k
    fin_cases k <;> rfl
  have hm := TopThreeFive.select_clearance S q.get (by change 3 ≤ 5; decide)
    (fun t => hL _ (List.get_mem q t)) hN.injective_get
  rw [he] at hm
  have hp := ThresholdCosts.quad_one (quadInside_sound ht ho.2) hm
  linarith only [hp]

theorem cap_area (S : Setting a h b c d e f G O P) {t : Bracket} {b₀ : ℚ}
    (ht : triangleCapOK t b₀ = true) : t.eval W ≤ (b₀ : ℝ) := by
  obtain ⟨i,j,k⟩ := t
  simp only [triangleCapOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hi,hj,hk⟩ := ht.1
  have hg (n : ℕ) (hn : n < 8) : W n = V (Fin.ofNat 8 n) := by
    have hv : (Fin.ofNat 8 n).val = n := Nat.mod_eq_of_lt hn
    rw [← realPoint_hull (a := a) (h := h) (b := b) (c := c) (d := d) (e := e) (f := f)
      (G := G) (O := O) (P := P),hv]
  simpa only [Bracket.eval,hg i hi,hg j hj,hg k hk] using TriangleCeilings.area_le S ht.2

private theorem chain_base (S : Setting a h b c d e f G O P)
    (t : Fin 5 → Fin 8) (forY : Bool) (b₀ : ℚ) (hv : fiveChainOK t forY b₀ = true) :
    0 ≤ (Factor.expr (.chain t forY b₀)).eval (unitCoordinates z) := by
  have he (i : Fin 5) : W (t i).val = V (t i) := realPoint_hull (t i)
  cases forY <;> simpa [Factor.expr,Bracket.eval,he,Metric.σ] using five_chain_cost S t _ b₀ hv

private theorem affine_nonneg (S : Setting a h b c d e f G O P)
    (F : Placement h c d G O P) (hb : Box z) (i : Fin 40) :
    0 ≤ (affine i.val).eval (unitCoordinates z) := by
  by_cases h₀ : i.val < 26
  · unfold affine
    dsimp only
    rw [ite_eq_left h₀]
    rcases em (i.val % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).2)
  have hx := F.xGap
  have hy := F.yGap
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
    (F : Placement h c d G O P) (hb : Box z)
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
  | quadOne q r =>
    rcases q with ⟨i,j,k,l⟩
    have ha := quad_one_area S ht hv
    norm_num [Factor.expr,σ,Metric.σ]
    linarith only [ha]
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
  | pairBL =>
    have h := (LongCaps.paired_costs S).lower_left
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [h]
  | pairBR =>
    have h := (LongCaps.paired_costs S).lower_right
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [h]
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
  | UEFGH =>
    have h := S.top_cap_area
    norm_num [Factor.expr,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | triangleCap t b₀ =>
    have h := cap_area S hv
    simpa [Factor.expr,sub_nonneg] using h
  | chain t forY b₀ => exact chain_base S t forY b₀ hv
  | square den constant coefficients =>
    simp only [Factor.expr,eval_times]
    exact mul_self_nonneg _
  | strongCG =>
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [(strong_spreads S F).1]
  | strongDH =>
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,σ,Metric.σ]
    linarith only [(strong_spreads S F).2]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine
