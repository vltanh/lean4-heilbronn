module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Box
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.PairedEars

/-! Interpretation of the long-cap polynomial factors on the actual octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open SameUpperCap (capHull)
open Cert Cert.Expr
open Nine.QuadrilateralHull (quadArea)
open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (σ)

def Factor.valid (r : Row) : Factor → Bool
  | .triangle i j k => decide (i < j ∧ j < k)
  | .UDGH => decide (r = .CGHhi)
  | _ => true

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (Metric.physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)

theorem full_box {r : Row} (h : r.bounds.Holds z) (i : ℕ) : (lower r i : ℝ) ≤ z i ∧ z i ≤ (upper r i : ℝ) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact h .a
  · exact h .b
  · exact h .c
  · exact h .d
  · exact h .e
  · exact h .f
  · exact h .g
  · exact h .h
  · exact h .z
  · norm_num [lower,upper,coordinateOf,Metric.physical]

private theorem eval_point (r : Row) (i : Fin 8) :
    ((point r i.val).1.eval (unitCoordinates r z),(point r i.val).2.eval (unitCoordinates r z)) = V i := by
  fin_cases i <;> simp [point,Metric.physical,capHull]

@[simp] theorem eval_tri (r : Row) (i j k : Fin 8) :
    (tri r i j k).eval (unitCoordinates r z) = sarea (V i) (V j) (V k) := by
  rw [← eval_point r i,← eval_point r j,← eval_point r k]
  simp [tri,esarea,sarea]

@[simp] theorem eval_quad (r : Row) (i j k l : Fin 8) :
    (quad r i j k l).eval (unitCoordinates r z) = 2*quadArea (V i) (V j) (V k) (V l) := by
  simp [quad,quadArea]
  ring

private theorem affine_nonneg (S : Setting a h b c d e f G O P) (r : Row)
    (hh : h ≤ e) (hb : r.bounds.Holds z) (i : Fin 31) :
    0 ≤ (affine r i.val).eval (unitCoordinates r z) := by
  by_cases hi : i.val < 18
  · unfold affine
    dsimp only
    rw [ite_eq_left hi]
    rcases em (i.val % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((full_box hb (i.val/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((full_box hb (i.val/2)).2)
  have h := Metric.affine_nonneg S i (fun _ => hh)
  rcases i with ⟨i,hiw⟩
  change ¬ i < 18 at hi
  interval_cases i <;> simpa [affine,Metric.affineExpr,Metric.physical] using h

theorem factor_nonneg (S : Setting a h b c d e f G O P) (r : Row)
    (hh : h ≤ e) (hb : r.bounds.Holds z) (hm : 69/100 ≤ area r a h b c d e f G)
    (hd : r = .CGHhi → sarea (V 3) (V 6) (V 7) < 69/100)
    {v : Factor} (hv : v.valid r = true) : 0 ≤ (v.expr r).eval (unitCoordinates r z) := by
  obtain ⟨hL,hR,hT,_⟩ := S.ear_metrics
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Metric.five_support_factors S
  have H := paired_costs S
  cases v with
  | affine i => exact affine_nonneg S r hh hb i
  | triangle i j k =>
    have h : i < j ∧ j < k := of_decide_eq_true hv
    simp only [Factor.expr,eval_minus,eval_k,eval_tri]
    norm_num [σ,Metric.σ]
    linarith only [S.hull_area i j k h.1 h.2]
  | BAD =>
    rcases he : r.triangle with ⟨i,j,k⟩
    simp only [Factor.expr,he,eval_minus,eval_k,eval_tri]
    have hm' : 69/100 ≤ sarea (V i) (V j) (V k) := by simpa only [area,he] using hm
    norm_num [t₀]
    linarith only [hm']
  | EP => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [hT]
  | EL => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [hL]
  | ER => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [hR]
  | SUP => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [Metric.upper_support_cost S]
  | AHGFE => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [h₁]
  | BCDEF => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [h₂]
  | DEFGH => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [h₃]
  | HABCD => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [h₄]
  | ABCDE => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [h₅]
  | UABCD => norm_num [Factor.expr,σ,Metric.σ]; linarith only [Metric.bottom_area_lt S]
  | UCDEF => norm_num [Factor.expr,σ,Metric.σ]; linarith only [Metric.right_area_lt S]
  | UGHAB => norm_num [Factor.expr,σ,Metric.σ]; linarith only [Metric.left_area_lt S]
  | UBR => norm_num [Factor.expr,Metric.physical,σ,Metric.σ]; linarith only [Metric.bottom_right_area_lt S]
  | UAEF => norm_num [Factor.expr,t₀]; linarith only [(TopThreeFive.aef_bef_area S).1]
  | UDGH => norm_num [Factor.expr,t₀]; linarith only [hd (of_decide_eq_true hv)]
  | earAGH => norm_num [Factor.expr,capHull]; linarith only [H.agh]
  | earCDE => norm_num [Factor.expr,capHull]; linarith only [H.cde]
  | earFGH => norm_num [Factor.expr,capHull]; linarith only [H.fgh]
  | pairBL => norm_num [Factor.expr,capHull,Metric.physical,σ,Metric.σ]; linarith only [H.lower_left]
  | pairBR => norm_num [Factor.expr,capHull,Metric.physical,σ,Metric.σ]; linarith only [H.lower_right]
  | pairTL => norm_num [Factor.expr,capHull,Metric.physical,σ,Metric.σ]; linarith only [H.upper_left]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
