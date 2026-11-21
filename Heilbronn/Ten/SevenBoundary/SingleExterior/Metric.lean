module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.CapBounds
public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Projection
public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Tables

/-! All five remaining two-vertex arcs in the seven-contact single-exterior octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

open SameUpperCap (capHull)
open EightBoundary (lineWord)
open Nine.QuadrilateralHull (quadArea)
open Cert Cert.Expr

def Row.factors : Row → List Factor
  | .BR => factorsBR
  | .TR => factorsTR
  | .ABCD => factorsABCD
  | .CDEF => factorsCDEF
  | .GHAB => factorsGHAB

def Row.sameSide : Row → Bool
  | .ABCD | .CDEF | .GHAB => true
  | .BR | .TR => false

def Factor.valid (r : Row) : Factor → Bool
  | .affine i => i != 30 || r.sameSide
  | .triangle i j k => decide (i < j ∧ j < k)
  | .bad w => decide (w = r)
  | _ => true

theorem rows_valid (r : Row) : r.factors.all (Factor.valid r) = true := by
  cases r <;> decide +kernel

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)
local notation "s" => (93/1000 : ℝ)

private theorem factor_nonneg (S : Setting a h b c d e f G O P) (r : Row)
    (hh : r.sameSide = true → h ≤ e) (hb : 0 ≤ (Factor.bad r).expr.eval (unitCoordinates u))
    {v : Factor} (hv : v.valid r = true) : 0 ≤ v.expr.eval (unitCoordinates u) := by
  obtain ⟨hL,hR,hT,_⟩ := S.ear_metrics
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := five_support_factors S
  cases v with
  | affine i =>
    apply affine_nonneg S i
    intro he
    subst i
    exact hh (by simpa [Factor.valid] using hv)
  | triangle i j k =>
    have h : i < j ∧ j < k := of_decide_eq_true hv
    simp only [Factor.expr,eval_minus,eval_tri,eval_k]
    norm_num [σ]
    linarith only [S.hull_area i j k h.1 h.2]
  | EP => norm_num [Factor.expr,physical,σ]; linarith only [hT]
  | EL => norm_num [Factor.expr,physical,σ]; linarith only [hL]
  | ER => norm_num [Factor.expr,physical,σ]; linarith only [hR]
  | SUP => norm_num [Factor.expr,physical,σ]; linarith only [upper_support_cost S]
  | AHGFE => norm_num [Factor.expr,physical,σ]; linarith only [h₁]
  | BCDEF => norm_num [Factor.expr,physical,σ]; linarith only [h₂]
  | DEFGH => norm_num [Factor.expr,physical,σ]; linarith only [h₃]
  | HABCD => norm_num [Factor.expr,physical,σ]; linarith only [h₄]
  | ABCDE => norm_num [Factor.expr,physical,σ]; linarith only [h₅]
  | bad w =>
    have he : w = r := of_decide_eq_true hv
    simpa only [he] using hb

theorem row_false (S : Setting a h b c d e f G O P) (r : Row)
    (hh : r.sameSide = true → h ≤ e) (hb : 0 ≤ (Factor.bad r).expr.eval (unitCoordinates u)) : False := by
  have hf : ∀ v ∈ r.factors, 0 ≤ v.expr.eval (unitCoordinates u) :=
    fun _ hm => factor_nonneg S r hh hb (List.all_eq_true.mp (rows_valid r) _ hm)
  cases r
  · exact rowBR_false (box S) hf
  · exact rowTR_false (box S) hf
  · exact rowABCD_false (box S) hf
  · exact rowCDEF_false (box S) hf
  · exact rowGHAB_false (box S) hf

theorem bottom_area_lt (S : Setting a h b c d e f G O P) :
    2*quadArea (V 0) (V 1) (V 2) (V 3) < 8*s := by
  rcases le_total e h with heh | hhe
  · exact (projected_caps S heh).1
  by_contra! hlo
  apply row_false S .ABCD (fun _ => hhe)
  change 0 ≤ (tri (0 : Fin 8).val (1 : Fin 8).val (2 : Fin 8).val +
    tri (0 : Fin 8).val (2 : Fin 8).val (3 : Fin 8).val - k (8*σ)).eval (unitCoordinates u)
  simp only [eval_minus,eval_plus,eval_k,eval_tri]
  unfold quadArea at hlo
  norm_num [σ]
  linarith only [hlo]

theorem right_area_lt (S : Setting a h b c d e f G O P) :
    2*quadArea (V 2) (V 3) (V 4) (V 5) < 8*s := by
  rcases le_total e h with heh | hhe
  · exact (projected_caps S heh).2.1
  by_contra! hlo
  apply row_false S .CDEF (fun _ => hhe)
  change 0 ≤ (tri (2 : Fin 8).val (3 : Fin 8).val (4 : Fin 8).val +
    tri (2 : Fin 8).val (4 : Fin 8).val (5 : Fin 8).val - k (8*σ)).eval (unitCoordinates u)
  simp only [eval_minus,eval_plus,eval_k,eval_tri]
  unfold quadArea at hlo
  norm_num [σ]
  linarith only [hlo]

theorem left_area_lt (S : Setting a h b c d e f G O P) :
    2*quadArea (V 6) (V 7) (V 0) (V 1) < 8*s := by
  rcases le_total e h with heh | hhe
  · exact (projected_caps S heh).2.2
  by_contra! hlo
  apply row_false S .GHAB (fun _ => hhe)
  change 0 ≤ (tri (6 : Fin 8).val (7 : Fin 8).val (0 : Fin 8).val +
    tri (6 : Fin 8).val (0 : Fin 8).val (1 : Fin 8).val - k (8*σ)).eval (unitCoordinates u)
  simp only [eval_minus,eval_plus,eval_k,eval_tri]
  unfold quadArea at hlo
  norm_num [σ]
  linarith only [hlo]

theorem bottom_right_area_lt (S : Setting a h b c d e f G O P) :
    e*(1-b) < 9*s := by
  by_contra! hb
  apply row_false S .BR (by simp [Row.sameSide])
  norm_num [Factor.expr,physical,σ]
  linarith only [hb]

theorem top_right_area_lt (S : Setting a h b c d e f G O P) :
    (1-G.1)*((1-d)*(f-G.1)+(1-G.2)*(1-f)) < 9*s*(f-G.1) := by
  by_contra! hb
  apply row_false S .TR (by simp [Row.sameSide])
  norm_num [Factor.expr,physical,σ]
  linarith only [hb]

/-- No four consecutive hull vertices contain both interior points. -/
theorem no_two_in_cap (S : Setting a h b c d e f G O P) (start : Fin 8)
    (hO : O ∈ twoCap V start) (hP : P ∈ twoCap V start) : False := by
  fin_cases start
  · exact S.no_two_in_left_caps 0 hO hP (Or.inl rfl)
  · exact (not_lt_of_ge (bottom_quad S hO hP).area_lower) (bottom_area_lt S)
  · exact (not_lt_of_ge (bottom_right_support S hO hP)) (bottom_right_area_lt S)
  · exact (not_lt_of_ge (right_quad S hO hP).area_lower) (right_area_lt S)
  · exact (not_lt_of_ge (top_right_support S hO hP)) (top_right_area_lt S)
  · exact S.no_two_in_top_cap hO hP
  · exact S.no_two_in_left_caps 6 hO hP (Or.inr rfl)
  · exact (not_lt_of_ge (left_quad S hO hP).area_lower) (left_area_lt S)

theorem no_two_arc (S : Setting a h b c d e f G O P) (start : Fin 8) (rev : Bool)
    (hw : ∀ i, xor rev (lineWord V O P i) = arcWord start 1 i) : False := by
  obtain ⟨hO,hP⟩ := S.in_two_cap start rev hw
  exact no_two_in_cap S start hO hP

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
