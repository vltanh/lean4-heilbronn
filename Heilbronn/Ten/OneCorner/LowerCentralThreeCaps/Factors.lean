module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.Intervals

/-! Actual triangle, quadrilateral, side-cap and spread factors of the cubic rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace Cert Expr IntervalCertificate
open CentralPairThreeCaps (signedExpr signedExpr_eval spreadExpr domain_spread_nonneg samePoly samePoly_sound
  physicalExpr physicalExpr_eval)
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (QuadLabels triangleCost quadCost areaTriangleOK areaQuadOK spreadOK)

inductive Factor
  | order (i : Fin 4)
  | budget (i : Fin 5)
  | side (i : Fin 4)
  | triangle (t : Bracket) (sg : Bool) (inside : List ℕ)
  | quad (q : QuadLabels) (inside : List ℕ)
  | drop (horizontal : Bool) (label : ℕ) (inside : List ℕ)
  | top (i : Fin 4) (inside : List ℕ)
  | spread (q : QuadLabels) (u w i j : ℕ) (sg : Bool) (rate : ℚ)

def Factor.check (f : Factor) (tb : List SFact) : Bool :=
  match f with
  | .order _ | .budget _ | .side _ => true
  | .triangle t sg ps => areaTriangleOK tb t sg ps
  | .quad q ps => areaQuadOK tb q true ps
  | .drop hor j ps => legOK tb hor j ps
  | .top _ ps => areaTriangleOK tb (3,4,8) false ps
  | .spread q u w i j _ rate => spreadOK tb q true u w i j rate

def orderExpr : Fin 4 → Expr
  | 0 => v 0-v 2
  | 1 => v 1-v 3
  | 2 => v 0-v 1
  | _ => k (1-93/1000)-v 4-v 5

def budgetExpr : Fin 5 → Expr
  | 0 => v 0*v 1-k (3*(93/1000))
  | 1 => v 2*v 1*(k 1-v 1)-k (93/1000)
  | 2 => v 3*v 0*(k 1-v 0)-k (93/1000)
  | 3 => (k 1-v 2)*(k 1-v 3)-k (93/1000)
  | _ => k (1-449/1000)-(v 0-v 2)*(v 1-v 3)

def sideExpr : Fin 4 → Expr
  | 0 => v 8-v 1-k (93/1000)
  | 1 => v 2-v 9-k (93/1000)
  | 2 => v 3-v 12-k (93/1000)
  | _ => v 13-v 0-k (93/1000)

def topExpr (i : Fin 4) (cost : ℚ) : Expr :=
  if i = 0 then v 10-v 3-k cost
  else if i = 1 then v 11-v 2-k cost
  else if i = 2 then (k 1-v 2)*(v 10-v 3)-k cost
  else (k 1-v 3)*(v 11-v 2)-k cost

def Factor.expr : Factor → Expr
  | .order i => orderExpr i
  | .budget i => budgetExpr i
  | .side i => sideExpr i
  | .triangle t sg ps => signedExpr t sg-k (triangleCost ps.length)
  | .quad (a,b,c,d) ps => signedExpr (a,b,c) true + signedExpr (a,c,d) true-k (quadCost ps.length)
  | .drop hor j ps => (if j < 5 then k 1 else v (legIndex hor j))-k (triangleCost ps.length)
  | .top i ps => topExpr i (triangleCost ps.length)
  | .spread q u w i j sg rate => spreadExpr q u w i j sg rate

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Core.factor_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {f : Factor} (hc : f.check tb = true) : 0 ≤ f.expr.eval x := by
  cases f with
  | order i =>
    fin_cases i <;> norm_num [Factor.expr,orderExpr,coordinates]
    · exact S.anchors.2.1
    · exact S.anchors.2.2.2.2.1
    · exact S.order
    · linarith only [S.lower_sum]
  | budget i =>
    fin_cases i <;> norm_num [Factor.expr,budgetExpr,coordinates]
    · linarith only [S.lower_fan.1,S.lower_fan.2.1,S.lower_fan.2.2]
    · linarith only [S.right_support.2.1]
    · linarith only [S.left_support.2.1]
    · linarith only [S.top_support]
    · have hb : areaQuadOK initial (1,2,3,4) true [6] = true := by decide +kernel
      have hd := S.domain.quad_checked S.initial_signs hb
      norm_num [quadCost,Nine.QuadrilateralHull.quadArea,physicalPoint,coordinates,sarea] at hd
      linarith only [hd]
  | side i =>
    have hs := S.cap_side_slacks
    fin_cases i <;> norm_num [Factor.expr,sideExpr,coordinates] <;> linarith only [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2]
  | triangle t sg ps =>
    simp only [Factor.expr,signedExpr_eval,eval_minus,eval_k]
    exact sub_nonneg.mpr (S.domain.triangle_checked ht hc)
  | quad q ps =>
    obtain ⟨a,b,c,d⟩ := q
    have hq := S.domain.quad_checked (q := (a,b,c,d)) (ps := ps) ht hc
    simp only [Factor.expr,eval_plus,eval_minus,eval_k,signedExpr_eval,Bracket.eval,sgArea,ite_true]
    unfold Nine.QuadrilateralHull.quadArea at hq
    linarith only [hq]
  | drop hor j ps =>
    have h := S.leg_cost ht hc
    have hc' : 0 ≤ legCoordinate x hor j := by
      unfold legCoordinate
      split_ifs
      · norm_num
      · exact (S.coordinates_mem _).1
    have he := h.trans (mul_le_mul_of_nonneg_right (S.coordinates_mem (legAxis hor)).2 hc')
    simp only [Factor.expr,eval_minus,eval_k]
    apply sub_nonneg.mpr
    by_cases hj : j < 5 <;> simpa [legCoordinate,hj] using he
  | top i ps =>
    obtain ⟨hx,hy⟩ := S.top_products ht hc
    have hQ := ThreeLowerTwoTop.top_edges S.anchors (S.square 3) S.topQ
    have hX := hx.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.1.le)
      (sub_nonneg.mpr hQ.beyond_f.le))
    have hY := hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.2.2.2.1.le)
      (sub_nonneg.mpr hQ.above_d.le))
    fin_cases i <;> norm_num [Factor.expr,topExpr,Fin.ext_iff,coordinates] <;>
      linarith only [hX,hY,hx,hy]
  | spread q u w i j sg rate =>
    exact domain_spread_nonneg S.anchors S.domain ht hc

structure PolynomialFactor where
  witness : Factor
  polynomial : Polynomial

def PolynomialFactor.check (f : PolynomialFactor) (tb : List SFact) : Bool :=
  f.witness.check tb && samePoly f.witness.expr (physicalExpr v f.polynomial)

theorem Core.factors_nonnegative (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {fs : List PolynomialFactor}
    (hc : fs.all (fun f => f.check tb) = true) :
    ∀ p ∈ fs.map PolynomialFactor.polynomial, 0 ≤ p.eval x := by
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  have hf' := List.all_eq_true.mp hc f hf
  simp only [PolynomialFactor.check,Bool.and_eq_true] at hf'
  have he := samePoly_sound hf'.2 x
  rw [physicalExpr_eval] at he
  simp only [eval_v] at he
  rw [← he]
  exact S.factor_nonneg ht hf'.1

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
