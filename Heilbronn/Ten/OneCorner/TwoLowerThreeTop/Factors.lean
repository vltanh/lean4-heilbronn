module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Intervals
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.SharedFactors

/-! Actual area costs, lower-fan slacks, and top-cap projection factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace Cert Expr IntervalCertificate
open CentralPairThreeCaps (signedExpr signedExpr_eval spreadExpr domain_spread_nonneg samePoly samePoly_sound
  physicalExpr physicalExpr_eval)
open TwoLowerSideTop (coordinates physicalPoint Endpoints unitCoordinates)
open LowerCentralThreeCaps (coordinates_mem_of leg_cost_of legCoordinate legAxis legIndex legOK)
open Pentagon (QuadLabels triangleCost quadCost areaTriangleOK areaQuadOK spreadOK)

inductive Factor
  | affine (i : Fin 9)
  | budget (i : Fin 4)
  | upperQuad (point : Fin 3)
  | triangle (t : Bracket) (sg : Bool) (inside : List ℕ)
  | quad (q : QuadLabels) (inside : List ℕ)
  | drop (horizontal : Bool) (label : ℕ) (inside : List ℕ)
  | top (point : Fin 3) (i : Fin 4) (inside : List ℕ)
  | spread (q : QuadLabels) (u w i j : ℕ) (sg : Bool) (rate : ℚ)

def Factor.check (f : Factor) (tb : List SFact) : Bool :=
  match f with
  | .affine _ | .budget _ => true
  | .upperQuad p => areaQuadOK tb (0,2,7+p.val,1) true [5,6]
  | .triangle t sg ps => areaTriangleOK tb t sg ps
  | .quad q ps => areaQuadOK tb q true ps
  | .drop hor j ps => legOK tb hor j ps
  | .top p _ ps => areaTriangleOK tb (3,4,7+p.val) false ps
  | .spread q u w i j _ rate => spreadOK tb q true u w i j rate

def unitBounds : Endpoints := fun _ => (0,1)

def budgetExpr : Fin 4 → Expr
  | 0 => v 0*v 1-k (347/500)
  | 1 => v 0*v 4-k (3*(93/1000))
  | 2 => v 0*v 4+v 1*v 5-v 0*v 6-v 1*v 7
  | _ => (k 1-v 2)*(k 1-v 3)-k ((1457/250)*(93/1000))

def topExpr (p : Fin 3) (i : Fin 4) (cost : ℚ) : Expr :=
  let X := v (8+2*p.val)
  let Y := v (9+2*p.val)
  if i = 0 then X-v 3-k cost
  else if i = 1 then Y-v 2-k cost
  else if i = 2 then (k 1-v 2)*(X-v 3)-k cost
  else (k 1-v 3)*(Y-v 2)-k cost

def upperQuadExpr (p : Fin 3) : Expr :=
  v 0*v (8+2*p.val)+v 1*v (9+2*p.val)-k (8*(93/1000))

def Factor.expr : Factor → Expr
  | .affine i => TwoLowerSideTop.affineExpr unitBounds (28+i.val)
  | .budget i => budgetExpr i
  | .upperQuad p => upperQuadExpr p
  | .triangle t sg ps => signedExpr t sg-k (triangleCost ps.length)
  | .quad (a,b,c,d) ps => signedExpr (a,b,c) true + signedExpr (a,c,d) true-k (quadCost ps.length)
  | .drop hor j ps => (if j < 5 then k 1 else v (legIndex hor j))-k (triangleCost ps.length)
  | .top p i ps => topExpr p i (triangleCost ps.length)
  | .spread q u w i j sg rate => spreadExpr q u w i j sg rate

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

theorem Core.factor_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {f : Factor} (hc : f.check tb = true) : 0 ≤ f.expr.eval z := by
  cases f with
  | affine i =>
    have hbox : TwoLowerSideTop.Box unitBounds z := by
      intro j
      simpa [unitBounds] using coordinates_mem_of S.anchors S.square j
    have width (j : ℕ) : (unitBounds j).1 < (unitBounds j).2 := by norm_num [unitBounds]
    have hh := S.toLowerFrame.affine_nonnegative hbox width (28+i.val)
    have he : unitCoordinates unitBounds z = z := by
      funext j
      norm_num [unitCoordinates,unitBounds]
    simpa only [Factor.expr,he] using hh
  | budget i =>
    fin_cases i <;> norm_num [Factor.expr,budgetExpr,coordinates]
    · linarith only [S.toLowerFrame.lower_product]
    · linarith only [S.toLowerFrame.lower_slacks.fan]
    · linarith only [S.order]
    · linarith only [S.top_floor]
  | upperQuad p =>
    have hq := S.domain.quad_checked (q := (0,2,7+p.val,1)) (ps := [5,6]) ht hc
    fin_cases p <;> norm_num [Factor.expr,upperQuadExpr,quadCost,Pentagon.σ,coordinates,physicalPoint,
      Nine.QuadrilateralHull.quadArea,sarea] at hq ⊢ <;> linarith only [hq]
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
    have h := leg_cost_of S.domain ht hc
    have hmem := coordinates_mem_of S.anchors S.square
    have hc' : 0 ≤ legCoordinate z hor j := by
      unfold legCoordinate
      split_ifs
      · norm_num
      · exact (hmem _).1
    have he := h.trans (mul_le_mul_of_nonneg_right (hmem (legAxis hor)).2 hc')
    simp only [Factor.expr,eval_minus,eval_k]
    apply sub_nonneg.mpr
    by_cases hj : j < 5 <;> simpa [legCoordinate,hj] using he
  | top p i ps =>
    obtain ⟨hx,hy,_⟩ := S.top_triangle ht p hc
    let T := (![P,Q,R] : Fin 3 → Point) p
    have ex : z (8+2*p.val) = T.1 := by fin_cases p <;> rfl
    have ey : z (9+2*p.val) = T.2 := by fin_cases p <;> rfl
    have hR : f < T.1 ∧ d < T.2 := TopPair.top_position S.anchors (S.top_square p) (S.top_mem p)
    have hX := hx.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.1.le)
      (sub_nonneg.mpr hR.1.le))
    have hY := hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.2.2.2.1.le)
      (sub_nonneg.mpr hR.2.le))
    have hd : z 2 = d := rfl
    have hf : z 3 = f := rfl
    fin_cases i <;>
      norm_num [Factor.expr,topExpr,Fin.ext_iff,eval_v,eval_k,eval_minus,eval_times,ex,ey,hd,hf] <;>
      linarith only [hX,hY,hx,hy]
  | spread q u w i j sg rate => exact domain_spread_nonneg S.anchors S.domain ht hc

structure PolynomialFactor where
  witness : Factor
  polynomial : Polynomial

def PolynomialFactor.check (f : PolynomialFactor) (tb : List SFact) : Bool :=
  f.witness.check tb && samePoly f.witness.expr (physicalExpr v f.polynomial)

theorem Core.factors_nonnegative (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {fs : List PolynomialFactor}
    (hc : fs.all (fun f => f.check tb) = true) :
    ∀ p ∈ fs.map PolynomialFactor.polynomial, 0 ≤ p.eval z := by
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  have hk := List.all_eq_true.mp hc f hf
  simp only [PolynomialFactor.check,Bool.and_eq_true] at hk
  have he := samePoly_sound hk.2 z
  rw [physicalExpr_eval] at he
  simp only [eval_v] at he
  rw [← he]
  exact S.factor_nonneg ht hk.1

end

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
