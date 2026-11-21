module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.Intervals
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Factors
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.QuadCost
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.MeshCosts

/-! Actual area costs, lower-fan slacks, and top-cap projection factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerThreeTop (unitBounds budgetExpr topExpr upperQuadExpr)
open Pentagon (MeshLabels hasSign_sound)
open ThreeLowerSideCentral (quadFourOK)
open TwoLowerBothSides (meshOK)
open CentralPairThreeCaps (signedExpr signedExpr_eval spreadExpr domain_spread_nonneg samePoly samePoly_sound
  physicalExpr physicalExpr_eval)
open TwoLowerSideTop (coordinates physicalPoint Endpoints unitCoordinates)
open LowerCentralThreeCaps (coordinates_mem_of leg_cost_of legCoordinate legAxis legIndex legOK)
open Pentagon (QuadLabels triangleCost quadCost areaTriangleOK areaQuadOK spreadOK)

inductive Factor
  | base (f : TwoLowerThreeTop.Factor)
  | topBudget
  | centralBudget
  | quadFour (q : QuadLabels) (inside : List ℕ)
  | mesh (l : MeshLabels) (sg : Bool) (i : ℕ)

def baseOK (f : TwoLowerThreeTop.Factor) (tb : List SFact) : Bool :=
  match f with
  | .budget i => decide (i ≠ 3)
  | _ => f.check tb

def Factor.check (f : Factor) (m : Fin 3) (tb : List SFact) : Bool :=
  match f with
  | .base f => baseOK f tb
  | .topBudget => true
  | .centralBudget => areaQuadOK tb (1,2,3,4) true [7+m.val]
  | .quadFour q ps => quadFourOK tb q true ps
  | .mesh l sg i => meshOK tb l sg && decide (i ≤ 4)

def Factor.expr : Factor → Expr
  | .base f => f.expr
  | .topBudget => (k 1-v 2)*(k 1-v 3)-k (3*(93/1000))
  | .centralBudget => k 1-(v 0-v 2)*(v 1-v 3)-k (449/1000)
  | .quadFour (a,b,c,d) _ =>
    signedExpr (a,b,c) true + signedExpr (a,c,d) true-k (1102/1000)
  | .mesh l sg i => meshExpr l sg i

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

theorem Core.base_nonneg (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {f : TwoLowerThreeTop.Factor} (hc : baseOK f tb = true) : 0 ≤ f.expr.eval z := by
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
    simpa only [TwoLowerThreeTop.Factor.expr,he] using hh
  | budget i =>
    fin_cases i <;> norm_num [TwoLowerThreeTop.Factor.expr,budgetExpr,coordinates]
    · linarith only [S.toLowerFrame.lower_product]
    · linarith only [S.toLowerFrame.lower_slacks.fan]
    · linarith only [S.order]
    · simp [baseOK] at hc
  | upperQuad p =>
    have hq := S.domain.quad_checked (q := (0,2,7+p.val,1)) (ps := [5,6]) ht hc
    fin_cases p <;> norm_num [TwoLowerThreeTop.Factor.expr,upperQuadExpr,quadCost,Pentagon.σ,coordinates,physicalPoint,
      Nine.QuadrilateralHull.quadArea,sarea] at hq ⊢ <;> linarith only [hq]
  | triangle t sg ps =>
    simp only [TwoLowerThreeTop.Factor.expr,signedExpr_eval,eval_minus,eval_k]
    exact sub_nonneg.mpr (S.domain.triangle_checked ht hc)
  | quad q ps =>
    obtain ⟨a,b,c,d⟩ := q
    have hq := S.domain.quad_checked (q := (a,b,c,d)) (ps := ps) ht hc
    simp only [TwoLowerThreeTop.Factor.expr,eval_plus,eval_minus,eval_k,signedExpr_eval,Bracket.eval,sgArea,ite_true]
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
    simp only [TwoLowerThreeTop.Factor.expr,eval_minus,eval_k]
    apply sub_nonneg.mpr
    by_cases hj : j < 5 <;> simpa [legCoordinate,hj] using he
  | top p i ps =>
    obtain ⟨hx,hy,_⟩ := S.top_triangle ht p hc
    let T := (![P,Q,R] : Fin 3 → Point) p
    have ex : z (8+2*p.val) = T.1 := by fin_cases p <;> rfl
    have ey : z (9+2*p.val) = T.2 := by fin_cases p <;> rfl
    have signed : Pentagon.hasSign tb (3,4,7+p.val) false = true := by
      change areaTriangleOK tb (3,4,7+p.val) false ps = true at hc
      simp only [areaTriangleOK,Bool.and_eq_true] at hc
      exact hc.1.2
    have neg := hasSign_sound ht signed
    change sarea (1,d) (f,1) (V (7+p.val)) < 0 at neg
    have hR : f < T.1 ∧ d < T.2 := TopPair.top_position S.anchors (S.upper_square p) (by
      have he : V (7+p.val) = T := by fin_cases p <;> rfl
      rwa [he] at neg)
    have hX := hx.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.1.le)
      (sub_nonneg.mpr hR.1.le))
    have hY := hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.2.2.2.1.le)
      (sub_nonneg.mpr hR.2.le))
    have hd : z 2 = d := rfl
    have hf : z 3 = f := rfl
    fin_cases i <;>
      norm_num [TwoLowerThreeTop.Factor.expr,topExpr,Fin.ext_iff,eval_v,eval_k,eval_minus,eval_times,ex,ey,hd,hf] <;>
      linarith only [hX,hY,hx,hy]
  | spread q u w i j sg rate => exact domain_spread_nonneg S.anchors S.domain ht hc

theorem Core.factor_nonneg (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {f : Factor} (hc : f.check m tb = true) :
    0 ≤ f.expr.eval z := by
  cases f with
  | base f => exact S.base_nonneg ht hc
  | topBudget =>
    norm_num [Factor.expr,coordinates]
    linarith only [S.top_floor]
  | centralBudget =>
    have hq := S.domain.quad_checked (q := (1,2,3,4)) (ps := [7+m.val]) ht hc
    change (quadCost 1 : ℝ) ≤ 2*Nine.QuadrilateralHull.quadArea (0,h) (c,0) (1,d) (f,1) at hq
    norm_num [Factor.expr,quadCost,eval_minus,eval_times,eval_k,eval_v,coordinates,
      Nine.QuadrilateralHull.quadArea,sarea] at hq ⊢
    linarith only [hq]
  | quadFour q ps =>
    obtain ⟨a,b,c,d⟩ := q
    have hq := quad_four_checked (q := (a,b,c,d)) (ps := ps) S.domain ht hc
    simp only [Factor.expr,eval_plus,eval_minus,eval_k,signedExpr_eval,Bracket.eval,sgArea,ite_true]
    unfold Nine.QuadrilateralHull.quadArea at hq
    norm_num at hq ⊢
    linarith only [hq]
  | mesh l sg i =>
    simp only [Factor.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact mesh_factor S.domain ht hc.1 hc.2

structure PolynomialFactor where
  witness : Factor
  polynomial : Polynomial

def PolynomialFactor.check (f : PolynomialFactor) (m : Fin 3) (tb : List SFact) : Bool :=
  f.witness.check m tb && samePoly f.witness.expr (physicalExpr v f.polynomial)

theorem Core.factors_nonnegative (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {fs : List PolynomialFactor}
    (hc : fs.all (fun f => f.check m tb) = true) :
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

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
