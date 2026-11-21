module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.Intervals
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Factors
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.MeshCosts

/-! Actual area costs, lower-fan slacks, and top-cap projection factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerThreeTop (unitBounds budgetExpr topExpr upperQuadExpr)
open Pentagon (MeshLabels hasSign_sound)
open TwoLowerCentralTwoTop (meshExpr mesh_factor)
open TopPair (SideWitness)
open Nine.SixBoundary (transpose)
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
  | sideSupport (right : Bool)
  | sideCoordinate (p : Fin 3) (right vertical : Bool)
  | mesh (l : MeshLabels) (sg : Bool) (i : ℕ)

def baseOK (f : TwoLowerThreeTop.Factor) (tb : List SFact) : Bool :=
  match f with
  | .budget i => decide (i ≠ 3)
  | _ => f.check tb

def Factor.check (f : Factor) (m : Fin 6) (tb : List SFact) : Bool :=
  match f with
  | .base f => baseOK f tb
  | .topBudget => true
  | .centralBudget => areaQuadOK tb (1,2,3,4) true [7+(centralIndex m).val]
  | .sideSupport r => r == isRight m
  | .sideCoordinate p r _ => p == sideIndex m && r == isRight m
  | .mesh l sg i => meshOK tb l sg && decide (i ≤ 4)

def Factor.expr : Factor → Expr
  | .base f => f.expr
  | .topBudget => (k 1-v 2)*(k 1-v 3)-k (93/1000)
  | .centralBudget => k 1-(v 0-v 2)*(v 1-v 3)-k (449/1000)
  | .sideSupport r => if r then v 2*v 1*(k 1-v 1)-k (93/1000)
      else v 3*v 0*(k 1-v 0)-k (93/1000)
  | .sideCoordinate p r vert =>
    let X := v (8+2*p.val)
    let Y := v (9+2*p.val)
    if r then (if vert then v 2-Y else X-v 1)-k (93/1000)
    else (if vert then Y-v 0 else v 3-X)-k (93/1000)
  | .mesh l sg i => meshExpr l sg i

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}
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

theorem side_projection {h c d f : ℝ} {X : Point} (ha : C1Anchors h c d f) (hS : SideWitness c d X) :
    (93/1000 : ℝ) ≤ X.1-c ∧ (93/1000 : ℝ) ≤ d-X.2 := by
  have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have h0 : 0 ≤ 1-c := sub_nonneg.mpr ha.2.2.2.2.2.le
  have hD := ha.2.1.trans ha.2.2.1.le
  have hx : (93/1000 : ℝ) ≤ d*(X.1-c) := by
    nlinarith only [hS.area,mul_nonneg h0 hS.square.2.2.1]
  have hx' := nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 93/1000).trans hx) ha.1
  have hy : (93/1000 : ℝ) ≤ (1-c)*(d-X.2) := by
    nlinarith only [hS.area,mul_nonneg ha.1.le (sub_nonneg.mpr hS.square.2.1)]
  exact ⟨by nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hD) hx'],
    by nlinarith only [hy,mul_nonneg hc.le (sub_nonneg.mpr hS.below.le)]⟩

theorem Core.factor_nonneg (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {f : Factor} (hc : f.check m tb = true) :
    0 ≤ f.expr.eval z := by
  cases f with
  | base f => exact S.base_nonneg ht hc
  | topBudget =>
    norm_num [Factor.expr,coordinates]
    linarith only [S.top_floor]
  | centralBudget =>
    have hq := S.domain.quad_checked (q := (1,2,3,4)) (ps := [7+(centralIndex m).val]) ht hc
    change (quadCost 1 : ℝ) ≤ 2*Nine.QuadrilateralHull.quadArea (0,h) (c,0) (1,d) (f,1) at hq
    norm_num [Factor.expr,quadCost,eval_minus,eval_times,eval_k,eval_v,coordinates,
      Nine.QuadrilateralHull.quadArea,sarea] at hq ⊢
    linarith only [hq]
  | sideSupport r =>
    have hr : r = isRight m := beq_iff_eq.mp hc
    cases r
    · have hs := (S.left_side hr.symm).side
      norm_num [Factor.expr,coordinates]
      linarith only [hs]
    · have hs := (S.right_side hr.symm).side
      norm_num [Factor.expr,coordinates]
      linarith only [hs]
  | sideCoordinate p r vert =>
    simp only [Factor.check,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨hp,hr⟩ := hc
    let T := (![P,Q,R] : Fin 3 → Point) p
    have ex : z (8+2*p.val) = T.1 := by fin_cases p <;> rfl
    have ey : z (9+2*p.val) = T.2 := by fin_cases p <;> rfl
    have eH : z 0 = h := rfl
    have eC : z 1 = c := rfl
    have eD : z 2 = d := rfl
    have eF : z 3 = f := rfl
    cases r
    · obtain ⟨hh,hf⟩ : (93/1000 : ℝ) ≤ T.2-h ∧ (93/1000 : ℝ) ≤ f-T.1 := by
        simpa only [T,hp,transpose] using side_projection (anchors_transpose S.anchors) (S.left_side hr.symm)
      cases vert <;> norm_num [Factor.expr,eval_v,eval_k,eval_minus,ex,ey,eH,eF] <;> linarith only [hh,hf]
    · obtain ⟨hh,hf⟩ : (93/1000 : ℝ) ≤ T.1-c ∧ (93/1000 : ℝ) ≤ d-T.2 := by
        simpa only [T,hp] using side_projection S.anchors (S.right_side hr.symm)
      cases vert <;> norm_num [Factor.expr,eval_v,eval_k,eval_minus,ex,ey,eC,eD] <;> linarith only [hh,hf]
  | mesh l sg i =>
    simp only [Factor.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact mesh_factor S.domain ht hc.1 hc.2

structure PolynomialFactor where
  witness : Factor
  polynomial : Polynomial

def PolynomialFactor.check (f : PolynomialFactor) (m : Fin 6) (tb : List SFact) : Bool :=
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

end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
