module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.Intervals
public import Heilbronn.Ten.OneCorner.Pentagon.MeshCosts

/-! Geometric meanings of the signed triangle, pair, and cubic certificate factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open Cover SignTrace Cert Expr IntervalCertificate
open CentralPairThreeCaps (signedExpr signedExpr_eval spreadExpr domain_spread_nonneg samePoly samePoly_sound
  physicalExpr physicalExpr_eval)
open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (meshOK)
open LowerCentralThreeCaps (coordinates_mem_of leg_cost_of legCoordinate legAxis legIndex legOK)
open Pentagon (QuadLabels MeshLabels triangleCost quadCost areaTriangleOK areaQuadOK spreadOK labelsOK labelsOK_sound
  atLabels mesh_bounds)

inductive Factor
  | affine (i : Fin 7)
  | budget (i : Fin 4)
  | side (i : Fin 2) (vertical : Bool)
  | triangle (t : Bracket) (sg : Bool) (inside : List ℕ)
  | quad (q : QuadLabels) (inside : List ℕ)
  | drop (horizontal : Bool) (label : ℕ) (inside : List ℕ)
  | top (i : Fin 4) (inside : List ℕ)
  | spread (q : QuadLabels) (u w i j : ℕ) (sg : Bool) (rate : ℚ)
  | mesh (l : MeshLabels) (innerSum : Bool)

def Factor.check (f : Factor) (tb : List SFact) : Bool :=
  match f with
  | .affine _ | .budget _ | .side .. => true
  | .triangle t sg ps => areaTriangleOK tb t sg ps
  | .quad q ps => areaQuadOK tb q true ps
  | .drop hor j ps => legOK tb hor j ps
  | .top _ ps => areaTriangleOK tb (3,4,9) false ps
  | .spread q u w i j _ rate => spreadOK tb q true u w i j rate
  | .mesh l _ => meshOK tb l false

def affineExpr : Fin 7 → Expr
  | 0 => v 0-v 2
  | 1 => v 1-v 3
  | 2 => k 9*v 10-k 5*v 1-k 2-k 2*v 8
  | 3 => k 2*v 1+k 2*v 8+k 5-k 9*v 10
  | 4 => k 9*v 11-k 2*v 2-k 2*v 9
  | 5 => k 5*v 2+k 2*v 9-k 9*v 11
  | _ => k (1-93/1000)-v 4-v 5

def budgetExpr : Fin 4 → Expr
  | 0 => v 0*v 1-k (3*(93/1000))
  | 1 => v 2*v 1*(k 1-v 1)-k (93/1000)*(k 1+k 2*v 1)
  | 2 => (k 1-v 2)*(k 1-v 3)-k (93/1000)
  | _ => k (1-449/1000)-(v 0-v 2)*(v 1-v 3)

def sideExpr (i : Fin 2) (vertical : Bool) : Expr :=
  if vertical then v 2-v (9+2*i.val)-k (93/1000) else v (8+2*i.val)-v 1-k (93/1000)

def topExpr (i : Fin 4) (cost : ℚ) : Expr :=
  if i = 0 then v 12-v 3-k cost
  else if i = 1 then v 13-v 2-k cost
  else if i = 2 then (k 1-v 2)*(v 12-v 3)-k cost
  else (k 1-v 3)*(v 13-v 2)-k cost

def meshExpr (l : MeshLabels) (innerSum : Bool) : Expr :=
  let (a,b,c,y,z,x) := l
  if innerSum then
    signedExpr (b,y,z) true + signedExpr (a,z,x) true - signedExpr (c,y,x) true - k ((2427/500)*(93/1000))
  else k ((8/5)*(93/1000))+signedExpr (y,z,x) true

def Factor.expr : Factor → Expr
  | .affine i => affineExpr i
  | .budget i => budgetExpr i
  | .side i vertical => sideExpr i vertical
  | .triangle t sg ps => signedExpr t sg-k (triangleCost ps.length)
  | .quad (a,b,c,d) ps => signedExpr (a,b,c) true + signedExpr (a,c,d) true-k (quadCost ps.length)
  | .drop hor j ps => (if j < 5 then k 1 else v (legIndex hor j))-k (triangleCost ps.length)
  | .top i ps => topExpr i (triangleCost ps.length)
  | .spread q u w i j sg rate => spreadExpr q u w i j sg rate
  | .mesh l innerSum => meshExpr l innerSum

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "s" => (93/1000 : ℝ)

private theorem Core.side_slack (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hc : InCell h c d f (![Y,Z,P,Q,R] i) .right) :
    s ≤ (![Y,Z,P,Q,R] i).1-c ∧ s ≤ d-(![Y,Z,P,Q,R] i).2 := by
  let T : Point := ![Y,Z,P,Q,R] i
  have hT : T ∈ unitSquare := S.square i
  have hd := S.anchors.1
  have hc₀ := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hc₁ := S.anchors.2.2.2.2.2
  have ham := right_point_signed S.clearance i hc
  change s ≤ sarea (1,d) (c,0) T at ham
  have hy : T.2 < d := (right_point_coordinates S.anchors hT hc).1
  have hp : 0 < d*(T.1-c) := by
    dsimp [sarea] at ham
    nlinarith only [ham,mul_nonneg (sub_nonneg.mpr hc₁.le) hT.2.2.1]
  have hx := (pos_of_mul_pos_right hp hd.le).le
  have hdu := S.anchors.2.1.trans S.anchors.2.2.1.le
  dsimp [sarea] at ham
  change s ≤ T.1-c ∧ s ≤ d-T.2
  exact ⟨by nlinarith only [ham,mul_le_mul_of_nonneg_right hdu hx,
      mul_nonneg (sub_nonneg.mpr hc₁.le) hT.2.2.1],
    by nlinarith only [ham,mul_nonneg hd.le (sub_nonneg.mpr hT.2.1),
      mul_nonneg hc₀.le (sub_nonneg.mpr hy.le)]⟩

private theorem Core.mesh_nonnegative (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} (innerSum : Bool)
    (hc : meshOK tb l false = true) : 0 ≤ (meshExpr l innerSum).eval z := by
  rcases l with ⟨a,b,c,y,w,x⟩
  have hh := S.domain.mesh_labelled ht hc
  change labelsOK [c,a,b,w,y,x] = true ∧ 0 < sarea (V c) (V a) (V b) ∧ _ at hh
  obtain ⟨hL,hp,hmesh⟩ := hh
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hm := S.domain.selection [c,a,b,w,y,x] (by simp) hLt hnd
  have e : atLabels V [c,a,b,w,y,x] = ![V c,V a,V b,V w,V y,V x] := by
    funext i; fin_cases i <;> rfl
  rw [e] at hm
  have sq (i : ℕ) (hi : i ∈ [c,a,b,w,y,x]) : V i ∈ unitSquare :=
    S.domain.square_physical ⟨i,hLt i hi⟩
  have hA := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V c) (V a) (V b)
    (sq c (by simp)) (sq a (by simp)) (sq b (by simp))
  have ha : sarea (V c) (V a) (V b) ≤ 1 := by
    rw [triangleArea_eq,abs_of_pos hp] at hA
    linarith only [hA]
  obtain ⟨h₀,_,_,_,_,hk⟩ := mesh_bounds hp ha hmesh hm
  cases innerSum <;> norm_num [meshExpr,signedExpr_eval,Bracket.eval,sgArea,Pentagon.σ]
  · linarith only [hk,sarea_swap₁₃ (V y) (V w) (V x)]
  · linarith only [h₀,sarea_swap₂₃ (V c) (V y) (V x)]

theorem Core.factor_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {f : Factor} (hc : f.check tb = true) : 0 ≤ f.expr.eval z := by
  cases f with
  | affine i =>
    have af := S.toSideCore.pair_affine
    fin_cases i <;> norm_num [Factor.expr,affineExpr,coordinates]
    · exact S.anchors.2.1
    · exact S.anchors.2.2.2.2.1
    · linarith only [af.xLow]
    · linarith only [af.xHigh]
    · linarith only [af.yLow]
    · linarith only [af.yHigh]
    · linarith only [S.lower_sum]
  | budget i =>
    fin_cases i <;> norm_num [Factor.expr,budgetExpr,coordinates]
    · linarith only [S.lower_fan.1,S.lower_fan.2.1,S.lower_fan.2.2]
    · linarith only [S.pairSupport]
    · linarith only [(S.toSideCore.top_costs S.toSideCore.top_clearance).2.2]
    · have hb : areaQuadOK initial (1,2,3,4) true [6] = true := by decide +kernel
      have hd := S.domain.quad_checked S.initial_signs hb
      norm_num [quadCost,Nine.QuadrilateralHull.quadArea,physicalPoint,coordinates,sarea] at hd
      linarith only [hd]
  | side i vert =>
    have hp : s ≤ P.1-c ∧ s ≤ d-P.2 := S.side_slack 2 S.rightP
    have hq : s ≤ Q.1-c ∧ s ≤ d-Q.2 := S.side_slack 3 S.rightQ
    fin_cases i <;> cases vert <;> norm_num [Factor.expr,sideExpr,coordinates] <;>
      linarith only [hp.1,hp.2,hq.1,hq.2]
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
  | top i ps =>
    obtain ⟨hx,hy,_⟩ := S.top_triangle ht hc
    have hR := TopPair.top_position S.anchors (S.square 4) S.topR
    have hX := hx.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.1.le)
      (sub_nonneg.mpr hR.1.le))
    have hY := hy.trans (mul_le_mul_of_nonneg_right (sub_le_self 1 S.anchors.2.2.2.1.le)
      (sub_nonneg.mpr hR.2.le))
    fin_cases i <;> norm_num [Factor.expr,topExpr,Fin.ext_iff,coordinates] <;>
      linarith only [hX,hY,hx,hy]
  | spread q u w i j sg rate => exact domain_spread_nonneg S.anchors S.domain ht hc
  | mesh l innerSum => exact S.mesh_nonnegative ht innerSum hc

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

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
