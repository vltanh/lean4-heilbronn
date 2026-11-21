module

public import Heilbronn.Ten.OneCorner.TopTriple.ScalarStage
public import Heilbronn.Ten.OneCorner.TopTriple.TopFactors
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.BoundFactors

/-! Physical coordinate contractions using actual area endpoints and relations. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate Cert Expr
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt Relation SignedPoly polarity polygon5OK)
open CentralPairThreeCaps (endpointOK endpointExpr endpointExpr_nonneg physicalExpr physicalExpr_eval samePoly
  samePoly_sound relationExpr relationExpr_eval signedExpr signedExpr_eval)

structure EarEnvelope where
  polygon : PentagonEars
  replaceX : Bool
  ceiling : SignedSeed

def EarEnvelope.triples (p : EarEnvelope) : Bracket × Bracket × Bracket :=
  let (a,b,_,d,e) := p.polygon.hull
  ((a,b,e),(a,d,e),(a,b,d))

def EarEnvelope.check (scope : Scope) (box : Box) (tb : List SFact) (rs : Array Endpoint) (p : EarEnvelope) : Bool :=
  p.polygon.check scope box tb rs &&
    p.ceiling.check scope box tb rs (if p.replaceX then p.triples.1 else p.triples.2.1) p.polygon.positive false

def EarEnvelope.expression (p : EarEnvelope) : Expr :=
  let (X,Y,Z) := p.triples
  let x := signedExpr X p.polygon.positive
  let y := signedExpr Y p.polygon.positive
  let z := signedExpr Z p.polygon.positive
  (if p.replaceX then k p.ceiling.value*y else x*k p.ceiling.value) - k p.polygon.rate*(x-z)

theorem EarEnvelope.sound {scope : Scope} {box : Box} {x : ℕ → ℝ} {tb : List SFact}
    (S : LowerCentralSidePair.Domain (physicalPoint x)) (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    (hb : box.Holds (tableCoordinates scope.hasLower x)) {rs : Array Endpoint}
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint x)))
    {p : EarEnvelope} (hc : p.check scope box tb rs = true) : 0 ≤ p.expression.eval x := by
  simp only [check,Bool.and_eq_true] at hc
  rcases hword : p.polygon.hull with ⟨a,b,c,d,e⟩
  let V := physicalPoint x
  let X := sgArea p.polygon.positive (sarea (V a) (V b) (V e))
  let Y := sgArea p.polygon.positive (sarea (V a) (V d) (V e))
  let Z := sgArea p.polygon.positive (sarea (V a) (V b) (V d))
  have eRaw : p.polygon.terms.evaluate V = X*Y-(p.polygon.rate : ℝ)*(X-Z) := by
    cases sg : p.polygon.positive <;>
      simp only [PentagonEars.terms,supportTerms,hword,SignedPoly.evaluate,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Bracket.eval,List.prod_cons,List.prod_nil,Rat.cast_one,Rat.cast_neg,Rat.cast_mul,
        sg,polarity,sgArea,ite_true,ite_false,Bool.false_eq_true,X,Y,Z] <;> ring
  have good : 0 ≤ X*Y-(p.polygon.rate : ℝ)*(X-Z) :=
    eRaw ▸ p.polygon.nonneg S ht hb hr hc.1
  have poly : polygon5OK tb (a,b,c,d,e) p.polygon.positive = true := by
    have hp := hc.1
    simp only [PentagonEars.check,hword,Bool.and_eq_true] at hp
    exact hp.1.1.1.1.1.1.1.1
  have x₀ : 0 ≤ X := by
    have h' := Pentagon.hasSign_sound ht
      (List.all_eq_true.mp (show _ = true from poly) (a,b,e) (by simp))
    change 0 ≤ sgArea p.polygon.positive (Bracket.eval V (a,b,e))
    rw [sgArea_eq_abs h']
    exact abs_nonneg _
  have y₀ : 0 ≤ Y := by
    have h' := Pentagon.hasSign_sound ht
      (List.all_eq_true.mp (show _ = true from poly) (a,d,e) (by simp))
    change 0 ≤ sgArea p.polygon.positive (Bracket.eval V (a,d,e))
    rw [sgArea_eq_abs h']
    exact abs_nonneg _
  have bound := SignedSeed.sound S ht hb hr hc.2
  cases hq : p.replaceX
  · change sgArea p.polygon.positive
       (Bracket.eval V (if p.replaceX then p.triples.1 else p.triples.2.1)) ≤ (p.ceiling.value : ℝ) at bound
    have hle : Y ≤ (p.ceiling.value : ℝ) := by
      simpa only [hq,ite_false,Bool.false_eq_true,triples,hword,Bracket.eval,Y] using bound
    have hm := mul_le_mul_of_nonneg_left hle x₀
    have out : 0 ≤ X*(p.ceiling.value : ℝ)-(p.polygon.rate : ℝ)*(X-Z) := by linarith only [hm,good]
    simpa [expression,hq,triples,hword,signedExpr_eval,Bracket.eval,X,Y,Z] using out
  · change sgArea p.polygon.positive
       (Bracket.eval V (if p.replaceX then p.triples.1 else p.triples.2.1)) ≤ (p.ceiling.value : ℝ) at bound
    have hle : X ≤ (p.ceiling.value : ℝ) := by
      simpa only [hq,ite_true,triples,hword,Bracket.eval,X] using bound
    have hm := mul_le_mul_of_nonneg_right hle y₀
    have out : 0 ≤ (p.ceiling.value : ℝ)*Y-(p.polygon.rate : ℝ)*(X-Z) := by linarith only [hm,good]
    simpa [expression,hq,triples,hword,signedExpr_eval,Bracket.eval,X,Y,Z] using out

inductive TopFactor
  | earP | earQ | extremeBudget | extremeSum | deficits
  | budgetP | budgetQ | budgetR
  | innerX | innerY | baryPX | baryPY | baryQX | baryQY

def TopFactor.expr : TopFactor → Expr
  | .earP => (v 9-v 2)*(v 8-v 10)-k (93/1000)
  | .earQ => (v 11-v 9)*(v 10-v 3)-k (93/1000)
  | .extremeBudget => (v 8-v 3)*(v 11-v 2)-k (4*(93/1000))
  | .extremeSum => v 8+v 11-k (17029/10000)
  | .deficits => k 3*(k 1-v 2)*(k 1-v 3)-k 5*(k 1-v 2)*(k 1-v 8)-
      k 5*(k 1-v 3)*(k 1-v 11)-k (12*(93/1000))
  | .budgetP => (v 8-v 3)*(v 9-v 2)-k (3*(93/1000))
  | .budgetQ => (v 10-v 3)*(v 11-v 2)-k (3*(93/1000))
  | .budgetR => (v 12-v 3)*(v 13-v 2)-k (93/1000)
  | .innerX => (k 1-v 2)*(k 1-v 12)-k (93/1000)
  | .innerY => (k 1-v 3)*(k 1-v 13)-k (93/1000)
  | .baryPX => (k 1-v 12)*signedExpr (3,7,4) true-k (93/1000)*((k 1-v 3)+(k 1-v 8))
  | .baryPY => (k 1-v 13)*signedExpr (3,7,4) true-k (93/1000)*((k 1-v 2)+(k 1-v 9))
  | .baryQX => (k 1-v 12)*signedExpr (3,8,4) true-k (93/1000)*((k 1-v 3)+(k 1-v 10))
  | .baryQY => (k 1-v 13)*signedExpr (3,8,4) true-k (93/1000)*((k 1-v 2)+(k 1-v 11))

theorem Frame.top_factor_nonneg {h c d f : ℝ} {Y Z P Q R : Point} (S : Frame h c d f Y Z P Q R)
    (hw : WordHolds Chamber.pmmp.bits f P Q R) (t : TopFactor) :
    0 ≤ t.expr.eval (coordinates h c d f Y Z P Q R) := by
  have hpq : 0 < sarea (f,1) P Q := hw.1
  have hp := S.top_occupied_p hw
  have hq := S.top_occupied_q hw
  cases t <;> simp only [TopFactor.expr,eval_plus,eval_minus,eval_times,eval_k,eval_v,coordinates,
    signedExpr_eval,Bracket.eval,physicalPoint,sgArea,ite_true,Rat.cast_ofNat,Rat.cast_one,Rat.cast_div,
    Rat.cast_mul]
  · exact sub_nonneg.mpr (S.top_ear_floors hpq).1
  · exact sub_nonneg.mpr (S.top_ear_floors hpq).2
  · exact sub_nonneg.mpr (S.top_extreme_budget hpq)
  · exact sub_nonneg.mpr (S.top_deficit_bounds hpq).1
  · exact (S.top_deficit_bounds hpq).2
  · exact sub_nonneg.mpr hp.1
  · exact sub_nonneg.mpr hq.1
  · exact sub_nonneg.mpr S.top_last_budget
  · exact sub_nonneg.mpr hp.2.2.2.1
  · exact sub_nonneg.mpr hp.2.2.2.2
  · exact sub_nonneg.mpr hp.2.1
  · exact sub_nonneg.mpr hp.2.2.1
  · exact sub_nonneg.mpr hq.2.1
  · exact sub_nonneg.mpr hq.2.2.1

inductive CoordinateSource
  | endpoint (ref : ℕ) (t : Bracket) (sg : Bool)
  | relation (r : Relation)
  | pentagon (p : EarEnvelope)
  | order
  | topCost
  | height | width | lowerSum
  | top (factor : TopFactor)

def CoordinateSource.check (scope : Scope) (box : Box) (tb : List SFact) (rs : Array Endpoint) : CoordinateSource → Bool
  | .endpoint i t sg => decide (i < rs.size) && endpointOK tb t sg (recordAt rs i)
  | .relation r => ordinaryAllowed scope r && r.premise tb
  | .pentagon p => p.check scope box tb rs
  | .order => scope == .mmpm || scope == .bittt
  | .topCost | .height | .width => true
  | .lowerSum | .top _ => scope == .bittt

def CoordinateSource.expr (scope : Scope) (rs : Array Endpoint) : CoordinateSource → Expr
  | .endpoint i t sg => endpointExpr (recordAt rs i) t sg
  | .relation r => relationExpr r.terms
  | .pentagon p => p.expression
  | .order => v 0-v 1
  | .topCost => (k 1-v 2)*(k 1-v 3)-k (scope.chamber.rate*(93/1000))
  | .height => v 0-v 2
  | .width => v 1-v 3
  | .lowerSum => k (1-93/1000)-v 4-v 5
  | .top t => t.expr

section

variable {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

theorem Setting.coordinate_source (S : Setting scope h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {box : Box}
    (hb : box.Holds (tableCoordinates scope.hasLower z)) {rs : Array Endpoint}
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars V))
    (src : CoordinateSource) (hc : src.check scope box tb rs = true) : 0 ≤ (src.expr scope rs).eval z := by
  cases src with
  | endpoint i t sg =>
    simp only [CoordinateSource.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact endpointExpr_nonneg ht (by simpa [recordAt,Array.getElem?_eq_getElem hc.1] using hr i hc.1) hc.2
  | relation r =>
    simp only [CoordinateSource.check,Bool.and_eq_true] at hc
    rw [CoordinateSource.expr,relationExpr_eval]
    exact S.relation_nonneg ht hc.2 hc.1
  | pentagon p => exact p.sound S.toFrame.domain ht hb hr hc
  | order =>
    have ho : scope = .mmpm ∨ scope = .bittt := by simpa [CoordinateSource.check] using hc
    simpa [CoordinateSource.expr,coordinates] using sub_nonneg.mpr (S.order ho)
  | topCost =>
    have hc := S.toFrame.chamber_cost S.word
    simp [CoordinateSource.expr,coordinates]
    linarith only [hc]

  | height => simpa [CoordinateSource.expr,coordinates] using sub_nonneg.mpr S.anchors.2.1
  | width => simpa [CoordinateSource.expr,coordinates] using sub_nonneg.mpr S.anchors.2.2.2.2.1
  | lowerSum =>
    have e : scope = .bittt := by simpa [CoordinateSource.check] using hc
    have b := (S.toFrame.lower_costs (S.lower e)).2.2.2.2
    simp [CoordinateSource.expr,coordinates]
    linarith only [b]
  | top t =>
    have e : scope = .bittt := by simpa [CoordinateSource.check] using hc
    have w : WordHolds Chamber.pmmp.bits f P Q R := by
      simpa only [e,Scope.chamber] using S.word
    exact S.toFrame.top_factor_nonneg w t

end

structure CoordinateFactor where
  source : CoordinateSource
  polynomial : Polynomial

def CoordinateFactor.check (scope : Scope) (box : Box) (tb : List SFact) (rs : Array Endpoint) (p : CoordinateFactor) : Bool :=
  p.source.check scope box tb rs && tableSupport scope p.polynomial.support &&
    samePoly (physicalExpr v p.polynomial) (p.source.expr scope rs)

theorem CoordinateFactor.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {rs : Array Endpoint} (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))))
    {box : Box} (hb : box.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    {p : CoordinateFactor} (hc : p.check scope box tb rs = true) :
    0 ≤ p.polynomial.eval (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)) := by
  simp only [check,Bool.and_eq_true] at hc
  rw [eval_tableCoordinates hc.1.2]
  have e := samePoly_sound hc.2 (coordinates h c d f Y Z P Q R)
  simp only [physicalExpr_eval,eval_v] at e
  rw [e]
  exact S.coordinate_source ht hb hr p.source hc.1.1

structure CoordinateStage where
  factors : List CoordinateFactor
  updates : List Cut
  final : Box

def CoordinateStage.check (scope : Scope) (box : Box) (tb : List SFact) (rs : Array Endpoint)
    (stage : CoordinateStage) : Bool :=
  stage.factors.all (CoordinateFactor.check scope box tb rs) &&
    fastRefineBox (stage.factors.map CoordinateFactor.polynomial) box stage.updates == some stage.final

theorem refineBox_append (factors : List Polynomial) (b : Box) (xs ys : List Cut) :
    refineBox factors b (xs ++ ys) =
      (refineBox factors b xs).bind (fun next => refineBox factors next ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append,refineBox]
    split_ifs
    · exact ih _
    · rfl

theorem fastRefineBox_append (factors : List Polynomial) (b : Box) (xs ys : List Cut) :
    fastRefineBox factors b (xs ++ ys) =
      (fastRefineBox factors b xs).bind (fun next => fastRefineBox factors next ys) := by
  simp only [fastRefineBox_eq,refineBox_append]

theorem fastRefineBox_compose {factors : List Polynomial} {b mid final : Box} {xs ys : List Cut}
    (h₁ : fastRefineBox factors b xs = some mid)
    (h₂ : fastRefineBox factors mid ys = some final) :
    fastRefineBox factors b (xs ++ ys) = some final := by
  rw [fastRefineBox_append,h₁]
  exact h₂

theorem CoordinateStage.check_of_parts {scope : Scope} {b : Box} {tb : List SFact}
    {rs : Array Endpoint} {s : CoordinateStage}
    (hf : s.factors.all (CoordinateFactor.check scope b tb rs) = true)
    (hr : fastRefineBox (s.factors.map CoordinateFactor.polynomial) b s.updates = some s.final) :
    s.check scope b tb rs = true := by
  simp [check,hf,hr]

theorem CoordinateStage.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {rs : Array Endpoint} (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))))
    {box : Box} (hb : box.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    {stage : CoordinateStage} (hc : stage.check scope box tb rs = true) :
    stage.final.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hc
  apply refineBox_sound hb _ (by simpa only [fastRefineBox_eq] using hc.2)
  intro p hp
  obtain ⟨factor,hf,rfl⟩ := List.mem_map.mp hp
  exact CoordinateFactor.sound S ht hr hb (hc.1 factor hf)

end Heilbronn.Ten.OneCorner.TopTriple
