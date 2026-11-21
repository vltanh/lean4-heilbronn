module

public import Heilbronn.Ten.OneCorner.TopTriple.Stages

/-! Weighted polynomial contradictions in coordinates and actual unsigned areas. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate Cert Expr
open CentralPairThreeCaps (absoluteKnown signedExpr signedExpr_eval physicalExpr physicalExpr_eval
  productExpr productExpr_eval sumExpr sumExpr_eval samePoly samePoly_sound
  linearizedNonneg linearizedNonneg_sound record_sound)
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaIndex areaVars scalarBox ScalarBox SignedPoly Relation signedPoly
  signed_areaVars_index recordAt select scalarBox_sound polynomialMaximum polynomialMaximum_sound)

def liftedValues (scope : Scope) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 14 then tableCoordinates scope.hasLower x i else areaVars (physicalPoint x) (i-14)

def liftedBox (b : Box) (a : ScalarBox) : ScalarBox :=
  (fun i => if i < 14 then b.lower i else a.1 (i-14),
   fun i => if i < 14 then b.upper i else a.2 (i-14))

theorem liftedBox_sound {scope : Scope} {x : ℕ → ℝ} {b : Box} {a : ScalarBox}
    (hb : b.Holds (tableCoordinates scope.hasLower x)) (ha : a.Holds (areaVars (physicalPoint x))) :
    (liftedBox b a).Holds (liftedValues scope x) := by
  intro i
  by_cases hi : i < 14
  · simpa [ScalarBox.Holds,liftedBox,liftedValues,hi] using hb i
  · simpa [ScalarBox.Holds,liftedBox,liftedValues,hi] using ha (i-14)

inductive LiftAtom
  | coordinate (i : ℕ)
  | area (t : Bracket) (sg : Bool)

def LiftAtom.index : LiftAtom → ℕ
  | .coordinate i => i
  | .area t _ => 14+areaIndex t

def LiftAtom.pointExpr : LiftAtom → Expr
  | .coordinate i => v i
  | .area t sg => signedExpr t sg

def LiftAtom.check (scope : Scope) (tb : List SFact) : LiftAtom → Bool
  | .coordinate i => decide (i < 14) && tableSupport scope [i]
  | .area t sg => absoluteKnown tb t sg && tableSupport scope (signedPoly t sg).support

theorem LiftAtom.sound {scope : Scope} {x : ℕ → ℝ} {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {a : LiftAtom} (hc : a.check scope tb = true) :
    a.pointExpr.eval x = liftedValues scope x a.index := by
  cases a with
  | coordinate i =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [tableSupport,Bool.or_eq_true,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,bne_iff_ne] at hc
    rcases hc.2 with hs | ⟨h4,h5⟩
    · simp [pointExpr,index,liftedValues,hc.1,tableCoordinates,hs]
    · simp [pointExpr,index,liftedValues,hc.1,tableCoordinates,h4,h5]
  | area t sg =>
    simp only [check,absoluteKnown,Bool.and_eq_true,beq_iff_eq] at hc
    rw [pointExpr,signedExpr_eval,signed_areaVars_index t sg ht hc.1.1 hc.1.2]
    simp [liftedValues,index,show ¬14+areaIndex t < 14 by omega]

abbrev LiftPolynomial := List (ℚ × List LiftAtom)

def LiftPolynomial.index (p : LiftPolynomial) : Polynomial :=
  p.map fun (q,is) => (q,is.map LiftAtom.index)

def LiftPolynomial.pointExpr (p : LiftPolynomial) : Expr :=
  sumExpr (p.map fun (q,is) => k q*productExpr (is.map LiftAtom.pointExpr))

def LiftPolynomial.check (scope : Scope) (tb : List SFact) (p : LiftPolynomial) : Bool :=
  p.all fun (_,is) => is.all (LiftAtom.check scope tb)

theorem LiftPolynomial.sound {scope : Scope} {x : ℕ → ℝ} {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {p : LiftPolynomial}
    (hc : p.check scope tb = true) :
    p.pointExpr.eval x = p.index.eval (liftedValues scope x) := by
  simp only [LiftPolynomial.check,List.all_eq_true] at hc
  unfold LiftPolynomial.pointExpr LiftPolynomial.index IntervalCertificate.Polynomial.eval
  simp only [sumExpr_eval,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro ⟨q,is⟩ hm
  simp only [eval_times,eval_k,productExpr_eval,List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro a ha
  exact a.sound ht (hc _ hm a ha)

def coordinateDistance (b : ScalarBox) (i : ℕ) (lower : Bool) : Expr :=
  if lower then v i-k (b.1 i) else k (b.2 i)-v i

theorem coordinateDistance_nonneg {b : ScalarBox} {x : ℕ → ℝ} (hb : b.Holds x) (i : ℕ) (lower : Bool) :
    0 ≤ (coordinateDistance b i lower).eval x := by
  cases lower
  · simpa [coordinateDistance] using sub_nonneg.mpr (hb i).2
  · simpa [coordinateDistance] using sub_nonneg.mpr (hb i).1

inductive LiftFactor
  | identity (p : LiftPolynomial)
  | relation (r : Relation)
  | rectangle (i j : ℕ) (lowerI lowerJ : Bool)
  | physical (p : CoordinateFactor) (extra : Option (ℕ × Bool))

def LiftFactor.check (scope : Scope) (b : Box) (tb : List SFact) (rs : Array Endpoint) : LiftFactor → Bool
  | .identity p => p.check scope tb && samePoly p.pointExpr (k 0)
  | .relation r => ordinaryAllowed scope r && (r.index tb true).isSome
  | .rectangle .. => true
  | .physical p _ => p.check scope b tb rs && p.polynomial.support.all (fun i => decide (i < 14))

def LiftFactor.expr (b : ScalarBox) (tb : List SFact) : LiftFactor → Expr
  | .identity p => physicalExpr v p.index
  | .relation r => physicalExpr (fun i => v (14+i)) ((r.index tb true).getD [])
  | .rectangle i j l m => coordinateDistance b i l*coordinateDistance b j m
  | .physical p extra =>
    let e := physicalExpr v p.polynomial
    extra.elim e (fun (i,sg) => e*coordinateDistance b i sg)

section

variable {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "x" => liftedValues scope z

theorem Setting.lift_factor (S : Setting scope h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {box : Box} (hb : box.Holds (tableCoordinates scope.hasLower z))
    {rs : Array Endpoint} (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars V))
    {a : ScalarBox} (ha : a.Holds (areaVars V)) {fct : LiftFactor}
    (hf : fct.check scope box tb rs = true) : 0 ≤ (fct.expr (liftedBox box a) tb).eval x := by
  have hl := liftedBox_sound hb ha
  cases fct with
  | identity p =>
    simp only [LiftFactor.check,Bool.and_eq_true] at hf
    have hp := p.sound ht hf.1
    rw [samePoly_sound hf.2 z,eval_k,Rat.cast_zero] at hp
    simpa only [LiftFactor.expr,physicalExpr_eval,eval_v,← hp] using (le_refl (0 : ℝ))
  | relation r =>
    simp only [LiftFactor.check,Bool.and_eq_true] at hf
    rcases he : r.index tb true with _ | p
    · simp [he] at hf
    have h := S.index_nonnegative ht he hf.1
    have e (i : ℕ) : x (14+i) = areaVars V i := by simp [liftedValues,show ¬14+i < 14 by omega]
    simpa only [LiftFactor.expr,he,Option.getD_some,physicalExpr_eval,eval_v,e] using h
  | rectangle i j l m =>
    exact mul_nonneg (coordinateDistance_nonneg hl i l) (coordinateDistance_nonneg hl j m)
  | physical p extra =>
    simp only [LiftFactor.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hf
    have hp := CoordinateFactor.sound S ht hr hb hf.1
    have hp' : 0 ≤ (physicalExpr v p.polynomial).eval x := by
      rw [physicalExpr_eval]
      have e : p.polynomial.eval x = p.polynomial.eval (tableCoordinates scope.hasLower z) :=
        Polynomial.eval_congr _ fun i hi => by simp [liftedValues,hf.2 i hi]
      simpa only [eval_v,e] using hp
    rcases extra with _ | ⟨i,sg⟩
    · exact hp'
    · exact mul_nonneg hp' (coordinateDistance_nonneg hl i sg)

end

structure LiftedTerminal where
  factors : List LiftFactor
  weights : List ℤ
  sum : Polynomial
  boxRefs : List ℕ

def LiftedTerminal.check (scope : Scope) (b : Box) (tb : List SFact) (rs : Array Endpoint)
    (t : LiftedTerminal) : Bool :=
  let box := liftedBox b (scalarBox (select rs t.boxRefs))
  let fs := t.factors.map (LiftFactor.expr box tb)
  let ws := t.weights.zipIdx.map (fun (w,i) => (w,[i]))
  t.factors.all (LiftFactor.check scope b tb rs) &&
    linearizedNonneg fs ws (physicalExpr v t.sum) &&
    t.sum.support.all (fun i => decide (0 ≤ box.1 i)) &&
    decide (polynomialMaximum t.sum box < 0)

theorem LiftedTerminal.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {b : Box} {tb : List SFact} {rs : Array Endpoint}
    (hb : b.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))))
    {t : LiftedTerminal} (hc : t.check scope b tb rs = true) : False := by
  simp only [LiftedTerminal.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  let z := coordinates h c d f Y Z P Q R
  let V := physicalPoint z
  let x := liftedValues scope z
  have base := S.toFrame.domain.area_vars
  have ha : (scalarBox (select rs t.boxRefs)).Holds (areaVars V) := by
    apply scalarBox_sound base
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact record_sound (base 0).1 hr i
  have hf := linearizedNonneg_sound hc.1.1.2 x (fun e he => by
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
    exact S.lift_factor ht hb hr ha (hc.1.1.1 f hm))
  rw [physicalExpr_eval] at hf
  simp only [eval_v] at hf
  have sup := polynomialMaximum_sound (liftedBox_sound hb ha) hc.1.2
  exact (not_lt_of_ge (hf.trans sup)) (by exact_mod_cast hc.2)

end Heilbronn.Ten.OneCorner.TopTriple
