module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AffineTerminal

/-! Physical factors for actual area endpoints and the contact inequalities. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr SignTrace Cover
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint valid areaVars areaIndex signed_areaVars_index
  signedPoly signedPoly_eval SignedPoly Relation)
open Pentagon (areaQuadOK)

def signedExpr (t : Bracket) (sg : Bool) : Expr := physicalExpr v (signedPoly t sg)

theorem signedExpr_eval (x : ℕ → ℝ) (t : Bracket) (sg : Bool) :
    (signedExpr t sg).eval x = sgArea sg (t.eval (physicalPoint x)) := by
  simp [signedExpr,physicalExpr_eval,eval_v,signedPoly_eval]

def relationExpr (p : SignedPoly) : Expr :=
  sumExpr (p.map (fun (c,ts) => k c*productExpr (ts.map (fun t => signedExpr t true))))

theorem relationExpr_eval (x : ℕ → ℝ) (p : SignedPoly) :
    (relationExpr p).eval x = SignedPoly.evaluate p (physicalPoint x) := by
  simp [relationExpr,LowerCentralSidePair.SignedPoly.evaluate,sumExpr_eval,
    productExpr_eval,signedExpr_eval,sgArea,List.map_map,Function.comp_def]

def absoluteKnown (tb : List SFact) (t : Bracket) (sg : Bool) : Bool :=
  valid t && t.read tb == some sg

def endpointOK (tb : List SFact) (t : Bracket) (sg : Bool) (e : Endpoint) : Bool :=
  absoluteKnown tb t sg && e.index == areaIndex t

theorem endpoint_cast {x : ℕ → ℝ} {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {t : Bracket} {sg : Bool} {e : Endpoint}
    (ho : e.Holds (areaVars (physicalPoint x))) (hc : endpointOK tb t sg e = true) :
    if e.lower then (e.value : ℝ) ≤ (signedExpr t sg).eval x else (signedExpr t sg).eval x ≤ (e.value : ℝ) := by
  simp only [endpointOK,absoluteKnown,Bool.and_eq_true,beq_iff_eq] at hc
  rw [signedExpr_eval,signed_areaVars_index t sg ht hc.1.1 hc.1.2,← hc.2]
  exact ho

def endpointExpr (e : Endpoint) (t : Bracket) (sg : Bool) : Expr :=
  if e.lower then signedExpr t sg-k e.value else k e.value-signedExpr t sg

theorem endpointExpr_nonneg {x : ℕ → ℝ} {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {t : Bracket} {sg : Bool} {e : Endpoint}
    (ho : e.Holds (areaVars (physicalPoint x))) (hc : endpointOK tb t sg e = true) :
    0 ≤ (endpointExpr e t sg).eval x := by
  have h := endpoint_cast ht ho hc
  cases he : e.lower <;>
    simp only [endpointExpr,he,Bool.false_eq_true,ite_false,ite_true,eval_minus,eval_k] at h ⊢ <;>
    exact sub_nonneg.mpr h

def elementary : Fin 7 → Expr
  | 0 => v 0-v 2
  | 1 => v 1-v 3
  | 2 => v 0-v 1
  | 3 => v 2*v 1*(k 1-v 1)-k (93/1000)
  | 4 => v 3*v 0*(k 1-v 0)-k (93/1000)
  | 5 => (k 1-v 2)*(k 1-v 3)-k (93/1000)
  | _ => k (1-8*(93/1000))-(v 0-v 2)*(v 1-v 3)

def cappedContact : Fin 4 → Bracket
  | 0 => (1,2,3)
  | 1 => (1,2,4)
  | 2 => (1,3,4)
  | _ => (2,3,4)

def contactCapExpr : Fin 4 → Expr
  | 0 => v 0
  | 1 => v 1
  | 2 => k 1-v 2
  | _ => k 1-v 3

inductive UpperReference
  | scalar (ref : ℕ)
  | contact (i : Fin 4)

def UpperReference.check (ref : UpperReference) (tb : List SFact) (rs : Array Endpoint)
    (t : Bracket) (sg : Bool) : Bool :=
  match ref with
  | .scalar i => endpointOK tb t sg (LowerCentralSidePair.recordAt rs i) && !(LowerCentralSidePair.recordAt rs i).lower
  | .contact i => absoluteKnown tb t sg && areaIndex t == areaIndex (cappedContact i)

def UpperReference.expr (ref : UpperReference) (rs : Array Endpoint) : Expr :=
  match ref with
  | .scalar i => k (LowerCentralSidePair.recordAt rs i).value
  | .contact i => contactCapExpr i

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

theorem Core.elementary_nonneg (S : Core h c d f Y Z P Q R) (i : Fin 7) :
    0 ≤ (elementary i).eval z := by
  fin_cases i <;> norm_num [elementary,coordinates]
  · exact S.anchors.2.1
  · exact S.anchors.2.2.2.2.1
  · exact S.order
  · linarith only [S.right_support.2.1]
  · linarith only [S.left_support.2.1]
  · linarith only [S.top_support]
  · have ht := S.initial_signs
    have hc : areaQuadOK initial (1,2,3,4) true [5,6] = true := by decide +kernel
    have h := S.domain.quad_checked ht hc
    norm_num [Pentagon.quadCost,Pentagon.σ,Nine.QuadrilateralHull.quadArea,physicalPoint,coordinates,sarea] at h
    linarith only [h]

private theorem Core.contact_cap (S : Core h c d f Y Z P Q R) (i : Fin 4) :
    A (areaIndex (cappedContact i)) ≤ (contactCapExpr i).eval z := by
  have ht := S.initial_signs
  have h (i : Fin 4) : sgArea true ((cappedContact i).eval V) = A (areaIndex (cappedContact i)) := by
    apply signed_areaVars_index _ _ ht <;> fin_cases i <;> decide +kernel
  rw [← h]
  fin_cases i <;> norm_num [contactCapExpr,cappedContact,coordinates,physicalPoint,sgArea,Bracket.eval,sarea]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
      (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.2.2.2.1) (S.anchors.1.trans_le S.anchors.2.1).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
      (sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.2.2.2.1)
      (sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le))]

theorem Core.upper_ref (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {ref : UpperReference} {t : Bracket} {sg : Bool} (hc : ref.check tb rs t sg = true) :
    (signedExpr t sg).eval z ≤ (ref.expr rs).eval z := by
  cases ref with
  | scalar i =>
    simp only [UpperReference.check,Bool.and_eq_true,Bool.not_eq_true'] at hc
    have h := endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr i) hc.1
    simpa [hc.2,UpperReference.expr] using h
  | contact i =>
    simp only [UpperReference.check,absoluteKnown,Bool.and_eq_true,beq_iff_eq] at hc
    rw [signedExpr_eval,signed_areaVars_index t sg ht hc.1.1 hc.1.2,hc.2]
    exact S.contact_cap i

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
