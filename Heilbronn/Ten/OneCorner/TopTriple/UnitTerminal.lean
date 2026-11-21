module

public import Heilbronn.Ten.OneCorner.TopTriple.Lifted

/-! Capped products and normalized cubic certificates on the inherited box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate Cert Expr
open CentralPairThreeCaps (EnvelopeTerm signedExpr signedExpr_eval endpointOK physicalExpr
  productExpr sumExpr sumExpr_eval samePoly samePoly_sound relationExpr relationExpr_eval record_sound)
open TwoLowerSideTop (coordinates physicalPoint coord unitCoordinates unit_mem coord_eval)
open LowerCentralSidePair (Endpoint Relation areaVars recordAt signed_areaVars_index)

structure ProductEnvelope where
  coefficient : ℚ
  left : Bracket
  right : Bracket
  leftSign : Bool
  rightSign : Bool
  first : ℕ
  second : ℕ

def ProductEnvelope.term (e : ProductEnvelope) : EnvelopeTerm := ⟨e.coefficient,e.first,e.second⟩

def ProductEnvelope.check (tb : List SFact) (rs : Array Endpoint) (e : ProductEnvelope) : Bool :=
  endpointOK tb e.left e.leftSign (recordAt rs e.first) &&
  endpointOK tb e.right e.rightSign (recordAt rs e.second) && e.term.check rs

def ProductEnvelope.raw (e : ProductEnvelope) : Expr :=
  k e.coefficient*(signedExpr e.left e.leftSign*signedExpr e.right e.rightSign)

def ProductEnvelope.affine (rs : Array Endpoint) (e : ProductEnvelope) : Expr :=
  let a := (recordAt rs e.first).value
  let b := (recordAt rs e.second).value
  k e.coefficient*(k a*signedExpr e.right e.rightSign+k b*signedExpr e.left e.leftSign-k (a*b))

theorem ProductEnvelope.sound {x : ℕ → ℝ} (S : LowerCentralSidePair.Domain (physicalPoint x))
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    {rs : Array Endpoint} (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint x)))
    {e : ProductEnvelope} (hc : e.check tb rs = true) : e.raw.eval x ≤ (e.affine rs).eval x := by
  simp only [check,endpointOK,CentralPairThreeCaps.absoluteKnown,Bool.and_eq_true,beq_iff_eq] at hc
  have left := signed_areaVars_index e.left e.leftSign ht hc.1.1.1.1 hc.1.1.1.2
  have right := signed_areaVars_index e.right e.rightSign ht hc.1.2.1.1 hc.1.2.1.2
  have h := e.term.sound (S.area_vars 0).1 hr hc.2
  simp only [raw,affine,eval_times,eval_k,eval_plus,eval_minus,signedExpr_eval,left,right,← hc.1.1.2,← hc.1.2.2]
  exact h

structure AreaEnvelope where
  products : List ProductEnvelope
  linear : LiftPolynomial
  source : Option Relation

def AreaEnvelope.raw (e : AreaEnvelope) : Expr :=
  sumExpr (e.products.map ProductEnvelope.raw)+e.linear.pointExpr

def AreaEnvelope.affine (rs : Array Endpoint) (e : AreaEnvelope) : Expr :=
  sumExpr (e.products.map (ProductEnvelope.affine rs))+e.linear.pointExpr

def AreaEnvelope.check (tb : List SFact) (rs : Array Endpoint) (e : AreaEnvelope) : Bool :=
  e.products.all (ProductEnvelope.check tb rs) && match e.source with
  | none => samePoly e.raw (k 0)
  | some w => ordinaryAllowed .bittt w && w.premise tb && samePoly e.raw (relationExpr w.terms)

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem AreaEnvelope.sound (S : Setting .bittt h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    {rs : Array Endpoint} (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint x)))
    {e : AreaEnvelope} (hc : e.check tb rs = true) : 0 ≤ (e.affine rs).eval x := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at hc
  have hraw : 0 ≤ e.raw.eval x := by
    rcases hs : e.source with _ | w
    · have h : samePoly e.raw (k 0) = true := by simpa only [hs] using hc.2
      rw [samePoly_sound h x]
      simp
    · have h : (ordinaryAllowed .bittt w = true ∧ w.premise tb = true) ∧
          samePoly e.raw (relationExpr w.terms) = true := by
        simpa only [hs,Bool.and_eq_true] using hc.2
      rw [samePoly_sound h.2 x,relationExpr_eval]
      exact S.relation_nonneg ht h.1.2 h.1.1
  have hsum (ls : List ProductEnvelope) (hs : ∀ t ∈ ls, ProductEnvelope.check tb rs t = true) :
      (ls.map (fun t => t.raw.eval x)).sum ≤ (ls.map (fun t => (t.affine rs).eval x)).sum := by
    induction ls with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (t.sound S.toFrame.domain ht hr (hs t (by simp))) (ih (fun r hr => hs r (by simp [hr])))
  simp only [affine,raw,eval_plus,sumExpr_eval,List.map_map,Function.comp_def] at hraw ⊢
  exact hraw.trans (add_le_add (hsum e.products hc.1) le_rfl)

end

def scaleCoordinate (b : Box) : ℕ → ℚ × ℚ := fun i => (b.lower i,b.upper i)

def unitValues (b : Box) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if b.lower i < b.upper i then unitCoordinates (scaleCoordinate b) x i else 0

theorem unitValues_mem {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (i : ℕ) :
    0 ≤ unitValues b x i ∧ unitValues b x i ≤ 1 := by
  by_cases h : b.lower i < b.upper i
  · have hpos : (0 : ℝ) < (b.upper i : ℝ)-(b.lower i : ℝ) := by exact_mod_cast sub_pos.mpr h
    simp only [unitValues,h,ite_true,unitCoordinates,scaleCoordinate]
    exact ⟨div_nonneg (sub_nonneg.mpr (hb i).1) hpos.le, (div_le_iff₀ hpos).2 (by linarith only [(hb i).2])⟩
  · simp [unitValues,h]

theorem unitValues_coord {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (i : ℕ) :
    (coord (scaleCoordinate b) i).eval (unitValues b x) = x i := by
  simp only [coord,scaleCoordinate,eval_plus,eval_k,eval_times,eval_v,Rat.cast_sub]
  by_cases h : b.lower i < b.upper i
  · have hpos : (0 : ℝ) < (b.upper i : ℝ)-(b.lower i : ℝ) := by exact_mod_cast sub_pos.mpr h
    simp only [unitValues,h,ite_true,unitCoordinates,scaleCoordinate]
    field_simp
    ring
  · have hu : (b.upper i : ℝ) ≤ b.lower i := by exact_mod_cast le_of_not_gt h
    simp only [unitValues,h,ite_false,mul_zero,add_zero]
    exact le_antisymm (hb i).1 ((hb i).2.trans hu)

def inUnit (b : Box) : Expr → Expr
  | .var i => coord (scaleCoordinate b) i
  | .const q => k q
  | .add e f => inUnit b e + inUnit b f
  | .sub e f => inUnit b e - inUnit b f
  | .mul e f => inUnit b e * inUnit b f

theorem inUnit_eval {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (e : Expr) :
    (inUnit b e).eval (unitValues b x) = e.eval x := by
  induction e with
  | var i => exact unitValues_coord hb i
  | const q => rfl
  | add a b ha hbb => simp [inUnit,Expr.eval,ha,hbb]
  | sub a b ha hbb => simp [inUnit,Expr.eval,ha,hbb]
  | mul a b ha hbb => simp [inUnit,Expr.eval,ha,hbb]

inductive UnitFactor
  | endpoint (i : ℕ) (lower : Bool)
  | physical (p : CoordinateFactor)
  | envelope (p : AreaEnvelope)

def UnitFactor.check (b : Box) (tb : List SFact) (rs : Array Endpoint) : UnitFactor → Bool
  | .endpoint .. => true
  | .physical p => p.check .bittt b tb rs
  | .envelope p => p.check tb rs

def UnitFactor.expr (b : Box) (rs : Array Endpoint) : UnitFactor → Expr
  | .endpoint i lower => if lower then v i else k 1-v i
  | .physical p => inUnit b (physicalExpr v p.polynomial)
  | .envelope p => inUnit b (p.affine rs)

private theorem tableCoordinates_bittt (x : ℕ → ℝ) : tableCoordinates Scope.bittt.hasLower x = x := by
  funext i
  simp [tableCoordinates,Scope.hasLower]

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Setting.unit_factor (S : Setting .bittt h c d f Y Z P Q R)
    {b : Box} (hb : b.Holds (tableCoordinates Scope.bittt.hasLower x))
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {rs : Array Endpoint} (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars V))
    {fct : UnitFactor} (hc : fct.check b tb rs = true) : 0 ≤ (fct.expr b rs).eval (unitValues b x) := by
  have hbox : b.Holds x := by simpa only [tableCoordinates_bittt] using hb
  cases fct with
  | endpoint i lower =>
    have h := unitValues_mem hbox i
    cases lower
    · simpa [UnitFactor.expr] using sub_nonneg.mpr h.2
    · exact h.1
  | physical p =>
    simp only [UnitFactor.expr,inUnit_eval hbox,CentralPairThreeCaps.physicalExpr_eval,eval_v]
    have h := CoordinateFactor.sound S ht hr hb hc
    simpa only [tableCoordinates_bittt] using h
  | envelope p =>
    simp only [UnitFactor.expr,inUnit_eval hbox]
    exact p.sound S ht hr hc

end

structure UnitTerminal where
  factors : List UnitFactor
  weights : List (ℤ × List ℕ)

def UnitTerminal.check (b : Box) (tb : List SFact) (rs : Array Endpoint) (t : UnitTerminal) : Bool :=
  let es := t.factors.map (UnitFactor.expr b rs)
  t.factors.all (UnitFactor.check b tb rs) &&
    Cert.check es (TableCertificate.scaledWeights es t.weights)

theorem UnitTerminal.sound {h c d f : ℝ} {Y Z P Q R : Point} (S : Setting .bittt h c d f Y Z P Q R)
    {b : Box} (hb : b.Holds (tableCoordinates Scope.bittt.hasLower (coordinates h c d f Y Z P Q R)))
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {rs : Array Endpoint}
    (hr : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))))
    {t : UnitTerminal} (hc : t.check b tb rs = true) : False := by
  simp only [UnitTerminal.check,Bool.and_eq_true,List.all_eq_true] at hc
  let x := coordinates h c d f Y Z P Q R
  have hbox : b.Holds x := by simpa only [tableCoordinates_bittt,x] using hb
  apply TableCertificate.row_false _ t.weights hc.2 (unitValues b x) (unitValues_mem hbox)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact S.unit_factor hb ht hr (hc.1 f hf)

end Heilbronn.Ten.OneCorner.TopTriple
