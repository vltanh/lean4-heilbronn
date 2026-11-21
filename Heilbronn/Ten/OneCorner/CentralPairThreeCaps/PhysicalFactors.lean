module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.SupportFactors
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalIntervals

/-! Check that each literal polynomial gives the asserted geometric slack. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr SignTrace Cover IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt Relation SignedPoly PentagonLabels)
open Pentagon (QuadLabels spreadOK)

inductive PhysicalSource
  | endpoint (t : Bracket) (sg : Bool) (ref : ℕ)
  | relation (r : Relation) (sg : Bool)
  | elementary (i : Fin 7)
  | pentagon (hull : PentagonLabels) (sg axis : Bool) (cap : UpperReference)
  | quadSupport (hull : QuadLabels) (axis : Bool) (cap : UpperReference) (ps : List ℕ) (count : Fin 3)
  | quadArea (hull : QuadLabels) (axis : Bool) (cap : UpperReference) (ps : List ℕ) (lx ly lz lw : ℕ)
  | spread (hull : QuadLabels) (u w i j : ℕ) (sg : Bool) (rate : ℚ)

def PhysicalSource.check (p : PhysicalSource) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  match p with
  | .endpoint t sg ref => endpointOK tb t sg (recordAt rs ref)
  | .relation r sg => admissible r && r.premise tb && (sg || r.equation)
  | .elementary _ => true
  | .pentagon hull sg axis cap => pentagonOK tb rs hull sg axis cap
  | .quadSupport hull axis cap ps count => quadSupportOK tb rs hull axis cap ps count
  | .quadArea hull axis cap ps lx ly lz lw => quadAreaOK tb rs hull axis cap ps lx ly lz lw
  | .spread hull u w i j _ rate => spreadOK tb hull true u w i j rate

def PhysicalSource.expr (p : PhysicalSource) (rs : Array Endpoint) : Expr :=
  match p with
  | .endpoint t sg ref => endpointExpr (recordAt rs ref) t sg
  | .relation r sg => relationExpr (if sg then r.terms else r.terms.negate)
  | .elementary i => CentralPairThreeCaps.elementary i
  | .pentagon hull sg axis cap => pentagonExpr rs hull sg axis cap
  | .quadSupport hull axis cap _ count => quadSupportExpr rs hull axis cap count
  | .quadArea hull axis cap ps lx ly lz lw => quadAreaExpr rs hull axis cap ps lx ly lz lw
  | .spread hull u w i j sg rate => spreadExpr hull u w i j sg rate

structure PhysicalFactor where
  source : PhysicalSource
  polynomial : Polynomial

def PhysicalFactor.check (p : PhysicalFactor) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  p.source.check tb rs && samePoly (p.source.expr rs) (physicalExpr v p.polynomial)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

theorem Core.source_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {p : PhysicalSource} (hc : p.check tb rs = true) : 0 ≤ (p.expr rs).eval z := by
  cases p with
  | endpoint t sg ref =>
    exact endpointExpr_nonneg ht (record_sound (S.domain.area_vars 0).1 hr ref) hc
  | relation r sg =>
    simp only [PhysicalSource.check,Bool.and_eq_true,Bool.or_eq_true] at hc
    simp only [PhysicalSource.expr,relationExpr_eval]
    cases sg
    · have he := hc.2.resolve_left (by decide)
      simp only [Bool.false_eq_true,ite_false,SignedPoly.negate_eval,Relation.eq_zero_of_equation he,neg_zero,le_refl]
    · exact S.relation_nonneg ht hc.1.2 hc.1.1
  | elementary i => exact S.elementary_nonneg i
  | pentagon => exact S.pentagon_nonneg ht hr hc
  | quadSupport => exact S.quadSupport_nonneg ht hr hc
  | quadArea => exact S.quadArea_nonneg ht hr hc
  | spread => exact S.spread_nonneg ht hc

theorem Core.physical_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {p : PhysicalFactor} (hc : p.check tb rs = true) : 0 ≤ p.polynomial.eval z := by
  simp only [PhysicalFactor.check,Bool.and_eq_true] at hc
  have he := samePoly_sound hc.2 z
  rw [physicalExpr_eval] at he
  simp only [eval_v] at he
  rw [← he]
  exact S.source_nonneg ht hr hc.1

theorem Core.physical_factors (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {fs : List PhysicalFactor} (hc : fs.all (fun p => p.check tb rs) = true) :
    ∀ p ∈ fs.map PhysicalFactor.polynomial, 0 ≤ p.eval z := by
  intro p h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact S.physical_nonneg ht hr (List.all_eq_true.mp hc k hk)

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
