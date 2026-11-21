module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.SupportFactors
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.BarycentricFactors
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.SupportEnvelope
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalIntervals

/-! Check that each literal polynomial gives the asserted geometric slack. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cert Expr SignTrace Cover IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt Relation SignedPoly PentagonLabels)
open Pentagon (QuadLabels spreadOK)
open CentralPairThreeCaps (RecordsHold endpointOK endpointExpr endpointExpr_nonneg record_sound
  relationExpr relationExpr_eval domain_spread_nonneg spreadExpr physicalExpr physicalExpr_eval samePoly samePoly_sound)

inductive PhysicalSource
  | endpoint (t : Bracket) (sg : Bool) (ref : ℕ)
  | relation (r : Relation) (sg : Bool)
  | elementary (i : Fin 7)
  | pentagon (hull : PentagonLabels) (sg axis : Bool) (cap : CapRef)
  | quadSupport (hull : QuadLabels) (axis : Bool) (cap : CapRef) (ps : List ℕ) (rate : QuadRate)
  | quadArea (hull : QuadLabels) (axis : Bool) (cap : CapRef) (ps : List ℕ) (lx ly lz lw : ℕ)
  | spread (hull : QuadLabels) (u w i j : ℕ) (sg : Bool) (rate : ℚ)
  | barycentric (w : BarycentricFactor)
  | supportEnvelope (w : SupportEnvelope)

def PhysicalSource.check (p : PhysicalSource) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  match p with
  | .endpoint t sg ref => endpointOK tb t sg (recordAt rs ref)
  | .relation r sg => r.premise tb && (sg || r.equation)
  | .elementary i => decide (i ≠ 5)
  | .pentagon hull sg axis cap => pentagonOK tb rs hull sg axis cap
  | .quadSupport hull axis cap ps count => quadSupportOK tb rs hull axis cap ps count
  | .quadArea hull axis cap ps lx ly lz lw => quadAreaOK tb rs hull axis cap ps lx ly lz lw
  | .spread hull u w i j _ rate => spreadOK tb hull true u w i j rate
  | .barycentric w => w.check tb rs
  | .supportEnvelope w => w.check tb rs

def PhysicalSource.expr (p : PhysicalSource) (b : Box) (tb : List SFact) (rs : Array Endpoint) : Expr :=
  match p with
  | .endpoint t sg ref => endpointExpr (recordAt rs ref) t sg
  | .relation r sg => relationExpr (if sg then r.terms else r.terms.negate)
  | .elementary i => CentralPairThreeCaps.elementary i
  | .pentagon hull sg axis cap => pentagonExpr b rs hull sg axis cap
  | .quadSupport hull axis cap _ count => quadSupportExpr b rs hull axis cap count
  | .quadArea hull axis cap ps lx ly lz lw => quadAreaExpr b rs hull axis cap ps lx ly lz lw
  | .spread hull u w i j sg rate => spreadExpr hull u w i j sg rate
  | .barycentric w => w.expr tb rs
  | .supportEnvelope w => w.expr rs

structure PhysicalFactor where
  source : PhysicalSource
  polynomial : Polynomial

def PhysicalFactor.check (p : PhysicalFactor) (b : Box) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  p.source.check tb rs && samePoly (p.source.expr b tb rs) (physicalExpr v p.polynomial)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

theorem Core.source_nonneg (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {p : PhysicalSource} (hc : p.check tb rs = true) : 0 ≤ (p.expr b tb rs).eval z := by
  cases p with
  | endpoint t sg ref =>
    exact endpointExpr_nonneg ht (record_sound (S.domain.area_vars 0).1 hr ref) hc
  | relation r sg =>
    simp only [PhysicalSource.check,Bool.and_eq_true,Bool.or_eq_true] at hc
    simp only [PhysicalSource.expr,relationExpr_eval]
    cases sg
    · have he := hc.2.resolve_left (by decide)
      simp only [Bool.false_eq_true,ite_false,SignedPoly.negate_eval,Relation.eq_zero_of_equation he,neg_zero,le_refl]
    · exact S.relation_nonneg ht hc.1
  | elementary i => exact S.elementary_nonneg i (of_decide_eq_true hc)
  | pentagon => exact S.pentagon_nonneg hb ht hr hc
  | quadSupport => exact S.quadSupport_nonneg hb ht hr hc
  | quadArea => exact S.quadArea_nonneg hb ht hr hc
  | spread => exact domain_spread_nonneg S.anchors S.domain ht hc
  | barycentric => exact S.barycentric_factor ht hr hc
  | supportEnvelope => exact S.support_envelope ht hr hc

theorem Core.physical_nonneg (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {p : PhysicalFactor} (hc : p.check b tb rs = true) : 0 ≤ p.polynomial.eval z := by
  simp only [PhysicalFactor.check,Bool.and_eq_true] at hc
  have he := samePoly_sound hc.2 z
  rw [physicalExpr_eval] at he
  simp only [eval_v] at he
  rw [← he]
  exact S.source_nonneg hb ht hr hc.1

theorem Core.physical_factors (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {fs : List PhysicalFactor} (hc : fs.all (fun p => p.check b tb rs) = true) :
    ∀ p ∈ fs.map PhysicalFactor.polynomial, 0 ≤ p.eval z := by
  intro p h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact S.physical_nonneg hb ht hr (List.all_eq_true.mp hc k hk)

end

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
