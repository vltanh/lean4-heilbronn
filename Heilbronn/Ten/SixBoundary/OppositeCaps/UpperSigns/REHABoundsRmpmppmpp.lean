module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmpp

/-! The scalar contradiction of the RE/HA route BoundsRmpmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmpp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((20161984271183/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((102562933/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((52603043349/690250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1115521500959/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-4321/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6676057500959/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (26007627453/31500500000)⟩, ⟨358, false, (232313/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41163409677781/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26007627453/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (232313/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((232313/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41163409677781/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41163409677781/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(1,[235, 145]), (-1,[245, 135]), (1,[125, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 52, 30], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [7, 53, 28], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [5, 43, 32], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [5, 41, 40], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [75, 67, 73, 71, 21], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 5, [71, 65, 69, 68, 18], ⟨56, true, (98807/1000000)⟩⟩, ⟨.polynomial 6, [76, 52, 75, 56, 13], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [60, 51, 58, 53, 13], ⟨127, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨56, true, (98807/1000000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨136, false, (138099/200000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 47, 3, 64, 23], ⟨123, true, (4343/40000)⟩⟩, ⟨.polynomial 9, [76, 46, 4, 47, 11], ⟨36, true, (182063/1000000)⟩⟩, ⟨.polynomial 10, [53, 47, 52, 48, 12], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [76, 63, 75, 64, 29], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [81, 41, 70, 65, 25], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 13, [52, 1, 50, 48, 16], ⟨156, true, (143151/1000000)⟩⟩, ⟨.polynomial 14, [53, 36, 50, 0, 11], ⟨157, true, (7047/62500)⟩⟩, ⟨.polynomial 15, [63, 52, 62, 53, 11], ⟨236, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (102863/1000000)⟩, ⟨157, true, (7047/62500)⟩, ⟨156, true, (143151/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (131143/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (182063/1000000)⟩, ⟨123, true, (4343/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 41, 3, 47, 20], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [5, 88, 54, 87, 6, 86, 20], ⟨26, true, (28677/250000)⟩⟩, ⟨.polynomial 18, [55, 80, 40, 85, 54, 12, 30], ⟨367, true, (128677/1000000)⟩⟩, ⟨.polynomial 19, [73, 79, 54, 1, 68, 83, 26], ⟨56, true, (141473/1000000)⟩⟩, ⟨.polynomial 20, [74, 77, 51, 88, 70, 82, 24], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 21, [9, 65, 43, 71, 49, 8, 19], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 22, [87, 60, 82, 65, 86, 61, 37], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 23, [93, 8, 76, 85, 92, 56, 36], ⟨257, true, (69489/500000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (69489/500000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨367, true, (128677/1000000)⟩, ⟨26, true, (28677/250000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 45, 68, 1, 74, 46, 23], ⟨479, true, (150249/1000000)⟩⟩, ⟨.polynomial 25, [8, 70, 12, 53, 75, 47, 32], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 26, [69, 48, 61, 7, 65, 54, 29], ⟨567, true, (13109/125000)⟩⟩, ⟨.polynomial 27, [9, 91, 79], ⟨24, true, (75177/250000)⟩⟩, ⟨.polynomial 28, [7, 85, 3], ⟨49, true, (93727/250000)⟩⟩, ⟨.polynomial 29, [91, 88, 14], ⟨15, true, (4668/15625)⟩⟩, ⟨.polynomial 30, [14, 78, 68], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 31, [7, 75, 54], ⟨259, true, (162489/500000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (162489/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (4668/15625)⟩, ⟨49, true, (93727/250000)⟩, ⟨24, true, (75177/250000)⟩, ⟨567, true, (13109/125000)⟩, ⟨679, true, (47159/500000)⟩, ⟨479, true, (150249/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [24, 77, 54], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 33, [22, 14, 61], ⟨347, true, (334627/1000000)⟩⟩, ⟨.polynomial 34, [72, 15, 7], ⟨357, true, (326549/1000000)⟩⟩, ⟨.polynomial 35, [71, 16, 57], ⟨136, true, (314677/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨13, true, (4668/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [55, 89, 101, 19, 106, 44], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [56, 90, 102, 20, 31, 44], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [57, 91, 103, 21, 10, 89], ⟨469, true, (14407/100000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (14407/100000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨13, true, (4668/15625)⟩, ⟨136, true, (314677/1000000)⟩, ⟨357, true, (326549/1000000)⟩, ⟨347, true, (334627/1000000)⟩, ⟨126, true, (289239/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, true, (14407/100000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨13, true, (4668/15625)⟩, ⟨136, true, (314677/1000000)⟩, ⟨357, true, (326549/1000000)⟩, ⟨347, true, (334627/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (162489/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (4668/15625)⟩, ⟨24, true, (75177/250000)⟩, ⟨679, true, (47159/500000)⟩, ⟨479, true, (150249/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨367, true, (128677/1000000)⟩, ⟨26, true, (28677/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨157, true, (7047/62500)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (182063/1000000)⟩, ⟨123, true, (4343/40000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨358, false, (232313/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41163409677781/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 64, 65, 66, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 88, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [43, 64, 74, 19, 72, 8, 50], ⟨569, true, (18667/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [43, 24, 75, 25, 11, 58, 55], ⟨156, true, (105833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [44, 25, 76, 26, 75, 7, 54], ⟨567, true, (29821/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [44, 59, 20, 27, 43, 41], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [43, 19, 74, 20, 76, 54, 52], ⟨579, true, (24737/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [43, 26, 75, 78, 84, 14, 30], ⟨237, true, (61397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 27, 76, 79, 25, 68, 13], ⟨267, true, (3109/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [44, 2, 75, 80, 18, 73, 70], ⟨247, true, (170773/500000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (170773/500000)⟩, ⟨267, true, (3109/25000)⟩, ⟨237, true, (61397/500000)⟩, ⟨579, true, (24737/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (29821/250000)⟩, ⟨156, true, (105833/500000)⟩, ⟨569, true, (18667/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [45, 3, 76, 81, 82, 61, 8], ⟨467, true, (25049/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [43, 62, 71, 73, 86, 25, 82], ⟨67, true, (1231/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [42, 23, 71, 2, 75, 32], ⟨127, true, (13939/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [13, 57, 4, 0, 77, 65, 64], ⟨457, true, (63301/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [14, 58, 5, 1, 77, 26], ⟨147, true, (2563/20000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 59, 6, 2, 76, 33, 13], ⟨479, true, (1943/10000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 60, 7, 3, 22, 62, 13], ⟨579, true, (68689/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 27, 76, 8, 93, 86, 84], ⟨17, true, (120619/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (120619/1000000)⟩, ⟨579, true, (68689/500000)⟩, ⟨479, true, (1943/10000)⟩, ⟨147, true, (2563/20000)⟩, ⟨457, true, (63301/500000)⟩, ⟨127, true, (13939/125000)⟩, ⟨67, true, (1231/12500)⟩, ⟨467, true, (25049/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 30, 20, 39, 95, 27, 94], ⟨26, true, (16757/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [46, 4, 72, 23, 77, 45], ⟨357, false, (2007/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [47, 5, 73, 24, 45, 69, 44], ⟨578, false, (5403/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [47, 17, 23, 75, 95, 22], ⟨36, true, (223907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [48, 18, 24, 76, 48], ⟨136, false, (571829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 18, 39, 77, 79, 72, 70], ⟨468, true, (119933/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 68, 40, 77, 81, 36], ⟨147, true, (136053/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 67, 70, 20, 32, 17, 90], ⟨236, true, (124073/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (124073/1000000)⟩, ⟨147, true, (136053/1000000)⟩, ⟨468, true, (119933/1000000)⟩, ⟨136, false, (571829/1000000)⟩, ⟨36, true, (223907/1000000)⟩, ⟨578, false, (5403/8000)⟩, ⟨357, false, (2007/3125)⟩, ⟨26, true, (16757/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨236, true, (124073/1000000)⟩, ⟨147, true, (136053/1000000)⟩, ⟨468, true, (119933/1000000)⟩, ⟨136, false, (571829/1000000)⟩, ⟨36, true, (223907/1000000)⟩, ⟨26, true, (16757/100000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (68689/500000)⟩, ⟨479, true, (1943/10000)⟩, ⟨457, true, (63301/500000)⟩, ⟨67, true, (1231/12500)⟩, ⟨467, true, (25049/250000)⟩, ⟨247, true, (170773/500000)⟩, ⟨267, true, (3109/25000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (29821/250000)⟩, ⟨156, true, (105833/500000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨13, true, (4668/15625)⟩, ⟨136, true, (314677/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 25, 27, 28, 36, 40, 41, 44, 46, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 74, 75, 77, 78, 79, 80, 82, 84, 85, 86, 88, 90, 91, 93, 97, 98, 99, 100, 102, 103] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [11, 41], ⟨124, true, (350023/500000)⟩⟩, ⟨.polynomial 38, [12, 21], ⟨249, true, (175341/250000)⟩⟩, ⟨.polynomial 39, [13, 43], ⟨134, true, (350023/500000)⟩⟩, ⟨.polynomial 40, [18, 44], ⟨135, true, (359567/500000)⟩⟩, ⟨.polynomial 41, [9, 62, 57], ⟨24, true, (35357/100000)⟩⟩, ⟨.polynomial 42, [26, 11, 6], ⟨14, true, (388331/1000000)⟩⟩, ⟨.polynomial 43, [12, 16, 47], ⟨16, true, (312099/1000000)⟩⟩, ⟨.polynomial 44, [7, 59, 55], ⟨235, true, (310073/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (310073/1000000)⟩, ⟨16, true, (312099/1000000)⟩, ⟨14, true, (388331/1000000)⟩, ⟨24, true, (35357/100000)⟩, ⟨135, true, (359567/500000)⟩, ⟨134, true, (350023/500000)⟩, ⟨249, true, (175341/250000)⟩, ⟨124, true, (350023/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [37, 59, 16], ⟨247, false, (117839/200000)⟩⟩, ⟨.polynomial 46, [20, 11, 48], ⟨478, true, (313129/1000000)⟩⟩, ⟨.polynomial 7, [9, 61, 22, 34, 39], ⟨127, true, (56077/500000)⟩⟩, ⟨.polynomial 8, [73, 7, 29, 3, 47], ⟨123, true, (181991/1000000)⟩⟩, ⟨.polynomial 47, [4, 31, 0, 60, 37], ⟨236, true, (130631/1000000)⟩⟩, ⟨.polynomial 10, [63, 32, 10, 61, 38], ⟨346, true, (59309/500000)⟩⟩, ⟨.polynomial 11, [8, 67, 72, 13, 52], ⟨146, true, (73347/500000)⟩⟩, ⟨.polynomial 12, [76, 38, 71, 14, 50], ⟨129, true, (9853/100000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (9853/100000)⟩, ⟨146, true, (73347/500000)⟩, ⟨346, true, (59309/500000)⟩, ⟨236, true, (130631/1000000)⟩, ⟨123, true, (181991/1000000)⟩, ⟨127, true, (56077/500000)⟩, ⟨478, true, (313129/1000000)⟩, ⟨247, false, (117839/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [12, 57, 63, 32, 19], ⟨157, true, (151381/1000000)⟩⟩, ⟨.polynomial 16, [15, 59, 1, 60, 44], ⟨149, true, (98793/1000000)⟩⟩, ⟨.polynomial 18, [37, 75, 59, 78, 65, 40, 52], ⟨367, true, (34929/250000)⟩⟩, ⟨.polynomial 21, [4, 70, 60, 17, 30, 3, 36], ⟨147, true, (14169/100000)⟩⟩, ⟨.polynomial 22, [14, 68, 13, 70, 78, 16, 56], ⟨146, true, (40371/250000)⟩⟩, ⟨.polynomial 48, [16, 40, 74, 39, 79, 9, 47], ⟨26, true, (88973/500000)⟩⟩, ⟨.polynomial 49, [81, 41, 67, 40, 80, 18, 48], ⟨56, true, (10647/62500)⟩⟩, ⟨.polynomial 50, [82, 70, 32, 41, 80, 20, 48], ⟨47, true, (135857/1000000)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (135857/1000000)⟩, ⟨56, true, (10647/62500)⟩, ⟨26, true, (88973/500000)⟩, ⟨146, true, (40371/250000)⟩, ⟨147, true, (14169/100000)⟩, ⟨367, true, (34929/250000)⟩, ⟨149, true, (98793/1000000)⟩, ⟨157, true, (151381/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [19, 7, 23, 81, 85, 33, 59], ⟨257, true, (173179/1000000)⟩⟩, ⟨.polynomial 25, [7, 38, 9, 36, 23, 66, 55], ⟨679, true, (49849/500000)⟩⟩, ⟨.polynomial 51, [21, 66, 20, 77, 87, 34, 56], ⟨79, true, (19867/200000)⟩⟩, ⟨.polynomial 27, [5, 85, 80], ⟨24, true, (181973/500000)⟩⟩, ⟨.polynomial 29, [85, 34, 11], ⟨15, true, (73/200)⟩⟩, ⟨.polynomial 52, [86, 2, 36], ⟨59, true, (329713/1000000)⟩⟩, ⟨.polynomial 30, [17, 82, 78], ⟨235, true, (316631/1000000)⟩⟩, ⟨.polynomial 53, [61, 84, 10], ⟨126, false, (622011/1000000)⟩⟩]
def state11 : List Endpoint := [⟨126, false, (622011/1000000)⟩, ⟨235, true, (316631/1000000)⟩, ⟨59, true, (329713/1000000)⟩, ⟨15, true, (73/200)⟩, ⟨24, true, (181973/500000)⟩, ⟨79, true, (19867/200000)⟩, ⟨679, true, (49849/500000)⟩, ⟨257, true, (173179/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [7, 83, 39], ⟨259, true, (403557/1000000)⟩⟩, ⟨.polynomial 32, [22, 46, 74], ⟨126, true, (164757/500000)⟩⟩, ⟨.polynomial 33, [20, 15, 45], ⟨347, true, (35853/100000)⟩⟩, ⟨.polynomial 34, [83, 16, 50], ⟨357, true, (44/125)⟩⟩, ⟨.polynomial 35, [83, 17, 77], ⟨136, true, (81429/250000)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (73/200)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 91, 96, 16, 8, 5, 81], ⟨569, true, (83381/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 25, 97, 43, 10, 35, 85], ⟨156, true, (225207/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (225207/1000000)⟩, ⟨569, true, (83381/500000)⟩, ⟨13, true, (73/200)⟩, ⟨136, true, (81429/250000)⟩, ⟨357, true, (44/125)⟩, ⟨347, true, (35853/100000)⟩, ⟨126, true, (164757/500000)⟩, ⟨259, true, (403557/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [77, 26, 98, 44, 97, 4, 49], ⟨567, true, (65627/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 24, 47, 98, 13, 95, 40], ⟨247, true, (178907/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 25, 48, 99, 20, 94, 8], ⟨267, true, (145811/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 26, 49, 100, 101, 88, 22], ⟨467, true, (2053/20000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [58, 85, 54, 50, 14, 86, 5], ⟨579, true, (29079/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [75, 24, 11, 98, 74, 29], ⟨269, false, (152889/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [37, 2, 3, 99, 44, 54], ⟨469, true, (7643/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [76, 55, 98, 5, 46, 31], ⟨127, true, (114501/1000000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (114501/1000000)⟩, ⟨469, true, (7643/50000)⟩, ⟨269, false, (152889/250000)⟩, ⟨579, true, (29079/200000)⟩, ⟨467, true, (2053/20000)⟩, ⟨267, true, (145811/1000000)⟩, ⟨247, true, (178907/500000)⟩, ⟨567, true, (65627/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨127, true, (114501/1000000)⟩, ⟨469, true, (7643/50000)⟩, ⟨269, false, (152889/250000)⟩, ⟨579, true, (29079/200000)⟩, ⟨467, true, (2053/20000)⟩, ⟨267, true, (145811/1000000)⟩, ⟨247, true, (178907/500000)⟩, ⟨567, true, (65627/500000)⟩, ⟨156, true, (225207/1000000)⟩, ⟨569, true, (83381/500000)⟩, ⟨13, true, (73/200)⟩, ⟨136, true, (81429/250000)⟩, ⟨347, true, (35853/100000)⟩, ⟨259, true, (403557/1000000)⟩, ⟨126, false, (622011/1000000)⟩, ⟨235, true, (316631/1000000)⟩, ⟨15, true, (73/200)⟩, ⟨24, true, (181973/500000)⟩, ⟨679, true, (49849/500000)⟩, ⟨257, true, (173179/1000000)⟩, ⟨47, true, (135857/1000000)⟩, ⟨56, true, (10647/62500)⟩, ⟨146, true, (40371/250000)⟩, ⟨147, true, (14169/100000)⟩, ⟨367, true, (34929/250000)⟩, ⟨149, true, (98793/1000000)⟩, ⟨129, true, (9853/100000)⟩, ⟨346, true, (59309/500000)⟩, ⟨123, true, (181991/1000000)⟩, ⟨478, true, (313129/1000000)⟩, ⟨135, true, (359567/500000)⟩, ⟨134, true, (350023/500000)⟩, ⟨249, true, (175341/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 32, 34, 36, 38, 44, 45, 46, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [35, 3, 59, 19, 68, 16, 64], ⟨17, true, (63297/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 50, 6, 1, 63, 55, 54], ⟨457, true, (3199/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 51, 7, 2, 34, 27, 3], ⟨479, true, (198839/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 52, 8, 3, 16, 53, 12], ⟨579, true, (153011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 26, 15, 31, 73, 21, 72], ⟨26, true, (96843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [39, 28, 60, 17, 63, 38], ⟨357, false, (6287/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [39, 14, 17, 62, 73, 16], ⟨36, true, (237679/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [40, 15, 18, 63, 22, 35], ⟨236, true, (68487/500000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (68487/500000)⟩, ⟨36, true, (237679/1000000)⟩, ⟨357, false, (6287/10000)⟩, ⟨26, true, (96843/500000)⟩, ⟨579, true, (153011/1000000)⟩, ⟨479, true, (198839/1000000)⟩, ⟨457, true, (3199/25000)⟩, ⟨17, true, (63297/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [41, 16, 19, 64, 41], ⟨136, false, (34893/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 16, 33, 65, 66, 61, 38], ⟨468, true, (62781/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 59, 34, 65, 41, 32], ⟨147, true, (71757/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [2, 60, 35, 66, 41, 19], ⟨157, true, (39327/250000)⟩⟩, ⟨.polynomial 37, [16, 61], ⟨124, true, (281/400)⟩⟩, ⟨.polynomial 38, [17, 31], ⟨249, true, (354599/500000)⟩⟩, ⟨.polynomial 39, [18, 63], ⟨134, true, (281/400)⟩⟩, ⟨.polynomial 40, [22, 64], ⟨135, true, (22847/31250)⟩⟩]
def state15 : List Endpoint := [⟨135, true, (22847/31250)⟩, ⟨134, true, (281/400)⟩, ⟨249, true, (354599/500000)⟩, ⟨124, true, (281/400)⟩, ⟨157, true, (39327/250000)⟩, ⟨147, true, (71757/500000)⟩, ⟨468, true, (62781/500000)⟩, ⟨136, false, (34893/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [11, 82, 77], ⟨24, true, (189843/500000)⟩⟩, ⟨.polynomial 42, [37, 16, 6], ⟨14, true, (81193/200000)⟩⟩, ⟨.polynomial 54, [83, 17, 6], ⟨15, true, (188451/500000)⟩⟩, ⟨.polynomial 44, [11, 79, 75], ⟨235, true, (161487/500000)⟩⟩, ⟨.polynomial 45, [57, 79, 17], ⟨247, false, (36541/62500)⟩⟩, ⟨.polynomial 46, [25, 11, 68], ⟨478, true, (80303/250000)⟩⟩, ⟨.polynomial 7, [9, 81, 28, 48, 59], ⟨127, true, (114761/1000000)⟩⟩, ⟨.polynomial 8, [92, 7, 33, 3, 67], ⟨123, true, (21207/100000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (21207/100000)⟩, ⟨127, true, (114761/1000000)⟩, ⟨478, true, (80303/250000)⟩, ⟨247, false, (36541/62500)⟩, ⟨235, true, (161487/500000)⟩, ⟨15, true, (188451/500000)⟩, ⟨14, true, (81193/200000)⟩, ⟨24, true, (189843/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [4, 35, 0, 80, 57], ⟨236, true, (71261/500000)⟩⟩, ⟨.polynomial 10, [83, 36, 10, 81, 58], ⟨346, true, (60217/500000)⟩⟩, ⟨.polynomial 55, [9, 80, 8, 88, 64], ⟨45, true, (7309/40000)⟩⟩, ⟨.polynomial 12, [95, 52, 91, 14, 70], ⟨129, true, (49483/500000)⟩⟩, ⟨.polynomial 14, [12, 77, 83, 36, 19], ⟨157, true, (79651/500000)⟩⟩, ⟨.polynomial 16, [15, 79, 1, 80, 64], ⟨149, true, (49907/500000)⟩⟩, ⟨.polynomial 18, [41, 95, 79, 97, 85, 51, 72], ⟨367, true, (145341/1000000)⟩⟩, ⟨.polynomial 21, [53, 90, 80, 17, 35, 3, 33], ⟨147, true, (149017/1000000)⟩⟩]
def state17 : List Endpoint := [⟨147, true, (149017/1000000)⟩, ⟨367, true, (145341/1000000)⟩, ⟨149, true, (49907/500000)⟩, ⟨157, true, (79651/500000)⟩, ⟨129, true, (49483/500000)⟩, ⟨45, true, (7309/40000)⟩, ⟨346, true, (60217/500000)⟩, ⟨236, true, (71261/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨147, true, (149017/1000000)⟩, ⟨367, true, (145341/1000000)⟩, ⟨149, true, (49907/500000)⟩, ⟨157, true, (79651/500000)⟩, ⟨129, true, (49483/500000)⟩, ⟨45, true, (7309/40000)⟩, ⟨346, true, (60217/500000)⟩, ⟨236, true, (71261/500000)⟩, ⟨123, true, (21207/100000)⟩, ⟨127, true, (114761/1000000)⟩, ⟨478, true, (80303/250000)⟩, ⟨247, false, (36541/62500)⟩, ⟨15, true, (188451/500000)⟩, ⟨14, true, (81193/200000)⟩, ⟨24, true, (189843/500000)⟩, ⟨135, true, (22847/31250)⟩, ⟨134, true, (281/400)⟩, ⟨249, true, (354599/500000)⟩, ⟨124, true, (281/400)⟩, ⟨36, true, (237679/1000000)⟩, ⟨579, true, (153011/1000000)⟩, ⟨479, true, (198839/1000000)⟩, ⟨457, true, (3199/25000)⟩, ⟨17, true, (63297/500000)⟩, ⟨467, true, (2053/20000)⟩, ⟨267, true, (145811/1000000)⟩, ⟨567, true, (65627/500000)⟩, ⟨13, true, (73/200)⟩, ⟨136, true, (81429/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 25, 28, 29, 30, 31, 36, 37, 39, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [14, 28, 57, 27, 62, 8, 30], ⟨26, true, (8093/40000)⟩⟩, ⟨.polynomial 49, [6, 29, 50, 28, 63, 16, 31], ⟨56, true, (46051/250000)⟩⟩, ⟨.polynomial 50, [7, 53, 24, 29, 63, 18, 31], ⟨47, true, (147213/1000000)⟩⟩, ⟨.polynomial 56, [1, 54, 29, 30, 64, 31, 32], ⟨67, true, (108763/1000000)⟩⟩, ⟨.polynomial 57, [19, 66, 16, 10, 31, 53, 44], ⟨146, true, (168089/1000000)⟩⟩, ⟨.polynomial 23, [19, 8, 23, 66, 69, 27, 44], ⟨257, true, (91447/500000)⟩⟩, ⟨.polynomial 25, [8, 31, 10, 30, 23, 51, 40], ⟨679, true, (25861/250000)⟩⟩, ⟨.polynomial 51, [21, 51, 20, 62, 71, 28, 41], ⟨79, true, (52229/500000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (52229/500000)⟩, ⟨679, true, (25861/250000)⟩, ⟨257, true, (91447/500000)⟩, ⟨146, true, (168089/1000000)⟩, ⟨67, true, (108763/1000000)⟩, ⟨47, true, (147213/1000000)⟩, ⟨56, true, (46051/250000)⟩, ⟨26, true, (8093/40000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [7, 70, 65], ⟨24, true, (15533/40000)⟩⟩, ⟨.polynomial 29, [70, 32, 12], ⟨15, true, (23681/62500)⟩⟩, ⟨.polynomial 52, [71, 2, 30], ⟨59, true, (350469/1000000)⟩⟩, ⟨.polynomial 58, [34, 7, 56], ⟨16, true, (328357/1000000)⟩⟩, ⟨.polynomial 30, [19, 68, 64], ⟨235, true, (164261/500000)⟩⟩, ⟨.polynomial 53, [47, 70, 8], ⟨126, false, (307703/500000)⟩⟩, ⟨.polynomial 31, [8, 69, 34], ⟨259, true, (85781/200000)⟩⟩, ⟨.polynomial 32, [24, 40, 60], ⟨126, true, (88393/250000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (88393/250000)⟩, ⟨259, true, (85781/200000)⟩, ⟨126, false, (307703/500000)⟩, ⟨235, true, (164261/500000)⟩, ⟨16, true, (328357/1000000)⟩, ⟨59, true, (350469/1000000)⟩, ⟨15, true, (23681/62500)⟩, ⟨24, true, (15533/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [46, 67, 16], ⟨347, false, (317239/500000)⟩⟩, ⟨.polynomial 33, [23, 18, 41], ⟨347, true, (14737/40000)⟩⟩, ⟨.polynomial 34, [70, 19, 44], ⟨357, true, (73919/200000)⟩⟩, ⟨.polynomial 35, [70, 20, 64], ⟨136, true, (331341/1000000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (23681/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 78, 83, 20, 10, 6, 68], ⟨569, true, (10811/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 28, 84, 41, 83, 3, 44], ⟨567, true, (26837/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 26, 46, 84, 14, 81, 41], ⟨247, true, (365063/1000000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (365063/1000000)⟩, ⟨567, true, (26837/200000)⟩, ⟨569, true, (10811/62500)⟩, ⟨13, true, (23681/62500)⟩, ⟨136, true, (331341/1000000)⟩, ⟨357, true, (73919/200000)⟩, ⟨347, true, (14737/40000)⟩, ⟨347, false, (317239/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 27, 47, 85, 23, 80, 8], ⟨267, true, (31221/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 28, 48, 86, 87, 74, 20], ⟨467, true, (5179/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 21, 10, 83, 59, 30], ⟨269, false, (120981/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [38, 1, 2, 84, 44, 48], ⟨469, true, (157273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [61, 49, 83, 4, 46, 32], ⟨127, true, (57879/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 74, 4, 0, 87, 79, 78], ⟨457, true, (64423/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 75, 5, 1, 47, 32, 2], ⟨479, true, (25339/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 76, 6, 2, 16, 77, 9], ⟨579, true, (31761/200000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (31761/200000)⟩, ⟨479, true, (25339/125000)⟩, ⟨457, true, (64423/500000)⟩, ⟨127, true, (57879/500000)⟩, ⟨469, true, (157273/1000000)⟩, ⟨269, false, (120981/200000)⟩, ⟨467, true, (5179/50000)⟩, ⟨267, true, (31221/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨579, true, (31761/200000)⟩, ⟨479, true, (25339/125000)⟩, ⟨457, true, (64423/500000)⟩, ⟨269, false, (120981/200000)⟩, ⟨467, true, (5179/50000)⟩, ⟨267, true, (31221/200000)⟩, ⟨247, true, (365063/1000000)⟩, ⟨567, true, (26837/200000)⟩, ⟨13, true, (23681/62500)⟩, ⟨136, true, (331341/1000000)⟩, ⟨347, true, (14737/40000)⟩, ⟨347, false, (317239/500000)⟩, ⟨235, true, (164261/500000)⟩, ⟨16, true, (328357/1000000)⟩, ⟨24, true, (15533/40000)⟩, ⟨679, true, (25861/250000)⟩, ⟨146, true, (168089/1000000)⟩, ⟨47, true, (147213/1000000)⟩, ⟨56, true, (46051/250000)⟩, ⟨147, true, (149017/1000000)⟩, ⟨367, true, (145341/1000000)⟩, ⟨149, true, (49907/500000)⟩, ⟨157, true, (79651/500000)⟩, ⟨129, true, (49483/500000)⟩, ⟨346, true, (60217/500000)⟩, ⟨123, true, (21207/100000)⟩, ⟨478, true, (80303/250000)⟩, ⟨135, true, (22847/31250)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 5, 6, 7, 8, 9, 11, 12, 14, 15, 19, 20, 23, 25, 27, 29, 30, 32, 33, 34, 35, 36, 38, 40, 42, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 15, 54, 5, 63, 13, 59], ⟨17, true, (4037/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [30, 17, 10, 25, 65, 15, 64], ⟨26, true, (204641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [31, 21, 52, 12, 55, 30], ⟨357, false, (621373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 7, 23, 27, 30, 52, 25], ⟨156, true, (57373/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [32, 0, 13, 55, 66, 12], ⟨36, true, (242589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [33, 1, 14, 56, 17, 30], ⟨236, true, (36673/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [34, 2, 15, 57, 34], ⟨136, false, (554003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [4, 14, 27, 58, 59, 54, 33], ⟨468, true, (31789/250000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (31789/250000)⟩, ⟨136, false, (554003/1000000)⟩, ⟨236, true, (36673/250000)⟩, ⟨36, true, (242589/1000000)⟩, ⟨156, true, (57373/250000)⟩, ⟨357, false, (621373/1000000)⟩, ⟨26, true, (204641/1000000)⟩, ⟨17, true, (4037/31250)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 52, 28, 58, 35, 4], ⟨157, true, (80627/500000)⟩⟩, ⟨.polynomial 37, [13, 53], ⟨124, true, (70343/100000)⟩⟩, ⟨.polynomial 38, [14, 25], ⟨249, true, (356937/500000)⟩⟩, ⟨.polynomial 39, [15, 55], ⟨134, true, (70343/100000)⟩⟩, ⟨.polynomial 40, [19, 56], ⟨135, true, (146807/200000)⟩⟩, ⟨.polynomial 41, [11, 74, 69], ⟨24, true, (390641/1000000)⟩⟩, ⟨.polynomial 42, [31, 13, 33], ⟨14, true, (212707/500000)⟩⟩, ⟨.polynomial 54, [75, 14, 6], ⟨15, true, (191719/500000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (191719/500000)⟩, ⟨14, true, (212707/500000)⟩, ⟨24, true, (390641/1000000)⟩, ⟨135, true, (146807/200000)⟩, ⟨134, true, (70343/100000)⟩, ⟨249, true, (356937/500000)⟩, ⟨124, true, (70343/100000)⟩, ⟨157, true, (80627/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [10, 71, 67], ⟨235, true, (83173/250000)⟩⟩, ⟨.polynomial 45, [49, 71, 18], ⟨247, false, (580783/1000000)⟩⟩, ⟨.polynomial 46, [22, 10, 60], ⟨478, true, (40467/125000)⟩⟩, ⟨.polynomial 7, [9, 73, 25, 42, 51], ⟨127, true, (7241/62500)⟩⟩, ⟨.polynomial 8, [84, 7, 28, 3, 59], ⟨123, true, (110851/500000)⟩⟩, ⟨.polynomial 47, [4, 30, 0, 72, 49], ⟨236, true, (149291/1000000)⟩⟩, ⟨.polynomial 10, [75, 31, 10, 73, 50], ⟨346, true, (60663/500000)⟩⟩, ⟨.polynomial 55, [9, 72, 8, 80, 56], ⟨45, true, (190459/1000000)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (190459/1000000)⟩, ⟨346, true, (60663/500000)⟩, ⟨236, true, (149291/1000000)⟩, ⟨123, true, (110851/500000)⟩, ⟨127, true, (7241/62500)⟩, ⟨478, true, (40467/125000)⟩, ⟨247, false, (580783/1000000)⟩, ⟨235, true, (83173/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [87, 45, 83, 14, 62], ⟨129, true, (99207/1000000)⟩⟩, ⟨.polynomial 14, [12, 69, 75, 21, 18], ⟨157, true, (80873/500000)⟩⟩, ⟨.polynomial 16, [15, 71, 1, 72, 56], ⟨149, true, (100421/1000000)⟩⟩, ⟨.polynomial 18, [36, 87, 71, 89, 77, 45, 64], ⟨367, true, (74043/500000)⟩⟩, ⟨.polynomial 21, [44, 82, 72, 17, 32, 3, 31], ⟨147, true, (152583/1000000)⟩⟩, ⟨.polynomial 48, [15, 38, 85, 37, 90, 8, 58], ⟨26, true, (1057/5000)⟩⟩, ⟨.polynomial 49, [6, 39, 78, 38, 91, 17, 59], ⟨56, true, (95043/500000)⟩⟩, ⟨.polynomial 50, [7, 81, 33, 39, 91, 19, 59], ⟨47, true, (150543/1000000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (150543/1000000)⟩, ⟨56, true, (95043/500000)⟩, ⟨26, true, (1057/5000)⟩, ⟨147, true, (152583/1000000)⟩, ⟨367, true, (74043/500000)⟩, ⟨149, true, (100421/1000000)⟩, ⟨157, true, (80873/500000)⟩, ⟨129, true, (99207/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [1, 82, 39, 40, 92, 41, 60], ⟨67, true, (28333/250000)⟩⟩, ⟨.polynomial 57, [20, 94, 17, 10, 41, 81, 72], ⟨146, true, (171163/1000000)⟩⟩, ⟨.polynomial 23, [20, 8, 24, 94, 97, 36, 72], ⟨257, true, (11669/62500)⟩⟩, ⟨.polynomial 25, [8, 40, 10, 39, 24, 79, 68], ⟨679, true, (52677/500000)⟩⟩, ⟨.polynomial 51, [22, 79, 21, 90, 99, 37, 69], ⟨79, true, (21619/200000)⟩⟩, ⟨.polynomial 27, [7, 98, 93], ⟨24, true, (1987/5000)⟩⟩, ⟨.polynomial 29, [98, 37, 12], ⟨15, true, (38393/100000)⟩⟩, ⟨.polynomial 52, [99, 2, 39], ⟨59, true, (3599/10000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (3599/10000)⟩, ⟨15, true, (38393/100000)⟩, ⟨24, true, (1987/5000)⟩, ⟨79, true, (21619/200000)⟩, ⟨679, true, (52677/500000)⟩, ⟨257, true, (11669/62500)⟩, ⟨146, true, (171163/1000000)⟩, ⟨67, true, (28333/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨59, true, (3599/10000)⟩, ⟨15, true, (38393/100000)⟩, ⟨24, true, (1987/5000)⟩, ⟨79, true, (21619/200000)⟩, ⟨679, true, (52677/500000)⟩, ⟨257, true, (11669/62500)⟩, ⟨146, true, (171163/1000000)⟩, ⟨67, true, (28333/250000)⟩, ⟨47, true, (150543/1000000)⟩, ⟨56, true, (95043/500000)⟩, ⟨26, true, (1057/5000)⟩, ⟨147, true, (152583/1000000)⟩, ⟨367, true, (74043/500000)⟩, ⟨149, true, (100421/1000000)⟩, ⟨157, true, (80873/500000)⟩, ⟨129, true, (99207/1000000)⟩, ⟨346, true, (60663/500000)⟩, ⟨236, true, (149291/1000000)⟩, ⟨123, true, (110851/500000)⟩, ⟨127, true, (7241/62500)⟩, ⟨478, true, (40467/125000)⟩, ⟨247, false, (580783/1000000)⟩, ⟨135, true, (146807/200000)⟩, ⟨134, true, (70343/100000)⟩, ⟨249, true, (356937/500000)⟩, ⟨124, true, (70343/100000)⟩, ⟨36, true, (242589/1000000)⟩, ⟨17, true, (4037/31250)⟩, ⟨579, true, (31761/200000)⟩, ⟨479, true, (25339/125000)⟩, ⟨457, true, (64423/500000)⟩, ⟨467, true, (5179/50000)⟩, ⟨267, true, (31221/200000)⟩, ⟨567, true, (26837/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 35, 39, 40, 41, 42, 44, 45, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [27, 7, 50], ⟨16, true, (83879/250000)⟩⟩, ⟨.polynomial 30, [18, 62, 58], ⟨235, true, (335291/1000000)⟩⟩, ⟨.polynomial 53, [41, 64, 8], ⟨126, false, (153083/250000)⟩⟩, ⟨.polynomial 31, [8, 63, 31], ⟨259, true, (438509/1000000)⟩⟩, ⟨.polynomial 32, [23, 36, 54], ⟨126, true, (364961/1000000)⟩⟩, ⟨.polynomial 59, [40, 61, 16], ⟨347, false, (9858/15625)⟩⟩, ⟨.polynomial 33, [22, 18, 37], ⟨347, true, (5828/15625)⟩⟩, ⟨.polynomial 34, [64, 19, 40], ⟨357, true, (375271/1000000)⟩⟩]
def state27 : List Endpoint := [⟨357, true, (375271/1000000)⟩, ⟨347, true, (5828/15625)⟩, ⟨347, false, (9858/15625)⟩, ⟨126, true, (364961/1000000)⟩, ⟨259, true, (438509/1000000)⟩, ⟨126, false, (153083/250000)⟩, ⟨235, true, (335291/1000000)⟩, ⟨16, true, (83879/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [64, 20, 58], ⟨136, true, (167043/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (38393/100000)⟩⟩, ⟨.polynomial 60, [33], ⟨145, false, (29657/100000)⟩⟩, ⟨.polynomial 61, [33], ⟨345, false, (53193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [59, 74, 79, 22, 12, 8, 64], ⟨569, true, (87771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 29, 80, 39, 79, 5, 43], ⟨567, true, (135291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 28, 41, 80, 24, 75, 9], ⟨267, true, (160339/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 29, 42, 81, 82, 69, 21], ⟨467, true, (52007/500000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (52007/500000)⟩, ⟨267, true, (160339/1000000)⟩, ⟨567, true, (135291/1000000)⟩, ⟨569, true, (87771/500000)⟩, ⟨345, false, (53193/200000)⟩, ⟨145, false, (29657/100000)⟩, ⟨13, true, (38393/100000)⟩, ⟨136, true, (167043/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [58, 44, 19, 82, 18, 79, 40], ⟨247, true, (368767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [56, 23, 12, 79, 55, 32], ⟨269, false, (120361/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [39, 2, 3, 80, 42, 47], ⟨469, true, (160309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [57, 48, 79, 2, 44, 34], ⟨127, true, (14547/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [58, 49, 80, 3, 58], ⟨479, false, (51841/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [18, 71, 6, 1, 84, 76, 75], ⟨457, true, (129237/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 72, 7, 2, 46, 35, 3], ⟨479, true, (204973/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 73, 8, 3, 19, 74, 10], ⟨579, true, (80581/500000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (80581/500000)⟩, ⟨479, true, (204973/1000000)⟩, ⟨457, true, (129237/1000000)⟩, ⟨479, false, (51841/125000)⟩, ⟨127, true, (14547/125000)⟩, ⟨469, true, (160309/1000000)⟩, ⟨269, false, (120361/200000)⟩, ⟨247, true, (368767/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 28, 84, 9, 93, 23, 89], ⟨17, true, (130477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [60, 36, 81, 18, 84, 59], ⟨357, false, (617807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [20, 10, 38, 42, 48, 81, 40], ⟨156, true, (231513/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 0, 18, 84, 95, 17], ⟨36, true, (153/625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [62, 1, 19, 85, 26, 46], ⟨236, true, (151323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [63, 2, 20, 86, 63], ⟨136, false, (275991/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [4, 16, 42, 87, 88, 83, 50], ⟨468, true, (127733/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 81, 43, 87, 53, 4], ⟨157, true, (162679/1000000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (162679/1000000)⟩, ⟨468, true, (127733/1000000)⟩, ⟨136, false, (275991/500000)⟩, ⟨236, true, (151323/1000000)⟩, ⟨36, true, (153/625)⟩, ⟨156, true, (231513/1000000)⟩, ⟨357, false, (617807/1000000)⟩, ⟨17, true, (130477/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨157, true, (162679/1000000)⟩, ⟨468, true, (127733/1000000)⟩, ⟨136, false, (275991/500000)⟩, ⟨236, true, (151323/1000000)⟩, ⟨36, true, (153/625)⟩, ⟨156, true, (231513/1000000)⟩, ⟨17, true, (130477/1000000)⟩, ⟨579, true, (80581/500000)⟩, ⟨479, true, (204973/1000000)⟩, ⟨457, true, (129237/1000000)⟩, ⟨479, false, (51841/125000)⟩, ⟨269, false, (120361/200000)⟩, ⟨247, true, (368767/1000000)⟩, ⟨467, true, (52007/500000)⟩, ⟨267, true, (160339/1000000)⟩, ⟨567, true, (135291/1000000)⟩, ⟨345, false, (53193/200000)⟩, ⟨145, false, (29657/100000)⟩, ⟨13, true, (38393/100000)⟩, ⟨136, true, (167043/500000)⟩, ⟨24, true, (1987/5000)⟩, ⟨679, true, (52677/500000)⟩, ⟨146, true, (171163/1000000)⟩, ⟨47, true, (150543/1000000)⟩, ⟨56, true, (95043/500000)⟩, ⟨147, true, (152583/1000000)⟩, ⟨149, true, (100421/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 34, 36, 38, 40, 41, 43, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [13, 43], ⟨124, true, (87983/125000)⟩⟩, ⟨.polynomial 38, [14, 22], ⟨249, true, (358109/500000)⟩⟩, ⟨.polynomial 39, [15, 45], ⟨134, true, (87983/125000)⟩⟩, ⟨.polynomial 40, [18, 46], ⟨135, true, (735141/1000000)⟩⟩, ⟨.polynomial 42, [27, 10, 29], ⟨14, true, (433603/1000000)⟩⟩, ⟨.polynomial 54, [64, 11, 5], ⟨15, true, (96539/250000)⟩⟩, ⟨.polynomial 44, [9, 60, 56], ⟨235, true, (337323/1000000)⟩⟩, ⟨.polynomial 45, [38, 60, 15], ⟨247, false, (289261/500000)⟩⟩]
def state31 : List Endpoint := [⟨247, false, (289261/500000)⟩, ⟨235, true, (337323/1000000)⟩, ⟨15, true, (96539/250000)⟩, ⟨14, true, (433603/1000000)⟩, ⟨135, true, (735141/1000000)⟩, ⟨134, true, (87983/125000)⟩, ⟨249, true, (358109/500000)⟩, ⟨124, true, (87983/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [21, 9, 49], ⟨478, true, (324747/1000000)⟩⟩, ⟨.polynomial 8, [72, 5, 27, 2, 47], ⟨123, true, (225759/1000000)⟩⟩, ⟨.polynomial 47, [3, 29, 0, 60, 37], ⟨236, true, (9533/62500)⟩⟩, ⟨.polynomial 10, [63, 30, 8, 61, 38], ⟨346, true, (60879/500000)⟩⟩, ⟨.polynomial 55, [32, 60, 7, 68, 44], ⟨45, true, (194019/1000000)⟩⟩, ⟨.polynomial 62, [46, 30, 43, 29, 9], ⟨245, false, (607429/1000000)⟩⟩, ⟨.polynomial 12, [76, 40, 72, 13, 51], ⟨129, true, (19867/200000)⟩⟩, ⟨.polynomial 14, [11, 58, 64, 20, 17], ⟨157, true, (32573/200000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (32573/200000)⟩, ⟨129, true, (19867/200000)⟩, ⟨245, false, (607429/1000000)⟩, ⟨45, true, (194019/1000000)⟩, ⟨346, true, (60879/500000)⟩, ⟨236, true, (9533/62500)⟩, ⟨123, true, (225759/1000000)⟩, ⟨478, true, (324747/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [28, 58, 69, 41, 26], ⟨127, true, (116909/1000000)⟩⟩, ⟨.polynomial 16, [15, 61, 2, 62, 46], ⟨149, true, (100727/1000000)⟩⟩, ⟨.polynomial 18, [37, 77, 61, 79, 67, 42, 54], ⟨367, true, (74651/500000)⟩⟩, ⟨.polynomial 21, [41, 72, 62, 17, 32, 4, 30], ⟨147, true, (1543/10000)⟩⟩, ⟨.polynomial 48, [40, 39, 75, 38, 80, 10, 48], ⟨26, true, (54041/250000)⟩⟩, ⟨.polynomial 49, [8, 40, 68, 39, 81, 17, 49], ⟨56, true, (192691/1000000)⟩⟩, ⟨.polynomial 50, [9, 71, 31, 40, 81, 19, 49], ⟨47, true, (151879/1000000)⟩⟩, ⟨.polynomial 56, [1, 72, 38, 41, 82, 42, 50], ⟨67, true, (57577/500000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (57577/500000)⟩, ⟨47, true, (151879/1000000)⟩, ⟨56, true, (192691/1000000)⟩, ⟨26, true, (54041/250000)⟩, ⟨147, true, (1543/10000)⟩, ⟨367, true, (74651/500000)⟩, ⟨149, true, (100727/1000000)⟩, ⟨127, true, (116909/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [20, 84, 18, 12, 42, 71, 62], ⟨146, true, (172381/1000000)⟩⟩, ⟨.polynomial 23, [45, 9, 24, 84, 87, 34, 62], ⟨257, true, (11803/62500)⟩⟩, ⟨.polynomial 25, [8, 40, 11, 39, 24, 69, 58], ⟨679, true, (3319/31250)⟩⟩, ⟨.polynomial 51, [47, 69, 22, 80, 89, 35, 59], ⟨79, true, (109921/1000000)⟩⟩, ⟨.polynomial 27, [7, 88, 83], ⟨24, true, (100541/250000)⟩⟩, ⟨.polynomial 29, [88, 35, 13], ⟨15, true, (193171/500000)⟩⟩, ⟨.polynomial 52, [89, 2, 37], ⟨59, true, (364083/1000000)⟩⟩, ⟨.polynomial 58, [37, 7, 74], ⟨16, true, (338631/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (338631/1000000)⟩, ⟨59, true, (364083/1000000)⟩, ⟨15, true, (193171/500000)⟩, ⟨24, true, (100541/250000)⟩, ⟨79, true, (109921/1000000)⟩, ⟨679, true, (3319/31250)⟩, ⟨257, true, (11803/62500)⟩, ⟨146, true, (172381/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [21, 86, 82], ⟨235, true, (10579/31250)⟩⟩, ⟨.polynomial 53, [65, 88, 8], ⟨126, false, (305557/500000)⟩⟩, ⟨.polynomial 31, [8, 87, 41], ⟨259, true, (44301/100000)⟩⟩, ⟨.polynomial 32, [18, 49, 78], ⟨126, true, (46281/125000)⟩⟩, ⟨.polynomial 59, [64, 85, 16], ⟨347, false, (125839/200000)⟩⟩, ⟨.polynomial 33, [25, 18, 50], ⟨347, true, (187537/500000)⟩⟩, ⟨.polynomial 34, [88, 19, 53], ⟨357, true, (377593/1000000)⟩⟩, ⟨.polynomial 35, [88, 20, 82], ⟨136, true, (167651/500000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (167651/500000)⟩, ⟨357, true, (377593/1000000)⟩, ⟨347, true, (187537/500000)⟩, ⟨347, false, (125839/200000)⟩, ⟨126, true, (46281/125000)⟩, ⟨259, true, (44301/100000)⟩, ⟨126, false, (305557/500000)⟩, ⟨235, true, (10579/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [7, 26], ⟨234, true, (137519/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (193171/500000)⟩⟩, ⟨.polynomial 60, [39], ⟨145, false, (37017/125000)⟩⟩, ⟨.polynomial 61, [39], ⟨345, false, (264859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [84, 99, 104, 23, 13, 9, 89], ⟨569, true, (22089/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 33, 105, 49, 104, 6, 54], ⟨567, true, (33941/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [84, 96, 24, 50, 4, 73], ⟨136, false, (549811/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [83, 31, 53, 106, 26, 101, 11], ⟨267, true, (8123/50000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (8123/50000)⟩, ⟨136, false, (549811/1000000)⟩, ⟨567, true, (33941/250000)⟩, ⟨569, true, (22089/125000)⟩, ⟨345, false, (264859/1000000)⟩, ⟨145, false, (37017/125000)⟩, ⟨13, true, (193171/500000)⟩, ⟨234, true, (137519/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨267, true, (8123/50000)⟩, ⟨136, false, (549811/1000000)⟩, ⟨567, true, (33941/250000)⟩, ⟨569, true, (22089/125000)⟩, ⟨345, false, (264859/1000000)⟩, ⟨145, false, (37017/125000)⟩, ⟨13, true, (193171/500000)⟩, ⟨234, true, (137519/1000000)⟩, ⟨136, true, (167651/500000)⟩, ⟨347, true, (187537/500000)⟩, ⟨347, false, (125839/200000)⟩, ⟨126, true, (46281/125000)⟩, ⟨259, true, (44301/100000)⟩, ⟨126, false, (305557/500000)⟩, ⟨235, true, (10579/31250)⟩, ⟨16, true, (338631/1000000)⟩, ⟨24, true, (100541/250000)⟩, ⟨79, true, (109921/1000000)⟩, ⟨679, true, (3319/31250)⟩, ⟨146, true, (172381/1000000)⟩, ⟨67, true, (57577/500000)⟩, ⟨47, true, (151879/1000000)⟩, ⟨56, true, (192691/1000000)⟩, ⟨147, true, (1543/10000)⟩, ⟨367, true, (74651/500000)⟩, ⟨149, true, (100727/1000000)⟩, ⟨127, true, (116909/1000000)⟩, ⟨157, true, (32573/200000)⟩, ⟨129, true, (19867/200000)⟩, ⟨346, true, (60879/500000)⟩, ⟨123, true, (225759/1000000)⟩, ⟨478, true, (324747/1000000)⟩, ⟨247, false, (289261/500000)⟩, ⟨135, true, (735141/1000000)⟩, ⟨249, true, (358109/500000)⟩, ⟨17, true, (130477/1000000)⟩, ⟨579, true, (80581/500000)⟩, ⟨479, true, (204973/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 36, 38, 39, 40, 44, 46, 54, 55, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 27, 35, 70, 71, 58, 19], ⟨467, true, (20837/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [47, 37, 18, 71, 17, 68, 35], ⟨247, true, (92671/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [45, 21, 13, 68, 44, 30], ⟨269, false, (300287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [35, 2, 3, 69, 37, 40], ⟨469, true, (40483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [46, 41, 68, 2, 46], ⟨479, false, (412811/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [18, 59, 5, 31, 72, 64, 63], ⟨457, true, (25883/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 60, 6, 32, 40, 31, 2], ⟨479, true, (206101/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 61, 7, 33, 19, 62, 10], ⟨579, true, (162279/1000000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (162279/1000000)⟩, ⟨479, true, (206101/1000000)⟩, ⟨457, true, (25883/200000)⟩, ⟨479, false, (412811/1000000)⟩, ⟨469, true, (40483/250000)⟩, ⟨269, false, (300287/500000)⟩, ⟨247, true, (92671/250000)⟩, ⟨467, true, (20837/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 26, 72, 8, 81, 23, 77], ⟨17, true, (32759/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [48, 32, 69, 18, 72, 47], ⟨357, false, (61609/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [20, 9, 34, 39, 43, 69, 37], ⟨156, true, (232399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [49, 0, 19, 72, 25, 41], ⟨236, true, (153457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 14, 36, 73, 74, 69, 43], ⟨468, true, (63991/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 67, 37, 73, 46, 2], ⟨157, true, (81829/500000)⟩⟩, ⟨.polynomial 37, [13, 68], ⟨124, true, (140807/200000)⟩⟩, ⟨.polynomial 38, [14, 33], ⟨249, true, (717243/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (717243/1000000)⟩, ⟨124, true, (140807/200000)⟩, ⟨157, true, (81829/500000)⟩, ⟨468, true, (63991/500000)⟩, ⟨236, true, (153457/1000000)⟩, ⟨156, true, (232399/1000000)⟩, ⟨357, false, (61609/100000)⟩, ⟨17, true, (32759/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [15, 70], ⟨134, true, (140807/200000)⟩⟩, ⟨.polynomial 40, [19, 71], ⟨135, true, (367807/500000)⟩⟩, ⟨.polynomial 42, [39, 9, 41], ⟨14, true, (87443/200000)⟩⟩, ⟨.polynomial 54, [89, 10, 5], ⟨15, true, (193847/500000)⟩⟩, ⟨.polynomial 43, [11, 40, 74], ⟨16, true, (33919/100000)⟩⟩, ⟨.polynomial 44, [9, 86, 82], ⟨235, true, (339457/1000000)⟩⟩, ⟨.polynomial 45, [64, 86, 15], ⟨247, false, (288697/500000)⟩⟩, ⟨.polynomial 46, [22, 10, 75], ⟨478, true, (325167/1000000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (325167/1000000)⟩, ⟨247, false, (288697/500000)⟩, ⟨235, true, (339457/1000000)⟩, ⟨16, true, (33919/100000)⟩, ⟨15, true, (193847/500000)⟩, ⟨14, true, (87443/200000)⟩, ⟨135, true, (367807/500000)⟩, ⟨134, true, (140807/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [98, 6, 30, 2, 73], ⟨123, true, (113839/500000)⟩⟩, ⟨.polynomial 47, [3, 33, 0, 86, 63], ⟨236, true, (4813/31250)⟩⟩, ⟨.polynomial 10, [89, 34, 9, 87, 64], ⟨346, true, (30487/250000)⟩⟩, ⟨.polynomial 55, [43, 86, 8, 94, 70], ⟨45, true, (612/3125)⟩⟩, ⟨.polynomial 62, [72, 33, 69, 32, 10], ⟨245, false, (605333/1000000)⟩⟩, ⟨.polynomial 12, [102, 54, 98, 14, 77], ⟨129, true, (49697/500000)⟩⟩, ⟨.polynomial 14, [12, 84, 90, 19, 31], ⟨157, true, (81869/500000)⟩⟩, ⟨.polynomial 63, [29, 84, 95, 54, 26], ⟨127, true, (11827/100000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (11827/100000)⟩, ⟨157, true, (81869/500000)⟩, ⟨129, true, (49697/500000)⟩, ⟨245, false, (605333/1000000)⟩, ⟨45, true, (612/3125)⟩, ⟨346, true, (30487/250000)⟩, ⟨236, true, (4813/31250)⟩, ⟨123, true, (113839/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, true, (11827/100000)⟩, ⟨157, true, (81869/500000)⟩, ⟨129, true, (49697/500000)⟩, ⟨245, false, (605333/1000000)⟩, ⟨45, true, (612/3125)⟩, ⟨346, true, (30487/250000)⟩, ⟨236, true, (4813/31250)⟩, ⟨123, true, (113839/500000)⟩, ⟨478, true, (325167/1000000)⟩, ⟨247, false, (288697/500000)⟩, ⟨16, true, (33919/100000)⟩, ⟨15, true, (193847/500000)⟩, ⟨14, true, (87443/200000)⟩, ⟨135, true, (367807/500000)⟩, ⟨134, true, (140807/200000)⟩, ⟨249, true, (717243/1000000)⟩, ⟨124, true, (140807/200000)⟩, ⟨17, true, (32759/250000)⟩, ⟨579, true, (162279/1000000)⟩, ⟨479, true, (206101/1000000)⟩, ⟨457, true, (25883/200000)⟩, ⟨269, false, (300287/500000)⟩, ⟨467, true, (20837/200000)⟩, ⟨267, true, (8123/50000)⟩, ⟨567, true, (33941/250000)⟩, ⟨13, true, (193171/500000)⟩, ⟨234, true, (137519/1000000)⟩, ⟨136, true, (167651/500000)⟩, ⟨24, true, (100541/250000)⟩, ⟨146, true, (172381/1000000)⟩, ⟨56, true, (192691/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 29, 31, 32, 34, 38, 39, 40, 48, 51, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 16, [15, 48, 2, 49, 33], ⟨149, true, (100861/1000000)⟩⟩, ⟨.polynomial 18, [28, 64, 48, 66, 54, 31, 41], ⟨367, true, (1873/12500)⟩⟩, ⟨.polynomial 65, [27, 61, 29, 30, 12, 28, 38], ⟨36, true, (248057/1000000)⟩⟩, ⟨.polynomial 21, [32, 60, 50, 18, 25, 5, 24], ⟨147, true, (77501/500000)⟩⟩, ⟨.polynomial 48, [32, 31, 63, 29, 68, 11, 36], ⟨26, true, (218997/1000000)⟩⟩, ⟨.polynomial 49, [9, 32, 56, 30, 69, 18, 37], ⟨56, true, (193963/1000000)⟩⟩, ⟨.polynomial 50, [10, 59, 26, 31, 69, 20, 37], ⟨47, true, (38131/250000)⟩⟩, ⟨.polynomial 56, [1, 60, 31, 32, 70, 34, 38], ⟨67, true, (115999/1000000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (115999/1000000)⟩, ⟨47, true, (38131/250000)⟩, ⟨56, true, (193963/1000000)⟩, ⟨26, true, (218997/1000000)⟩, ⟨147, true, (77501/500000)⟩, ⟨36, true, (248057/1000000)⟩, ⟨367, true, (1873/12500)⟩, ⟨149, true, (100861/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [21, 72, 19, 13, 33, 59, 50], ⟨146, true, (34597/200000)⟩⟩, ⟨.polynomial 23, [37, 10, 25, 72, 75, 29, 50], ⟨257, true, (47597/250000)⟩⟩, ⟨.polynomial 25, [9, 33, 12, 32, 25, 57, 46], ⟨679, true, (26653/250000)⟩⟩, ⟨.polynomial 51, [39, 57, 23, 68, 77, 30, 47], ⟨79, true, (11093/100000)⟩⟩, ⟨.polynomial 27, [7, 76, 71], ⟨24, true, (404997/1000000)⟩⟩, ⟨.polynomial 29, [76, 30, 14], ⟨15, true, (193887/500000)⟩⟩, ⟨.polynomial 52, [77, 2, 32], ⟨59, true, (366209/1000000)⟩⟩, ⟨.polynomial 58, [32, 7, 62], ⟨16, true, (68007/200000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (68007/200000)⟩, ⟨59, true, (366209/1000000)⟩, ⟨15, true, (193887/500000)⟩, ⟨24, true, (404997/1000000)⟩, ⟨79, true, (11093/100000)⟩, ⟨679, true, (26653/250000)⟩, ⟨257, true, (47597/250000)⟩, ⟨146, true, (34597/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 30, [22, 74, 70], ⟨235, true, (21251/62500)⟩⟩, ⟨.polynomial 53, [53, 76, 8], ⟨126, false, (61051/100000)⟩⟩, ⟨.polynomial 31, [8, 75, 36], ⟨259, true, (445667/1000000)⟩⟩, ⟨.polynomial 32, [19, 42, 66], ⟨126, true, (37373/100000)⟩⟩, ⟨.polynomial 59, [52, 73, 16], ⟨347, false, (628493/1000000)⟩⟩, ⟨.polynomial 33, [26, 19, 43], ⟨347, true, (375973/1000000)⟩⟩, ⟨.polynomial 34, [76, 20, 46], ⟨357, true, (94651/250000)⟩⟩, ⟨.polynomial 35, [76, 21, 70], ⟨136, true, (2099/6250)⟩⟩]
def state43 : List Endpoint := [⟨136, true, (2099/6250)⟩, ⟨357, true, (94651/250000)⟩, ⟨347, true, (375973/1000000)⟩, ⟨347, false, (628493/1000000)⟩, ⟨126, true, (37373/100000)⟩, ⟨259, true, (445667/1000000)⟩, ⟨126, false, (61051/100000)⟩, ⟨235, true, (21251/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [7, 27], ⟨234, true, (6941/50000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (193887/500000)⟩⟩, ⟨.polynomial 60, [40], ⟨145, false, (59193/200000)⟩⟩, ⟨.polynomial 61, [40], ⟨345, false, (132193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [72, 87, 92, 23, 13, 9, 77], ⟨569, true, (177357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 34, 93, 26, 92, 6, 49], ⟨567, true, (68037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [72, 84, 24, 27, 4, 61], ⟨136, false, (548387/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 32, 48, 94, 26, 89, 11], ⟨267, true, (20477/125000)⟩⟩]
def state44 : List Endpoint := [⟨267, true, (20477/125000)⟩, ⟨136, false, (548387/1000000)⟩, ⟨567, true, (68037/500000)⟩, ⟨569, true, (177357/1000000)⟩, ⟨345, false, (132193/500000)⟩, ⟨145, false, (59193/200000)⟩, ⟨13, true, (193887/500000)⟩, ⟨234, true, (6941/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 33, 49, 95, 96, 83, 23], ⟨467, true, (10427/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 51, 21, 96, 20, 93, 48], ⟨247, true, (371733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [70, 25, 14, 93, 69, 36], ⟨269, false, (599963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [44, 2, 3, 94, 50, 54], ⟨469, true, (162721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [71, 55, 93, 2, 71], ⟨479, false, (205881/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [19, 84, 5, 37, 97, 89, 88], ⟨457, true, (129519/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [20, 85, 6, 38, 53, 37, 2], ⟨479, true, (206739/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 86, 7, 39, 20, 87, 10], ⟨579, true, (20383/125000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (20383/125000)⟩, ⟨479, true, (206739/1000000)⟩, ⟨457, true, (129519/1000000)⟩, ⟨479, false, (205881/500000)⟩, ⟨469, true, (162721/1000000)⟩, ⟨269, false, (599963/1000000)⟩, ⟨247, true, (371733/1000000)⟩, ⟨467, true, (10427/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨579, true, (20383/125000)⟩, ⟨479, true, (206739/1000000)⟩, ⟨457, true, (129519/1000000)⟩, ⟨479, false, (205881/500000)⟩, ⟨269, false, (599963/1000000)⟩, ⟨247, true, (371733/1000000)⟩, ⟨467, true, (10427/100000)⟩, ⟨267, true, (20477/125000)⟩, ⟨136, false, (548387/1000000)⟩, ⟨567, true, (68037/500000)⟩, ⟨345, false, (132193/500000)⟩, ⟨145, false, (59193/200000)⟩, ⟨13, true, (193887/500000)⟩, ⟨234, true, (6941/50000)⟩, ⟨136, true, (2099/6250)⟩, ⟨347, true, (375973/1000000)⟩, ⟨347, false, (628493/1000000)⟩, ⟨235, true, (21251/62500)⟩, ⟨16, true, (68007/200000)⟩, ⟨24, true, (404997/1000000)⟩, ⟨679, true, (26653/250000)⟩, ⟨146, true, (34597/200000)⟩, ⟨67, true, (115999/1000000)⟩, ⟨47, true, (38131/250000)⟩, ⟨56, true, (193963/1000000)⟩, ⟨147, true, (77501/500000)⟩, ⟨367, true, (1873/12500)⟩, ⟨149, true, (100861/1000000)⟩, ⟨157, true, (81869/500000)⟩, ⟨346, true, (30487/250000)⟩, ⟨123, true, (113839/500000)⟩, ⟨478, true, (325167/1000000)⟩, ⟨135, true, (367807/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 23, 24, 27, 29, 31, 32, 33, 34, 36, 38, 39, 41, 45, 47, 48, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 20, 59, 7, 68, 18, 64], ⟨17, true, (32823/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [35, 26, 56, 16, 59, 34], ⟨357, false, (153847/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 28, 31, 34, 56, 30], ⟨156, true, (232863/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [36, 0, 17, 59, 20, 33], ⟨236, true, (154439/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 13, 30, 60, 61, 56, 35], ⟨468, true, (64043/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 54, 31, 60, 37, 2], ⟨157, true, (82121/500000)⟩⟩, ⟨.polynomial 37, [12, 55], ⟨124, true, (17603/25000)⟩⟩, ⟨.polynomial 38, [13, 27], ⟨249, true, (179433/250000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (179433/250000)⟩, ⟨124, true, (17603/25000)⟩, ⟨157, true, (82121/500000)⟩, ⟨468, true, (64043/500000)⟩, ⟨236, true, (154439/1000000)⟩, ⟨156, true, (232863/1000000)⟩, ⟨357, false, (153847/250000)⟩, ⟨17, true, (32823/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [14, 57], ⟨134, true, (17603/25000)⟩⟩, ⟨.polynomial 40, [18, 58], ⟨135, true, (183981/250000)⟩⟩, ⟨.polynomial 42, [33, 9, 35], ⟨14, true, (219409/500000)⟩⟩, ⟨.polynomial 54, [76, 10, 5], ⟨15, true, (194267/500000)⟩⟩, ⟨.polynomial 43, [11, 34, 61], ⟨16, true, (340291/1000000)⟩⟩, ⟨.polynomial 44, [9, 73, 69], ⟨235, true, (340439/1000000)⟩⟩, ⟨.polynomial 45, [51, 73, 15], ⟨247, false, (144189/250000)⟩⟩, ⟨.polynomial 46, [21, 10, 62], ⟨478, true, (81339/250000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (81339/250000)⟩, ⟨247, false, (144189/250000)⟩, ⟨235, true, (340439/1000000)⟩, ⟨16, true, (340291/1000000)⟩, ⟨15, true, (194267/500000)⟩, ⟨14, true, (219409/500000)⟩, ⟨135, true, (183981/250000)⟩, ⟨134, true, (17603/25000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 8, [85, 6, 28, 2, 60], ⟨123, true, (2287/10000)⟩⟩, ⟨.polynomial 47, [3, 31, 0, 73, 50], ⟨236, true, (154709/1000000)⟩⟩, ⟨.polynomial 10, [76, 32, 9, 74, 51], ⟨346, true, (122033/1000000)⟩⟩, ⟨.polynomial 55, [38, 73, 8, 81, 57], ⟨45, true, (196749/1000000)⟩⟩, ⟨.polynomial 62, [59, 31, 56, 30, 10], ⟨245, false, (604363/1000000)⟩⟩, ⟨.polynomial 12, [89, 48, 85, 14, 64], ⟨129, true, (99421/1000000)⟩⟩, ⟨.polynomial 14, [12, 71, 77, 19, 30], ⟨157, true, (82147/500000)⟩⟩, ⟨.polynomial 63, [28, 71, 82, 48, 26], ⟨127, true, (118967/1000000)⟩⟩]
def state48 : List Endpoint := [⟨127, true, (118967/1000000)⟩, ⟨157, true, (82147/500000)⟩, ⟨129, true, (99421/1000000)⟩, ⟨245, false, (604363/1000000)⟩, ⟨45, true, (196749/1000000)⟩, ⟨346, true, (122033/1000000)⟩, ⟨236, true, (154709/1000000)⟩, ⟨123, true, (2287/10000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [16, 74, 2, 75, 59], ⟨149, true, (25231/250000)⟩⟩, ⟨.polynomial 18, [39, 90, 74, 92, 80, 49, 67], ⟨367, true, (30019/200000)⟩⟩, ⟨.polynomial 65, [38, 87, 40, 45, 13, 39, 64], ⟨36, true, (12511/50000)⟩⟩, ⟨.polynomial 21, [48, 86, 76, 19, 33, 5, 31], ⟨147, true, (38837/250000)⟩⟩, ⟨.polynomial 48, [47, 42, 89, 40, 94, 11, 62], ⟨26, true, (22059/100000)⟩⟩, ⟨.polynomial 49, [9, 43, 82, 41, 95, 19, 63], ⟨56, true, (24327/125000)⟩⟩, ⟨.polynomial 50, [10, 85, 32, 42, 95, 21, 63], ⟨47, true, (152887/1000000)⟩⟩, ⟨.polynomial 56, [1, 86, 40, 43, 96, 45, 64], ⟨67, true, (29121/250000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (29121/250000)⟩, ⟨47, true, (152887/1000000)⟩, ⟨56, true, (24327/125000)⟩, ⟨26, true, (22059/100000)⟩, ⟨147, true, (38837/250000)⟩, ⟨36, true, (12511/50000)⟩, ⟨367, true, (30019/200000)⟩, ⟨149, true, (25231/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨67, true, (29121/250000)⟩, ⟨47, true, (152887/1000000)⟩, ⟨56, true, (24327/125000)⟩, ⟨26, true, (22059/100000)⟩, ⟨147, true, (38837/250000)⟩, ⟨36, true, (12511/50000)⟩, ⟨367, true, (30019/200000)⟩, ⟨149, true, (25231/250000)⟩, ⟨127, true, (118967/1000000)⟩, ⟨157, true, (82147/500000)⟩, ⟨129, true, (99421/1000000)⟩, ⟨245, false, (604363/1000000)⟩, ⟨346, true, (122033/1000000)⟩, ⟨236, true, (154709/1000000)⟩, ⟨123, true, (2287/10000)⟩, ⟨478, true, (81339/250000)⟩, ⟨247, false, (144189/250000)⟩, ⟨15, true, (194267/500000)⟩, ⟨14, true, (219409/500000)⟩, ⟨135, true, (183981/250000)⟩, ⟨134, true, (17603/25000)⟩, ⟨249, true, (179433/250000)⟩, ⟨124, true, (17603/25000)⟩, ⟨17, true, (32823/250000)⟩, ⟨579, true, (20383/125000)⟩, ⟨479, true, (206739/1000000)⟩, ⟨457, true, (129519/1000000)⟩, ⟨467, true, (10427/100000)⟩, ⟨267, true, (20477/125000)⟩, ⟨567, true, (68037/500000)⟩, ⟨13, true, (193887/500000)⟩, ⟨24, true, (404997/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 31, 32, 33, 34, 38, 39, 41, 44, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [19, 65, 17, 12, 30, 52, 43], ⟨146, true, (43331/250000)⟩⟩, ⟨.polynomial 23, [32, 10, 23, 65, 67, 27, 43], ⟨257, true, (191327/1000000)⟩⟩, ⟨.polynomial 25, [9, 30, 12, 29, 23, 50, 39], ⟨679, true, (26711/250000)⟩⟩, ⟨.polynomial 51, [34, 50, 21, 61, 69, 28, 40], ⟨79, true, (27867/250000)⟩⟩, ⟨.polynomial 27, [7, 69, 64], ⟨24, true, (40659/100000)⟩⟩, ⟨.polynomial 66, [10, 7, 60], ⟨35, true, (134459/250000)⟩⟩, ⟨.polynomial 29, [70, 29, 15], ⟨15, true, (194293/500000)⟩⟩, ⟨.polynomial 52, [71, 3, 31], ⟨59, true, (91883/250000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (91883/250000)⟩, ⟨15, true, (194293/500000)⟩, ⟨35, true, (134459/250000)⟩, ⟨24, true, (40659/100000)⟩, ⟨79, true, (27867/250000)⟩, ⟨679, true, (26711/250000)⟩, ⟨257, true, (191327/1000000)⟩, ⟨146, true, (43331/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [31, 8, 56], ⟨16, true, (42597/125000)⟩⟩, ⟨.polynomial 30, [22, 68, 64], ⟨235, true, (340709/1000000)⟩⟩, ⟨.polynomial 53, [47, 70, 9], ⟨126, false, (610171/1000000)⟩⟩, ⟨.polynomial 31, [9, 69, 35], ⟨259, true, (447391/1000000)⟩⟩, ⟨.polynomial 32, [20, 40, 60], ⟨126, true, (375783/1000000)⟩⟩, ⟨.polynomial 59, [46, 67, 17], ⟨347, false, (628147/1000000)⟩⟩, ⟨.polynomial 33, [26, 20, 41], ⟨347, true, (188199/500000)⟩⟩, ⟨.polynomial 34, [70, 21, 44], ⟨357, true, (379169/1000000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (379169/1000000)⟩, ⟨347, true, (188199/500000)⟩, ⟨347, false, (628147/1000000)⟩, ⟨126, true, (375783/1000000)⟩, ⟨259, true, (447391/1000000)⟩, ⟨126, false, (610171/1000000)⟩, ⟨235, true, (340709/1000000)⟩, ⟨16, true, (42597/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [70, 22, 64], ⟨136, true, (67219/200000)⟩⟩, ⟨.polynomial 64, [7, 28], ⟨234, true, (69713/500000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (194293/500000)⟩⟩, ⟨.polynomial 60, [39], ⟨145, false, (7397/25000)⟩⟩, ⟨.polynomial 61, [39], ⟨345, false, (66019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 81, 86, 24, 13, 9, 71], ⟨569, true, (177767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 34, 87, 27, 86, 6, 48], ⟨567, true, (27253/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 78, 25, 28, 4, 55], ⟨136, false, (8557/15625)⟩⟩]
def state52 : List Endpoint := [⟨136, false, (8557/15625)⟩, ⟨567, true, (27253/200000)⟩, ⟨569, true, (177767/1000000)⟩, ⟨345, false, (66019/250000)⟩, ⟨145, false, (7397/25000)⟩, ⟨13, true, (194293/500000)⟩, ⟨234, true, (69713/500000)⟩, ⟨136, true, (67219/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 33, 47, 88, 27, 83, 11], ⟨267, true, (2572/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 34, 48, 89, 90, 77, 24], ⟨467, true, (52159/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [66, 50, 22, 90, 21, 87, 47], ⟨247, true, (186173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [64, 26, 14, 87, 63, 37], ⟨269, false, (299811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [44, 2, 3, 88, 49, 53], ⟨469, true, (10197/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [65, 54, 87, 2, 65], ⟨479, false, (411149/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [19, 78, 5, 38, 91, 83, 82], ⟨457, true, (129579/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [20, 79, 6, 39, 52, 38, 2], ⟨479, true, (51767/250000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (51767/250000)⟩, ⟨457, true, (129579/1000000)⟩, ⟨479, false, (411149/1000000)⟩, ⟨469, true, (10197/62500)⟩, ⟨269, false, (299811/500000)⟩, ⟨247, true, (186173/500000)⟩, ⟨467, true, (52159/500000)⟩, ⟨267, true, (2572/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 80, 7, 40, 20, 81, 10], ⟨579, true, (81771/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 30, 91, 8, 99, 24, 96], ⟨17, true, (131429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [67, 38, 88, 19, 91, 66], ⟨357, false, (307521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [21, 9, 41, 47, 54, 88, 44], ⟨156, true, (46627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [68, 0, 19, 91, 26, 50], ⟨236, true, (4841/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 14, 43, 92, 93, 88, 52], ⟨468, true, (64067/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 86, 44, 92, 57, 2], ⟨157, true, (82281/500000)⟩⟩, ⟨.polynomial 37, [13, 87], ⟨124, true, (88021/125000)⟩⟩]
def state54 : List Endpoint := [⟨124, true, (88021/125000)⟩, ⟨157, true, (82281/500000)⟩, ⟨468, true, (64067/500000)⟩, ⟨236, true, (4841/31250)⟩, ⟨156, true, (46627/200000)⟩, ⟨357, false, (307521/500000)⟩, ⟨17, true, (131429/1000000)⟩, ⟨579, true, (81771/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨124, true, (88021/125000)⟩, ⟨157, true, (82281/500000)⟩, ⟨468, true, (64067/500000)⟩, ⟨236, true, (4841/31250)⟩, ⟨156, true, (46627/200000)⟩, ⟨17, true, (131429/1000000)⟩, ⟨579, true, (81771/500000)⟩, ⟨479, true, (51767/250000)⟩, ⟨457, true, (129579/1000000)⟩, ⟨479, false, (411149/1000000)⟩, ⟨269, false, (299811/500000)⟩, ⟨247, true, (186173/500000)⟩, ⟨467, true, (52159/500000)⟩, ⟨267, true, (2572/15625)⟩, ⟨136, false, (8557/15625)⟩, ⟨567, true, (27253/200000)⟩, ⟨345, false, (66019/250000)⟩, ⟨145, false, (7397/25000)⟩, ⟨13, true, (194293/500000)⟩, ⟨234, true, (69713/500000)⟩, ⟨136, true, (67219/200000)⟩, ⟨35, true, (134459/250000)⟩, ⟨24, true, (40659/100000)⟩, ⟨679, true, (26711/250000)⟩, ⟨146, true, (43331/250000)⟩, ⟨67, true, (29121/250000)⟩, ⟨47, true, (152887/1000000)⟩, ⟨56, true, (24327/125000)⟩, ⟨147, true, (38837/250000)⟩, ⟨149, true, (25231/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 34, 35, 37, 39, 40, 41, 42, 44, 47, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 38, [12, 23], ⟨249, true, (179503/250000)⟩⟩, ⟨.polynomial 39, [13, 47], ⟨134, true, (88021/125000)⟩⟩, ⟨.polynomial 40, [17, 48], ⟨135, true, (147223/200000)⟩⟩, ⟨.polynomial 42, [29, 8, 31], ⟨14, true, (27479/62500)⟩⟩, ⟨.polynomial 54, [66, 9, 5], ⟨15, true, (388991/1000000)⟩⟩, ⟨.polynomial 43, [10, 30, 51], ⟨16, true, (340913/1000000)⟩⟩, ⟨.polynomial 44, [9, 63, 59], ⟨235, true, (21307/62500)⟩⟩, ⟨.polynomial 45, [41, 63, 14], ⟨247, false, (576427/1000000)⟩⟩]
def state55 : List Endpoint := [⟨247, false, (576427/1000000)⟩, ⟨235, true, (21307/62500)⟩, ⟨16, true, (340913/1000000)⟩, ⟨15, true, (388991/1000000)⟩, ⟨14, true, (27479/62500)⟩, ⟨135, true, (147223/200000)⟩, ⟨134, true, (88021/125000)⟩, ⟨249, true, (179503/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 46, [20, 10, 52], ⟨478, true, (81363/250000)⟩⟩, ⟨.polynomial 8, [74, 6, 27, 2, 50], ⟨123, true, (45849/200000)⟩⟩, ⟨.polynomial 47, [3, 30, 0, 63, 40], ⟨236, true, (155047/1000000)⟩⟩, ⟨.polynomial 10, [66, 31, 9, 64, 41], ⟨346, true, (61037/500000)⟩⟩, ⟨.polynomial 55, [34, 63, 8, 71, 47], ⟨45, true, (197243/1000000)⟩⟩, ⟨.polynomial 62, [49, 30, 46, 29, 10], ⟨245, false, (301883/500000)⟩⟩, ⟨.polynomial 12, [78, 43, 75, 14, 54], ⟨129, true, (19887/200000)⟩⟩, ⟨.polynomial 14, [12, 61, 67, 19, 29], ⟨157, true, (32919/200000)⟩⟩]
def state56 : List Endpoint := [⟨157, true, (32919/200000)⟩, ⟨129, true, (19887/200000)⟩, ⟨245, false, (301883/500000)⟩, ⟨45, true, (197243/1000000)⟩, ⟨346, true, (61037/500000)⟩, ⟨236, true, (155047/1000000)⟩, ⟨123, true, (45849/200000)⟩, ⟨478, true, (81363/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [27, 61, 72, 44, 25], ⟨127, true, (119361/1000000)⟩⟩, ⟨.polynomial 16, [16, 64, 2, 65, 49], ⟨149, true, (100961/1000000)⟩⟩, ⟨.polynomial 18, [38, 80, 64, 39, 70, 45, 57], ⟨367, true, (15057/100000)⟩⟩, ⟨.polynomial 65, [37, 77, 39, 41, 13, 38, 54], ⟨36, true, (251369/1000000)⟩⟩, ⟨.polynomial 21, [44, 76, 66, 19, 32, 5, 30], ⟨147, true, (155543/1000000)⟩⟩, ⟨.polynomial 48, [43, 41, 79, 39, 84, 11, 52], ⟨26, true, (221463/1000000)⟩⟩, ⟨.polynomial 49, [9, 42, 72, 40, 85, 19, 53], ⟨56, true, (194969/1000000)⟩⟩, ⟨.polynomial 50, [10, 75, 31, 41, 85, 21, 53], ⟨47, true, (153091/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (153091/1000000)⟩, ⟨56, true, (194969/1000000)⟩, ⟨26, true, (221463/1000000)⟩, ⟨147, true, (155543/1000000)⟩, ⟨36, true, (251369/1000000)⟩, ⟨367, true, (15057/100000)⟩, ⟨149, true, (100961/1000000)⟩, ⟨127, true, (119361/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 56, [1, 76, 39, 42, 86, 44, 54], ⟨67, true, (2919/25000)⟩⟩, ⟨.polynomial 57, [22, 88, 20, 13, 43, 75, 66], ⟨146, true, (21689/125000)⟩⟩, ⟨.polynomial 23, [48, 10, 26, 88, 90, 34, 66], ⟨257, true, (3837/20000)⟩⟩, ⟨.polynomial 25, [9, 40, 12, 39, 26, 73, 62], ⟨679, true, (106979/1000000)⟩⟩, ⟨.polynomial 51, [50, 73, 24, 84, 92, 35, 63], ⟨79, true, (55881/500000)⟩⟩, ⟨.polynomial 27, [7, 92, 87], ⟨24, true, (407463/1000000)⟩⟩, ⟨.polynomial 66, [10, 7, 83], ⟨35, true, (269669/500000)⟩⟩, ⟨.polynomial 29, [93, 36, 15], ⟨15, true, (12157/31250)⟩⟩]
def state58 : List Endpoint := [⟨15, true, (12157/31250)⟩, ⟨35, true, (269669/500000)⟩, ⟨24, true, (407463/1000000)⟩, ⟨79, true, (55881/500000)⟩, ⟨679, true, (106979/1000000)⟩, ⟨257, true, (3837/20000)⟩, ⟨146, true, (21689/125000)⟩, ⟨67, true, (2919/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 52, [94, 3, 38], ⟨59, true, (23019/62500)⟩⟩, ⟨.polynomial 58, [38, 8, 79], ⟨16, true, (341189/1000000)⟩⟩, ⟨.polynomial 30, [23, 91, 87], ⟨235, true, (341047/1000000)⟩⟩, ⟨.polynomial 53, [70, 93, 9], ⟨126, false, (609983/1000000)⟩⟩, ⟨.polynomial 31, [9, 92, 42], ⟨259, true, (56049/125000)⟩⟩, ⟨.polynomial 32, [20, 50, 83], ⟨126, true, (376969/1000000)⟩⟩, ⟨.polynomial 59, [69, 90, 17], ⟨347, false, (39247/62500)⟩⟩, ⟨.polynomial 33, [27, 20, 51], ⟨347, true, (188481/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (188481/500000)⟩, ⟨347, false, (39247/62500)⟩, ⟨126, true, (376969/1000000)⟩, ⟨259, true, (56049/125000)⟩, ⟨126, false, (609983/1000000)⟩, ⟨235, true, (341047/1000000)⟩, ⟨16, true, (341189/1000000)⟩, ⟨59, true, (23019/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨347, true, (188481/500000)⟩, ⟨347, false, (39247/62500)⟩, ⟨126, true, (376969/1000000)⟩, ⟨259, true, (56049/125000)⟩, ⟨126, false, (609983/1000000)⟩, ⟨235, true, (341047/1000000)⟩, ⟨16, true, (341189/1000000)⟩, ⟨59, true, (23019/62500)⟩, ⟨15, true, (12157/31250)⟩, ⟨35, true, (269669/500000)⟩, ⟨24, true, (407463/1000000)⟩, ⟨79, true, (55881/500000)⟩, ⟨679, true, (106979/1000000)⟩, ⟨146, true, (21689/125000)⟩, ⟨67, true, (2919/25000)⟩, ⟨47, true, (153091/1000000)⟩, ⟨56, true, (194969/1000000)⟩, ⟨26, true, (221463/1000000)⟩, ⟨147, true, (155543/1000000)⟩, ⟨36, true, (251369/1000000)⟩, ⟨367, true, (15057/100000)⟩, ⟨149, true, (100961/1000000)⟩, ⟨127, true, (119361/1000000)⟩, ⟨157, true, (32919/200000)⟩, ⟨129, true, (19887/200000)⟩, ⟨245, false, (301883/500000)⟩, ⟨346, true, (61037/500000)⟩, ⟨123, true, (45849/200000)⟩, ⟨478, true, (81363/250000)⟩, ⟨247, false, (576427/1000000)⟩, ⟨135, true, (147223/200000)⟩, ⟨134, true, (88021/125000)⟩, ⟨249, true, (179503/250000)⟩, ⟨17, true, (131429/1000000)⟩, ⟨579, true, (81771/500000)⟩, ⟨479, true, (51767/250000)⟩, ⟨457, true, (129579/1000000)⟩, ⟨567, true, (27253/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 37, 38, 39, 45, 46, 47, 48, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 34, [61, 20, 37], ⟨357, true, (75967/200000)⟩⟩, ⟨.polynomial 35, [61, 21, 55], ⟨136, true, (33657/100000)⟩⟩, ⟨.polynomial 64, [7, 27], ⟨234, true, (139763/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (12157/31250)⟩⟩, ⟨.polynomial 60, [35], ⟨145, false, (36979/125000)⟩⟩, ⟨.polynomial 61, [35], ⟨345, false, (52777/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 72, 77, 23, 13, 9, 62], ⟨569, true, (89003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 33, 78, 26, 77, 6, 43], ⟨567, true, (136409/1000000)⟩⟩]
def state60 : List Endpoint := [⟨567, true, (136409/1000000)⟩, ⟨569, true, (89003/500000)⟩, ⟨345, false, (52777/200000)⟩, ⟨145, false, (36979/125000)⟩, ⟨13, true, (12157/31250)⟩, ⟨234, true, (139763/1000000)⟩, ⟨136, true, (33657/100000)⟩, ⟨357, true, (75967/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 69, 24, 27, 4, 46], ⟨136, false, (34203/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 32, 42, 79, 26, 74, 11], ⟨267, true, (165051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 33, 43, 80, 81, 68, 23], ⟨467, true, (20869/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 45, 22, 81, 21, 78, 43], ⟨247, true, (186347/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [55, 25, 14, 78, 54, 36], ⟨269, false, (74929/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [42, 2, 3, 79, 45, 48], ⟨469, true, (81691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [56, 49, 78, 2, 56], ⟨479, false, (410801/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [19, 69, 5, 37, 82, 74, 73], ⟨457, true, (32403/250000)⟩⟩]
def state61 : List Endpoint := [⟨457, true, (32403/250000)⟩, ⟨479, false, (410801/1000000)⟩, ⟨469, true, (81691/500000)⟩, ⟨269, false, (74929/125000)⟩, ⟨247, true, (186347/500000)⟩, ⟨467, true, (20869/200000)⟩, ⟨267, true, (165051/1000000)⟩, ⟨136, false, (34203/62500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [20, 70, 6, 38, 48, 37, 2], ⟨479, true, (207253/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 71, 7, 39, 20, 72, 10], ⟨579, true, (81909/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 30, 82, 8, 90, 24, 87], ⟨17, true, (26301/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [58, 37, 79, 19, 82, 57], ⟨357, false, (614847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [21, 9, 40, 46, 50, 79, 43], ⟨156, true, (233289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [59, 0, 19, 82, 26, 48], ⟨236, true, (38821/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 14, 42, 83, 84, 79, 50], ⟨468, true, (801/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 77, 43, 83, 53, 2], ⟨157, true, (164741/1000000)⟩⟩]
def state62 : List Endpoint := [⟨157, true, (164741/1000000)⟩, ⟨468, true, (801/6250)⟩, ⟨236, true, (38821/250000)⟩, ⟨156, true, (233289/1000000)⟩, ⟨357, false, (614847/1000000)⟩, ⟨17, true, (26301/200000)⟩, ⟨579, true, (81909/500000)⟩, ⟨479, true, (207253/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨157, true, (164741/1000000)⟩, ⟨468, true, (801/6250)⟩, ⟨236, true, (38821/250000)⟩, ⟨156, true, (233289/1000000)⟩, ⟨17, true, (26301/200000)⟩, ⟨579, true, (81909/500000)⟩, ⟨479, true, (207253/1000000)⟩, ⟨457, true, (32403/250000)⟩, ⟨479, false, (410801/1000000)⟩, ⟨269, false, (74929/125000)⟩, ⟨247, true, (186347/500000)⟩, ⟨467, true, (20869/200000)⟩, ⟨267, true, (165051/1000000)⟩, ⟨136, false, (34203/62500)⟩, ⟨567, true, (136409/1000000)⟩, ⟨345, false, (52777/200000)⟩, ⟨145, false, (36979/125000)⟩, ⟨13, true, (12157/31250)⟩, ⟨234, true, (139763/1000000)⟩, ⟨136, true, (33657/100000)⟩, ⟨35, true, (269669/500000)⟩, ⟨24, true, (407463/1000000)⟩, ⟨679, true, (106979/1000000)⟩, ⟨146, true, (21689/125000)⟩, ⟨67, true, (2919/25000)⟩, ⟨47, true, (153091/1000000)⟩, ⟨56, true, (194969/1000000)⟩, ⟨147, true, (155543/1000000)⟩, ⟨149, true, (100961/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 33, 34, 36, 37, 38, 39, 40, 42, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 37, [11, 45], ⟨124, true, (140839/200000)⟩⟩, ⟨.polynomial 38, [12, 23], ⟨249, true, (359087/500000)⟩⟩, ⟨.polynomial 39, [13, 47], ⟨134, true, (140839/200000)⟩⟩, ⟨.polynomial 40, [17, 48], ⟨135, true, (736259/1000000)⟩⟩, ⟨.polynomial 42, [29, 8, 31], ⟨14, true, (440139/1000000)⟩⟩, ⟨.polynomial 54, [66, 9, 5], ⟨15, true, (194623/500000)⟩⟩, ⟨.polynomial 43, [10, 30, 51], ⟨16, true, (68253/200000)⟩⟩, ⟨.polynomial 44, [9, 63, 59], ⟨235, true, (85321/250000)⟩⟩]
def state63 : List Endpoint := [⟨235, true, (85321/250000)⟩, ⟨16, true, (68253/200000)⟩, ⟨15, true, (194623/500000)⟩, ⟨14, true, (440139/1000000)⟩, ⟨135, true, (736259/1000000)⟩, ⟨134, true, (140839/200000)⟩, ⟨249, true, (359087/500000)⟩, ⟨124, true, (140839/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 45, [41, 63, 14], ⟨247, false, (288121/500000)⟩⟩, ⟨.polynomial 46, [20, 10, 52], ⟨478, true, (65101/200000)⟩⟩, ⟨.polynomial 8, [74, 6, 27, 2, 50], ⟨123, true, (57399/250000)⟩⟩, ⟨.polynomial 67, [0, 64, 70, 8, 47], ⟨138, true, (131581/1000000)⟩⟩, ⟨.polynomial 47, [4, 31, 1, 64, 41], ⟨236, true, (38853/250000)⟩⟩, ⟨.polynomial 10, [67, 32, 10, 65, 42], ⟨346, true, (3817/31250)⟩⟩, ⟨.polynomial 55, [35, 64, 9, 72, 48], ⟨45, true, (197517/1000000)⟩⟩, ⟨.polynomial 62, [50, 31, 47, 30, 11], ⟨245, false, (603381/1000000)⟩⟩]
def state64 : List Endpoint := [⟨245, false, (603381/1000000)⟩, ⟨45, true, (197517/1000000)⟩, ⟨346, true, (3817/31250)⟩, ⟨236, true, (38853/250000)⟩, ⟨138, true, (131581/1000000)⟩, ⟨123, true, (57399/250000)⟩, ⟨478, true, (65101/200000)⟩, ⟨247, false, (288121/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 12, [79, 44, 76, 15, 55], ⟨129, true, (99443/1000000)⟩⟩, ⟨.polynomial 14, [13, 62, 68, 20, 30], ⟨157, true, (82383/500000)⟩⟩, ⟨.polynomial 63, [28, 62, 73, 45, 26], ⟨127, true, (23917/200000)⟩⟩, ⟨.polynomial 16, [17, 65, 2, 66, 50], ⟨149, true, (50491/500000)⟩⟩, ⟨.polynomial 18, [39, 81, 65, 40, 71, 46, 58], ⟨367, true, (75449/500000)⟩⟩, ⟨.polynomial 65, [38, 78, 40, 42, 14, 39, 55], ⟨36, true, (126079/500000)⟩⟩, ⟨.polynomial 21, [45, 77, 67, 20, 33, 5, 31], ⟨147, true, (38913/250000)⟩⟩, ⟨.polynomial 48, [44, 42, 80, 40, 85, 12, 53], ⟨26, true, (111051/500000)⟩⟩]
def state65 : List Endpoint := [⟨26, true, (111051/500000)⟩, ⟨147, true, (38913/250000)⟩, ⟨36, true, (126079/500000)⟩, ⟨367, true, (75449/500000)⟩, ⟨149, true, (50491/500000)⟩, ⟨127, true, (23917/200000)⟩, ⟨157, true, (82383/500000)⟩, ⟨129, true, (99443/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [9, 43, 73, 41, 86, 20, 54], ⟨56, true, (195243/1000000)⟩⟩, ⟨.polynomial 50, [10, 76, 32, 42, 86, 22, 54], ⟨47, true, (76601/500000)⟩⟩, ⟨.polynomial 56, [1, 77, 40, 43, 87, 45, 55], ⟨67, true, (116971/1000000)⟩⟩, ⟨.polynomial 57, [23, 89, 21, 13, 44, 76, 67], ⟨146, true, (173641/1000000)⟩⟩, ⟨.polynomial 23, [49, 10, 27, 89, 91, 35, 67], ⟨257, true, (192141/1000000)⟩⟩, ⟨.polynomial 25, [9, 41, 12, 40, 27, 74, 63], ⟨679, true, (21411/200000)⟩⟩, ⟨.polynomial 51, [51, 74, 25, 85, 93, 36, 64], ⟨79, true, (27981/250000)⟩⟩, ⟨.polynomial 27, [7, 93, 88], ⟨24, true, (204051/500000)⟩⟩]
def state66 : List Endpoint := [⟨24, true, (204051/500000)⟩, ⟨79, true, (27981/250000)⟩, ⟨679, true, (21411/200000)⟩, ⟨257, true, (192141/1000000)⟩, ⟨146, true, (173641/1000000)⟩, ⟨67, true, (116971/1000000)⟩, ⟨47, true, (76601/500000)⟩, ⟨56, true, (195243/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [10, 7, 84], ⟨35, true, (540401/1000000)⟩⟩, ⟨.polynomial 29, [94, 37, 15], ⟨15, true, (389271/1000000)⟩⟩, ⟨.polynomial 52, [95, 3, 39], ⟨59, true, (184371/500000)⟩⟩, ⟨.polynomial 58, [39, 8, 80], ⟨16, true, (85369/250000)⟩⟩, ⟨.polynomial 30, [23, 92, 88], ⟨235, true, (85353/250000)⟩⟩, ⟨.polynomial 53, [71, 94, 9], ⟨126, false, (304927/500000)⟩⟩, ⟨.polynomial 31, [9, 93, 43], ⟨259, true, (448959/1000000)⟩⟩, ⟨.polynomial 32, [20, 51, 84], ⟨126, true, (94409/250000)⟩⟩]
def state67 : List Endpoint := [⟨126, true, (94409/250000)⟩, ⟨259, true, (448959/1000000)⟩, ⟨126, false, (304927/500000)⟩, ⟨235, true, (85353/250000)⟩, ⟨16, true, (85369/250000)⟩, ⟨59, true, (184371/500000)⟩, ⟨15, true, (389271/1000000)⟩, ⟨35, true, (540401/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨126, true, (94409/250000)⟩, ⟨259, true, (448959/1000000)⟩, ⟨126, false, (304927/500000)⟩, ⟨235, true, (85353/250000)⟩, ⟨16, true, (85369/250000)⟩, ⟨59, true, (184371/500000)⟩, ⟨15, true, (389271/1000000)⟩, ⟨35, true, (540401/1000000)⟩, ⟨24, true, (204051/500000)⟩, ⟨79, true, (27981/250000)⟩, ⟨679, true, (21411/200000)⟩, ⟨146, true, (173641/1000000)⟩, ⟨67, true, (116971/1000000)⟩, ⟨47, true, (76601/500000)⟩, ⟨56, true, (195243/1000000)⟩, ⟨26, true, (111051/500000)⟩, ⟨147, true, (38913/250000)⟩, ⟨36, true, (126079/500000)⟩, ⟨367, true, (75449/500000)⟩, ⟨149, true, (50491/500000)⟩, ⟨127, true, (23917/200000)⟩, ⟨157, true, (82383/500000)⟩, ⟨129, true, (99443/1000000)⟩, ⟨245, false, (603381/1000000)⟩, ⟨346, true, (3817/31250)⟩, ⟨138, true, (131581/1000000)⟩, ⟨123, true, (57399/250000)⟩, ⟨478, true, (65101/200000)⟩, ⟨247, false, (288121/500000)⟩, ⟨135, true, (736259/1000000)⟩, ⟨134, true, (140839/200000)⟩, ⟨249, true, (359087/500000)⟩, ⟨17, true, (26301/200000)⟩, ⟨579, true, (81909/500000)⟩, ⟨479, true, (207253/1000000)⟩, ⟨457, true, (32403/250000)⟩, ⟨467, true, (20869/200000)⟩, ⟨567, true, (136409/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 36, 37, 38, 44, 45, 46, 47, 51, 54, 69, 70, 71, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 59, [39, 57, 16], ⟨347, false, (627843/1000000)⟩⟩, ⟨.polynomial 33, [25, 19, 37], ⟨347, true, (377387/1000000)⟩⟩, ⟨.polynomial 34, [60, 20, 39], ⟨357, true, (380307/1000000)⟩⟩, ⟨.polynomial 35, [60, 21, 54], ⟨136, true, (168449/500000)⟩⟩, ⟨.polynomial 64, [7, 27], ⟨234, true, (140041/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (389271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [54, 69, 74, 21, 11, 7, 59], ⟨569, true, (89071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 31, 75, 24, 74, 4, 42], ⟨567, true, (136507/1000000)⟩⟩]
def state68 : List Endpoint := [⟨567, true, (136507/1000000)⟩, ⟨569, true, (89071/500000)⟩, ⟨13, true, (389271/1000000)⟩, ⟨234, true, (140041/1000000)⟩, ⟨136, true, (168449/500000)⟩, ⟨357, true, (380307/1000000)⟩, ⟨347, true, (377387/1000000)⟩, ⟨347, false, (627843/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [54, 66, 22, 25, 2, 46], ⟨136, false, (136737/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 30, 41, 76, 24, 71, 9], ⟨267, true, (82669/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 31, 42, 77, 78, 65, 21], ⟨467, true, (104363/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 44, 20, 78, 19, 75, 42], ⟨247, true, (372929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [54, 23, 12, 75, 53, 34], ⟨269, false, (299651/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 24, 13, 76, 78, 72, 38], ⟨368, true, (97093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [42, 3, 4, 77, 45, 48], ⟨469, true, (40879/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [56, 49, 76, 3, 56], ⟨479, false, (205283/500000)⟩⟩]
def state69 : List Endpoint := [⟨479, false, (205283/500000)⟩, ⟨469, true, (40879/250000)⟩, ⟨368, true, (97093/1000000)⟩, ⟨269, false, (299651/500000)⟩, ⟨247, true, (372929/1000000)⟩, ⟨467, true, (104363/1000000)⟩, ⟨267, true, (82669/500000)⟩, ⟨136, false, (136737/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [18, 67, 6, 36, 80, 72, 71], ⟨457, true, (64817/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 68, 7, 37, 48, 36, 2], ⟨479, true, (207363/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 69, 8, 38, 19, 70, 11], ⟨579, true, (163977/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 29, 80, 9, 88, 23, 85], ⟨17, true, (65779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [59, 36, 77, 18, 80, 58], ⟨357, false, (307369/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [20, 10, 39, 45, 50, 77, 42], ⟨156, true, (233387/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [60, 0, 18, 80, 25, 48], ⟨236, true, (155589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [61, 1, 19, 81, 83, 53], ⟨346, true, (12219/100000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (12219/100000)⟩, ⟨236, true, (155589/1000000)⟩, ⟨156, true, (233387/1000000)⟩, ⟨357, false, (307369/500000)⟩, ⟨17, true, (65779/500000)⟩, ⟨579, true, (163977/1000000)⟩, ⟨479, true, (207363/1000000)⟩, ⟨457, true, (64817/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨346, true, (12219/100000)⟩, ⟨236, true, (155589/1000000)⟩, ⟨156, true, (233387/1000000)⟩, ⟨357, false, (307369/500000)⟩, ⟨17, true, (65779/500000)⟩, ⟨579, true, (163977/1000000)⟩, ⟨479, true, (207363/1000000)⟩, ⟨457, true, (64817/500000)⟩, ⟨479, false, (205283/500000)⟩, ⟨368, true, (97093/1000000)⟩, ⟨269, false, (299651/500000)⟩, ⟨247, true, (372929/1000000)⟩, ⟨467, true, (104363/1000000)⟩, ⟨267, true, (82669/500000)⟩, ⟨136, false, (136737/250000)⟩, ⟨567, true, (136507/1000000)⟩, ⟨13, true, (389271/1000000)⟩, ⟨234, true, (140041/1000000)⟩, ⟨136, true, (168449/500000)⟩, ⟨347, false, (627843/1000000)⟩, ⟨35, true, (540401/1000000)⟩, ⟨24, true, (204051/500000)⟩, ⟨679, true, (21411/200000)⟩, ⟨146, true, (173641/1000000)⟩, ⟨67, true, (116971/1000000)⟩, ⟨47, true, (76601/500000)⟩, ⟨56, true, (195243/1000000)⟩, ⟨147, true, (38913/250000)⟩, ⟨36, true, (126079/500000)⟩, ⟨367, true, (75449/500000)⟩, ⟨149, true, (50491/500000)⟩, ⟨478, true, (65101/200000)⟩, ⟨135, true, (736259/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 51, 53, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 15, 29, 51, 52, 47, 31], ⟨468, true, (64087/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 45, 30, 51, 33, 3], ⟨157, true, (164873/1000000)⟩⟩, ⟨.polynomial 37, [14, 46], ⟨124, true, (704213/1000000)⟩⟩, ⟨.polynomial 38, [15, 25], ⟨249, true, (179567/250000)⟩⟩, ⟨.polynomial 39, [16, 48], ⟨134, true, (704213/1000000)⟩⟩, ⟨.polynomial 40, [20, 49], ⟨135, true, (736357/1000000)⟩⟩, ⟨.polynomial 68, [34, 66, 6], ⟨34, true, (116837/250000)⟩⟩, ⟨.polynomial 42, [32, 11, 34], ⟨14, true, (110103/250000)⟩⟩]
def state71 : List Endpoint := [⟨14, true, (110103/250000)⟩, ⟨34, true, (116837/250000)⟩, ⟨135, true, (736357/1000000)⟩, ⟨134, true, (704213/1000000)⟩, ⟨249, true, (179567/250000)⟩, ⟨124, true, (704213/1000000)⟩, ⟨157, true, (164873/1000000)⟩, ⟨468, true, (64087/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 54, [67, 12, 6], ⟨15, true, (389431/1000000)⟩⟩, ⟨.polynomial 43, [13, 33, 53], ⟨16, true, (341529/1000000)⟩⟩, ⟨.polynomial 44, [11, 65, 61], ⟨235, true, (341589/1000000)⟩⟩, ⟨.polynomial 46, [23, 10, 53], ⟨478, true, (325537/1000000)⟩⟩, ⟨.polynomial 8, [74, 6, 28, 1, 52], ⟨123, true, (114919/500000)⟩⟩, ⟨.polynomial 47, [2, 31, 0, 64, 46], ⟨236, true, (155683/1000000)⟩⟩, ⟨.polynomial 10, [67, 32, 9, 65, 47], ⟨346, true, (7637/62500)⟩⟩, ⟨.polynomial 55, [36, 64, 7, 72, 52], ⟨45, true, (98847/500000)⟩⟩]
def state72 : List Endpoint := [⟨45, true, (98847/500000)⟩, ⟨346, true, (7637/62500)⟩, ⟨236, true, (155683/1000000)⟩, ⟨123, true, (114919/500000)⟩, ⟨478, true, (325537/1000000)⟩, ⟨235, true, (341589/1000000)⟩, ⟨16, true, (341529/1000000)⟩, ⟨15, true, (389431/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 12, [77, 46, 74, 13, 55], ⟨129, true, (99447/1000000)⟩⟩, ⟨.polynomial 14, [11, 61, 67, 19, 31], ⟨157, true, (164889/1000000)⟩⟩, ⟨.polynomial 63, [29, 61, 72, 45, 26], ⟨127, true, (29933/250000)⟩⟩, ⟨.polynomial 16, [15, 64, 2, 65, 54], ⟨149, true, (50497/500000)⟩⟩, ⟨.polynomial 18, [38, 79, 64, 40, 70, 46, 58], ⟨367, true, (151133/1000000)⟩⟩, ⟨.polynomial 65, [37, 77, 39, 42, 11, 38, 58], ⟨36, true, (252733/1000000)⟩⟩, ⟨.polynomial 69, [38, 33, 72, 43, 26, 39, 59], ⟨37, true, (229947/1000000)⟩⟩, ⟨.polynomial 21, [46, 77, 67, 19, 35, 6, 33], ⟨147, true, (38931/250000)⟩⟩]
def state73 : List Endpoint := [⟨147, true, (38931/250000)⟩, ⟨37, true, (229947/1000000)⟩, ⟨36, true, (252733/1000000)⟩, ⟨367, true, (151133/1000000)⟩, ⟨149, true, (50497/500000)⟩, ⟨127, true, (29933/250000)⟩, ⟨157, true, (164889/1000000)⟩, ⟨129, true, (99447/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 48, [45, 42, 80, 40, 84, 11, 58], ⟨26, true, (27819/125000)⟩⟩, ⟨.polynomial 49, [9, 43, 73, 41, 85, 19, 59], ⟨56, true, (195421/1000000)⟩⟩, ⟨.polynomial 50, [10, 76, 33, 42, 85, 21, 59], ⟨47, true, (153269/1000000)⟩⟩, ⟨.polynomial 56, [1, 77, 42, 43, 86, 45, 60], ⟨67, true, (117107/1000000)⟩⟩, ⟨.polynomial 57, [22, 88, 19, 13, 44, 76, 68], ⟨146, true, (43431/250000)⟩⟩, ⟨.polynomial 23, [50, 11, 26, 88, 90, 36, 68], ⟨257, true, (6011/31250)⟩⟩, ⟨.polynomial 25, [10, 43, 13, 42, 26, 74, 67], ⟨679, true, (107103/1000000)⟩⟩, ⟨.polynomial 70, [24, 73, 4, 40, 8, 30, 50], ⟨68, true, (4371/31250)⟩⟩]
def state74 : List Endpoint := [⟨68, true, (4371/31250)⟩, ⟨679, true, (107103/1000000)⟩, ⟨257, true, (6011/31250)⟩, ⟨146, true, (43431/250000)⟩, ⟨67, true, (117107/1000000)⟩, ⟨47, true, (153269/1000000)⟩, ⟨56, true, (195421/1000000)⟩, ⟨26, true, (27819/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨68, true, (4371/31250)⟩, ⟨679, true, (107103/1000000)⟩, ⟨257, true, (6011/31250)⟩, ⟨146, true, (43431/250000)⟩, ⟨67, true, (117107/1000000)⟩, ⟨26, true, (27819/125000)⟩, ⟨147, true, (38931/250000)⟩, ⟨36, true, (252733/1000000)⟩, ⟨367, true, (151133/1000000)⟩, ⟨127, true, (29933/250000)⟩, ⟨157, true, (164889/1000000)⟩, ⟨129, true, (99447/1000000)⟩, ⟨346, true, (7637/62500)⟩, ⟨236, true, (155683/1000000)⟩, ⟨123, true, (114919/500000)⟩, ⟨478, true, (325537/1000000)⟩, ⟨14, true, (110103/250000)⟩, ⟨135, true, (736357/1000000)⟩, ⟨134, true, (704213/1000000)⟩, ⟨249, true, (179567/250000)⟩, ⟨468, true, (64087/500000)⟩, ⟨17, true, (65779/500000)⟩, ⟨579, true, (163977/1000000)⟩, ⟨479, true, (207363/1000000)⟩, ⟨457, true, (64817/500000)⟩, ⟨467, true, (104363/1000000)⟩, ⟨267, true, (82669/500000)⟩, ⟨567, true, (136507/1000000)⟩, ⟨24, true, (204051/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 24, 26, 27, 28, 31, 36, 37, 38, 39, 44, 45, 47, 53, 65, 66, 68, 69, 70, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 51, [28, 35, 16, 45, 51, 23, 32], ⟨79, true, (112033/1000000)⟩⟩, ⟨.polynomial 71, [51, 1, 21], ⟨48, true, (180523/500000)⟩⟩, ⟨.polynomial 29, [51, 23, 12], ⟨15, true, (389447/1000000)⟩⟩, ⟨.polynomial 52, [52, 2, 25], ⟨59, true, (36901/100000)⟩⟩, ⟨.polynomial 58, [25, 8, 40], ⟨16, true, (68333/200000)⟩⟩, ⟨.polynomial 30, [18, 51, 47], ⟨235, true, (341683/1000000)⟩⟩, ⟨.polynomial 31, [8, 51, 28], ⟨259, true, (449329/1000000)⟩⟩, ⟨.polynomial 32, [16, 33, 43], ⟨126, true, (37807/100000)⟩⟩]
def state75 : List Endpoint := [⟨126, true, (37807/100000)⟩, ⟨259, true, (449329/1000000)⟩, ⟨235, true, (341683/1000000)⟩, ⟨16, true, (68333/200000)⟩, ⟨59, true, (36901/100000)⟩, ⟨15, true, (389447/1000000)⟩, ⟨48, true, (180523/500000)⟩, ⟨79, true, (112033/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [34, 53, 9], ⟨269, true, (365441/1000000)⟩⟩, ⟨.polynomial 59, [39, 50, 15], ⟨347, false, (627771/1000000)⟩⟩, ⟨.polynomial 33, [22, 18, 35], ⟨347, true, (47211/125000)⟩⟩, ⟨.polynomial 34, [53, 19, 38], ⟨357, true, (2379/6250)⟩⟩, ⟨.polynomial 35, [53, 20, 48], ⟨136, true, (337133/1000000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (389447/1000000)⟩⟩, ⟨.polynomial 60, [32], ⟨145, false, (295787/1000000)⟩⟩, ⟨.polynomial 61, [32], ⟨345, false, (263643/1000000)⟩⟩]
def state76 : List Endpoint := [⟨345, false, (263643/1000000)⟩, ⟨145, false, (295787/1000000)⟩, ⟨13, true, (389447/1000000)⟩, ⟨136, true, (337133/1000000)⟩, ⟨357, true, (2379/6250)⟩, ⟨347, true, (47211/125000)⟩, ⟨347, false, (627771/1000000)⟩, ⟨269, true, (365441/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 28, 66, 23, 65, 4, 40], ⟨567, true, (136577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 27, 38, 66, 22, 63, 9], ⟨267, true, (5173/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 28, 39, 67, 68, 57, 21], ⟨467, true, (52187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [51, 22, 11, 66, 50, 30], ⟨269, false, (599219/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 21, 65, 2, 71, 15, 68], ⟨17, true, (131593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [51, 27, 62, 10, 65, 50], ⟨357, false, (307333/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [12, 3, 30, 34, 39, 62, 32], ⟨156, true, (116727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 0, 10, 65, 17, 37], ⟨236, true, (155811/1000000)⟩⟩]
def state77 : List Endpoint := [⟨236, true, (155811/1000000)⟩, ⟨156, true, (116727/500000)⟩, ⟨357, false, (307333/500000)⟩, ⟨17, true, (131593/1000000)⟩, ⟨269, false, (599219/1000000)⟩, ⟨467, true, (52187/500000)⟩, ⟨267, true, (5173/31250)⟩, ⟨567, true, (136577/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨236, true, (155811/1000000)⟩, ⟨357, false, (307333/500000)⟩, ⟨17, true, (131593/1000000)⟩, ⟨467, true, (52187/500000)⟩, ⟨567, true, (136577/1000000)⟩, ⟨345, false, (263643/1000000)⟩, ⟨145, false, (295787/1000000)⟩, ⟨13, true, (389447/1000000)⟩, ⟨136, true, (337133/1000000)⟩, ⟨269, true, (365441/1000000)⟩, ⟨126, true, (37807/100000)⟩, ⟨259, true, (449329/1000000)⟩, ⟨235, true, (341683/1000000)⟩, ⟨16, true, (68333/200000)⟩, ⟨59, true, (36901/100000)⟩, ⟨48, true, (180523/500000)⟩, ⟨68, true, (4371/31250)⟩, ⟨146, true, (43431/250000)⟩, ⟨147, true, (38931/250000)⟩, ⟨36, true, (252733/1000000)⟩, ⟨367, true, (151133/1000000)⟩, ⟨478, true, (325537/1000000)⟩, ⟨135, true, (736357/1000000)⟩, ⟨134, true, (704213/1000000)⟩, ⟨249, true, (179567/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 2, 3, 5, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22, 24, 27, 30, 31, 32, 39, 41, 42, 43, 60, 61, 62, 66, 67, 69, 73, 74] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 4, 20, 28, 29, 27, 21], ⟨468, true, (128183/1000000)⟩⟩]
def state78 : List Endpoint := [⟨468, true, (128183/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-389447/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-180523/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-36901/100000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-341683/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-179567/250000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-449329/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((-736357/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-704213/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-736357/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-704213/1000000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-155811/1000000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-128183/1000000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-68333/200000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-325537/1000000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-131593/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-52187/500000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-43431/250000),[])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-38931/250000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-4371/31250),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-252733/1000000),[])]
def factor25 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-37807/100000),[])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-365441/1000000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-337133/1000000),[])]
def factor30 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (389447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((389447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (180523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((180523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (36901/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((36901/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (341683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((341683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (179567/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((179567/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (449329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((449329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (263643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((263643/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (704213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((704213/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (736357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((736357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (295787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((295787/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (155811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((155811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (128183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((128183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (68333/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((68333/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (325537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((325537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (131593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((131593/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (52187/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((52187/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (43431/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((43431/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (38931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((38931/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (4371/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((4371/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (252733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((252733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (37807/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((37807/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (365441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((365441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (337133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((337133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((646383/1000000),(220/251)), ((609963/1000000),(220/251)), ((646383/1000000),(220/251)), ((609963/1000000),(220/251)), ((244473/500000),(156699/200000)), ((33369/100000),(10739/15625)), ((43301/200000),(7436/15625)), ((89223/200000),(352757/500000)), ((200079/250000),1), ((31/251),(461001/1000000)), ((31/251),(383319/1000000)), ((3851/5000),1)]

def box0 : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((8508/15625),(220/251)), ((567829/1000000),(220/251)), ((370523/1000000),(220/251)), ((8993/50000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((141323/200000),1), ((31/251),(515449/1000000)), ((31/251),(419049/1000000)), ((384533/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(432171/1000000)⟩, ⟨0,5,true,(567829/1000000)⟩, ⟨1,11,false,(515449/1000000)⟩, ⟨2,4,true,(8508/15625)⟩, ⟨2,12,false,(7117/15625)⟩, ⟨3,1,false,(133703/250000)⟩, ⟨4,12,false,(419049/1000000)⟩, ⟨4,13,true,(384533/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((267687/500000),(220/251)), ((602901/1000000),(220/251)), ((629699/1000000),(220/251)), ((567829/1000000),(220/251)), ((370523/1000000),(103721/125000)), ((206923/1000000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((176737/250000),1), ((31/251),(515449/1000000)), ((31/251),(419049/1000000)), ((384533/500000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(286417/500000)⟩, ⟨6,10,true,(176737/250000)⟩, ⟨7,4,true,(307369/500000)⟩, ⟨8,3,true,(277349/500000)⟩, ⟨9,4,true,(629699/1000000)⟩, ⟨10,3,true,(602901/1000000)⟩, ⟨11,7,true,(206923/1000000)⟩, ⟨12,6,false,(103721/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((267687/500000),(220/251)), ((602901/1000000),(220/251)), ((629699/1000000),(220/251)), ((567829/1000000),(220/251)), ((90749/200000),(103721/125000)), ((263377/1000000),(702771/1000000)), ((174761/1000000),(513769/1000000)), ((88279/250000),(720771/1000000)), ((176737/250000),1), ((31/251),(252543/500000)), ((31/251),(419049/1000000)), ((384533/500000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(90749/200000)⟩, ⟨14,11,false,(252543/500000)⟩, ⟨15,8,true,(174761/1000000)⟩, ⟨16,7,false,(361279/500000)⟩, ⟨17,9,false,(365997/500000)⟩, ⟨18,7,false,(702771/1000000)⟩, ⟨19,9,false,(720771/1000000)⟩, ⟨20,7,true,(263377/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((267687/500000),(220/251)), ((602901/1000000),(220/251)), ((629699/1000000),(220/251)), ((602901/1000000),(220/251)), ((244473/500000),(156699/200000)), ((8493/31250),(702771/1000000)), ((43301/200000),(491161/1000000)), ((404371/1000000),(720771/1000000)), ((176737/250000),1), ((31/251),(252543/500000)), ((31/251),(419049/1000000)), ((384533/500000),1)]
def cutGroup3 : List Cut := [⟨21,8,false,(491161/1000000)⟩, ⟨21,9,true,(404371/1000000)⟩, ⟨22,8,true,(43301/200000)⟩, ⟨23,6,false,(156699/200000)⟩, ⟨24,7,true,(8493/31250)⟩, ⟨25,6,true,(227911/500000)⟩, ⟨26,6,true,(244473/500000)⟩, ⟨27,5,true,(602901/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((629699/1000000),(220/251)), ((609/1000),(220/251)), ((80507/125000),(220/251)), ((602901/1000000),(220/251)), ((244473/500000),(156699/200000)), ((160657/500000),(700247/1000000)), ((43301/200000),(491161/1000000)), ((404371/1000000),(720771/1000000)), ((393991/500000),1), ((31/251),(461001/1000000)), ((31/251),(96487/250000)), ((384533/500000),1)]
def cutGroup4 : List Cut := [⟨28,2,true,(629699/1000000)⟩, ⟨4,12,false,(96487/250000)⟩, ⟨6,10,true,(393991/500000)⟩, ⟨7,4,true,(80507/125000)⟩, ⟨10,3,true,(609/1000)⟩, ⟨29,7,true,(160657/500000)⟩, ⟨14,11,false,(461001/1000000)⟩, ⟨16,7,false,(700247/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(432171/1000000)), ((31/251),(133703/250000)), ((80507/125000),(220/251)), ((609/1000),(220/251)), ((80507/125000),(220/251)), ((609/1000),(220/251)), ((244473/500000),(156699/200000)), ((160657/500000),(10739/15625)), ((43301/200000),(479483/1000000)), ((89223/200000),(709093/1000000)), ((200079/250000),1), ((31/251),(461001/1000000)), ((31/251),(383319/1000000)), ((384533/500000),1)]
def cutGroup5 : List Cut := [⟨17,9,false,(709093/1000000)⟩, ⟨21,8,false,(479483/1000000)⟩, ⟨21,9,true,(89223/200000)⟩, ⟨30,7,false,(10739/15625)⟩, ⟨27,5,true,(609/1000)⟩, ⟨28,2,true,(80507/125000)⟩, ⟨4,12,false,(383319/1000000)⟩, ⟨6,10,true,(200079/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨7,4,true,(646383/1000000)⟩, ⟨10,3,true,(609963/1000000)⟩, ⟨31,13,true,(3851/5000)⟩, ⟨29,7,true,(33369/100000)⟩, ⟨17,9,false,(352757/500000)⟩, ⟨21,8,false,(7436/15625)⟩, ⟨27,5,true,(609963/1000000)⟩, ⟨28,2,true,(646383/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-15686279361633/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-102580346907/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-67483667559/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-258752571/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-867582387157/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((507101924981/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3936225329241/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-468569917/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-197224515981/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-170479/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1661107993413/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-900816543/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((141270611931/1960937500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-137219123959/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨578, false, (8150874617/12600200000)⟩, ⟨136, false, (2213640766287/3921875000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (10448111019/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (139947154828921/251000000000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (7445771943/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨25, false, (42825435637537/62750000000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (111052845171079/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (11238277449/63001000000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11849506123/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (2213640766287/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((2213640766287/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (10448111019/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((10448111019/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (139947154828921/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((139947154828921/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (7445771943/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((7445771943/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51762722551/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51762722551/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (42825435637537/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((42825435637537/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (42029967887537/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((42029967887537/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (111052845171079/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-111052845171079/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11238277449/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11238277449/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (646383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-646383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11849506123/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11849506123/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    signed_clause hs C64.terms (by
      have h := p.upper_area.1
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have h := p.upper_area.2
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 36, 35], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [70, 61, 67, 65, 18], ⟨13, true, (1261/10000)⟩⟩, ⟨.polynomial 2, [70, 45, 68, 49, 9], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [53, 44, 51, 46, 9], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [68, 39, 2, 40, 6], ⟨36, true, (54783/250000)⟩⟩, ⟨.polynomial 5, [45, 40, 44, 41, 7], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [68, 55, 67, 56, 24], ⟨146, true, (67549/500000)⟩⟩, ⟨.polynomial 7, [74, 43, 71, 52, 16], ⟨56, true, (103063/1000000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (103063/1000000)⟩, ⟨146, true, (67549/500000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (54783/250000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (1261/10000)⟩, ⟨156, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 36, 63, 58, 20], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [46, 2, 44, 42, 12], ⟨156, true, (146283/1000000)⟩⟩, ⟨.polynomial 10, [49, 32, 44, 3, 11], ⟨147, true, (136607/1000000)⟩⟩, ⟨.polynomial 11, [48, 33, 45, 1, 12], ⟨157, true, (2769/20000)⟩⟩, ⟨.polynomial 12, [57, 47, 56, 48, 11], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [60, 38, 4, 42, 18], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [7, 83, 49, 82, 8, 80, 17], ⟨26, true, (14391/125000)⟩⟩, ⟨.polynomial 15, [50, 74, 37, 79, 49, 7, 26], ⟨367, true, (144919/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (144919/1000000)⟩, ⟨26, true, (14391/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (2769/20000)⟩, ⟨147, true, (136607/1000000)⟩, ⟨156, true, (146283/1000000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 73, 49, 1, 62, 77, 23], ⟨56, true, (151977/1000000)⟩⟩, ⟨.polynomial 17, [68, 70, 46, 82, 64, 76, 22], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 18, [80, 54, 75, 58, 79, 55, 33], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 19, [87, 7, 69, 78, 85, 50, 31], ⟨257, true, (148499/1000000)⟩⟩, ⟨.polynomial 20, [68, 41, 61, 1, 67, 42, 24], ⟨479, true, (78197/500000)⟩⟩, ⟨.polynomial 21, [85, 43, 57, 77, 4, 55, 34], ⟨157, true, (70141/500000)⟩⟩, ⟨.polynomial 22, [8, 64, 13, 49, 69, 44, 29], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [63, 45, 56, 7, 60, 50, 26], ⟨567, true, (107161/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (107161/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨157, true, (70141/500000)⟩, ⟨479, true, (78197/500000)⟩, ⟨257, true, (148499/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (151977/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 85, 73], ⟨24, true, (37641/125000)⟩⟩, ⟨.polynomial 25, [7, 81, 14], ⟨14, true, (180633/500000)⟩⟩, ⟨.polynomial 26, [8, 79, 5], ⟨49, true, (381053/1000000)⟩⟩, ⟨.polynomial 27, [86, 83, 5], ⟨15, true, (163141/500000)⟩⟩, ⟨.polynomial 28, [15, 73, 64], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [9, 70, 52], ⟨259, true, (334499/1000000)⟩⟩, ⟨.polynomial 30, [26, 72, 52], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 31, [25, 15, 58], ⟨347, true, (350869/1000000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (350869/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (334499/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (163141/500000)⟩, ⟨49, true, (381053/1000000)⟩, ⟨14, true, (180633/500000)⟩, ⟨24, true, (37641/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 16, 8], ⟨357, true, (8627/25000)⟩⟩, ⟨.polynomial 33, [67, 17, 55], ⟨136, true, (330919/1000000)⟩⟩, ⟨.polynomial 34, [5, 42], ⟨234, true, (65713/500000)⟩⟩, ⟨.polynomial 35, [0], ⟨123, true, (65713/500000)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (163141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [55, 86, 98, 22, 103, 44], ⟨126, false, (77523/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [56, 87, 99, 23, 35, 44], ⟨269, false, (309381/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 88, 100, 24, 13, 89], ⟨146, true, (3663/25000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (3663/25000)⟩, ⟨269, false, (309381/500000)⟩, ⟨126, false, (77523/125000)⟩, ⟨13, true, (163141/500000)⟩, ⟨123, true, (65713/500000)⟩, ⟨234, true, (65713/500000)⟩, ⟨136, true, (330919/1000000)⟩, ⟨357, true, (8627/25000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (3663/25000)⟩, ⟨269, false, (309381/500000)⟩, ⟨126, false, (77523/125000)⟩, ⟨13, true, (163141/500000)⟩, ⟨123, true, (65713/500000)⟩, ⟨136, true, (330919/1000000)⟩, ⟨357, true, (8627/25000)⟩, ⟨347, true, (350869/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (334499/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (163141/500000)⟩, ⟨49, true, (381053/1000000)⟩, ⟨24, true, (37641/125000)⟩, ⟨679, true, (47159/500000)⟩, ⟨157, true, (70141/500000)⟩, ⟨479, true, (78197/500000)⟩, ⟨257, true, (148499/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (151977/1000000)⟩, ⟨367, true, (144919/1000000)⟩, ⟨26, true, (14391/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨147, true, (136607/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (54783/250000)⟩, ⟨578, false, (8150874617/12600200000)⟩, ⟨136, false, (2213640766287/3921875000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (139947154828921/251000000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11238277449/63001000000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 31, 34, 35, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 103, 104, 105, 106, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [41, 62, 72, 21, 12, 61], ⟨469, true, (37317/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [42, 63, 73, 22, 71, 10, 49], ⟨569, true, (152357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 27, 74, 28, 13, 57, 54], ⟨156, true, (215957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 28, 75, 29, 74, 9, 53], ⟨567, true, (121533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [43, 58, 23, 30, 42, 40], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [42, 28, 74, 23, 75, 53, 51], ⟨579, true, (15843/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [42, 21, 75, 77, 83, 16, 10], ⟨237, true, (126013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [43, 22, 76, 78, 20, 71, 70], ⟨247, true, (342181/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (342181/1000000)⟩, ⟨237, true, (126013/1000000)⟩, ⟨579, true, (15843/125000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (121533/1000000)⟩, ⟨156, true, (215957/1000000)⟩, ⟨569, true, (152357/1000000)⟩, ⟨469, true, (37317/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 23, 77, 79, 29, 68, 16], ⟨267, true, (25071/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [44, 3, 75, 80, 81, 60, 8], ⟨467, true, (1577/15625)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [5, 54, 77, 79, 80, 56, 8], ⟨579, true, (131677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [45, 62, 71, 73, 86, 29, 82], ⟨67, true, (12431/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [44, 28, 71, 4, 75, 36], ⟨127, true, (111583/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [44, 2, 72, 30, 89, 24, 81], ⟨17, true, (30453/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 58, 5, 1, 78, 66, 65], ⟨457, true, (127057/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 59, 6, 2, 76, 37, 14], ⟨479, true, (196409/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (196409/1000000)⟩, ⟨457, true, (127057/1000000)⟩, ⟨17, true, (30453/250000)⟩, ⟨127, true, (111583/1000000)⟩, ⟨67, true, (12431/125000)⟩, ⟨579, true, (131677/1000000)⟩, ⟨467, true, (1577/15625)⟩, ⟨267, true, (25071/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 60, 7, 3, 25, 62, 14], ⟨579, true, (139893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 17, 22, 42, 94, 30, 93], ⟨26, true, (85789/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [48, 41, 71, 25, 76, 47], ⟨357, false, (633783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [48, 16, 24, 73, 93, 22], ⟨36, true, (13933/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 16, 40, 74, 76, 69, 67], ⟨468, true, (120293/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [49, 65, 41, 74, 78, 21], ⟨147, true, (138489/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [49, 64, 67, 18, 32, 15, 87], ⟨236, true, (7869/62500)⟩⟩, ⟨.polynomial 37, [13, 67], ⟨124, true, (350389/500000)⟩⟩]
def state7 : List Endpoint := [⟨124, true, (350389/500000)⟩, ⟨236, true, (7869/62500)⟩, ⟨147, true, (138489/1000000)⟩, ⟨468, true, (120293/1000000)⟩, ⟨36, true, (13933/50000)⟩, ⟨357, false, (633783/1000000)⟩, ⟨26, true, (85789/500000)⟩, ⟨579, true, (139893/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨124, true, (350389/500000)⟩, ⟨236, true, (7869/62500)⟩, ⟨147, true, (138489/1000000)⟩, ⟨468, true, (120293/1000000)⟩, ⟨36, true, (13933/50000)⟩, ⟨26, true, (85789/500000)⟩, ⟨579, true, (139893/1000000)⟩, ⟨479, true, (196409/1000000)⟩, ⟨457, true, (127057/1000000)⟩, ⟨17, true, (30453/250000)⟩, ⟨67, true, (12431/125000)⟩, ⟨467, true, (1577/15625)⟩, ⟨267, true, (25071/200000)⟩, ⟨247, true, (342181/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (121533/1000000)⟩, ⟨156, true, (215957/1000000)⟩, ⟨269, false, (309381/500000)⟩, ⟨126, false, (77523/125000)⟩, ⟨13, true, (163141/500000)⟩, ⟨136, true, (330919/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (151977/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨136, false, (2213640766287/3921875000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11238277449/63001000000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 21, 25, 26, 27, 29, 38, 42, 43, 46, 48, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 72, 73, 75, 76, 77, 78, 80, 82, 83, 84, 86, 88, 92, 95, 96, 97, 98, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [11, 21], ⟨249, true, (43881/62500)⟩⟩, ⟨.polynomial 39, [12, 41], ⟨134, true, (350389/500000)⟩⟩, ⟨.polynomial 40, [17, 42], ⟨135, true, (721383/1000000)⟩⟩, ⟨.polynomial 41, [8, 59, 55], ⟨24, true, (178789/500000)⟩⟩, ⟨.polynomial 42, [26, 13, 6], ⟨14, true, (9799/25000)⟩⟩, ⟨.polynomial 43, [14, 15, 45], ⟨16, true, (15713/50000)⟩⟩, ⟨.polynomial 44, [7, 57, 53], ⟨235, true, (9747/31250)⟩⟩, ⟨.polynomial 45, [18, 10, 45], ⟨478, true, (314221/1000000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (314221/1000000)⟩, ⟨235, true, (9747/31250)⟩, ⟨16, true, (15713/50000)⟩, ⟨14, true, (9799/25000)⟩, ⟨24, true, (178789/500000)⟩, ⟨135, true, (721383/1000000)⟩, ⟨134, true, (350389/500000)⟩, ⟨249, true, (43881/62500)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [8, 58, 21, 33, 38], ⟨127, true, (56151/500000)⟩⟩, ⟨.polynomial 46, [69, 6, 28, 2, 44], ⟨123, true, (3853/20000)⟩⟩, ⟨.polynomial 47, [3, 30, 0, 57, 37], ⟨236, true, (138199/1000000)⟩⟩, ⟨.polynomial 5, [60, 31, 9, 58, 38], ⟨346, true, (24197/200000)⟩⟩, ⟨.polynomial 6, [7, 64, 68, 12, 49], ⟨146, true, (151723/1000000)⟩⟩, ⟨.polynomial 8, [72, 37, 67, 13, 47], ⟨129, true, (4931/50000)⟩⟩, ⟨.polynomial 11, [11, 54, 60, 30, 40], ⟨157, true, (77221/500000)⟩⟩, ⟨.polynomial 13, [14, 56, 1, 57, 44], ⟨149, true, (49447/500000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (49447/500000)⟩, ⟨157, true, (77221/500000)⟩, ⟨129, true, (4931/50000)⟩, ⟨146, true, (151723/1000000)⟩, ⟨346, true, (24197/200000)⟩, ⟨236, true, (138199/1000000)⟩, ⟨123, true, (3853/20000)⟩, ⟨127, true, (56151/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [36, 71, 56, 74, 62, 39, 49], ⟨367, true, (19891/125000)⟩⟩, ⟨.polynomial 48, [4, 67, 57, 16, 28, 3, 34], ⟨147, true, (28883/200000)⟩⟩, ⟨.polynomial 18, [13, 65, 12, 67, 74, 15, 53], ⟨146, true, (40603/250000)⟩⟩, ⟨.polynomial 49, [15, 39, 71, 38, 75, 9, 47], ⟨26, true, (11879/62500)⟩⟩, ⟨.polynomial 50, [77, 40, 64, 39, 76, 17, 48], ⟨56, true, (17851/100000)⟩⟩, ⟨.polynomial 51, [78, 67, 29, 40, 76, 19, 48], ⟨47, true, (7029/50000)⟩⟩, ⟨.polynomial 52, [78, 68, 33, 41, 0, 42, 50], ⟨67, true, (50257/500000)⟩⟩, ⟨.polynomial 19, [19, 8, 23, 78, 82, 31, 57], ⟨257, true, (35117/200000)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (35117/200000)⟩, ⟨67, true, (50257/500000)⟩, ⟨47, true, (7029/50000)⟩, ⟨56, true, (17851/100000)⟩, ⟨26, true, (11879/62500)⟩, ⟨146, true, (40603/250000)⟩, ⟨147, true, (28883/200000)⟩, ⟨367, true, (19891/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [8, 36, 10, 35, 23, 64, 55], ⟨679, true, (19999/200000)⟩⟩, ⟨.polynomial 53, [21, 64, 20, 75, 84, 32, 56], ⟨79, true, (100369/1000000)⟩⟩, ⟨.polynomial 24, [6, 82, 78], ⟨24, true, (5876/15625)⟩⟩, ⟨.polynomial 26, [5, 1, 34], ⟨49, true, (218679/500000)⟩⟩, ⟨.polynomial 27, [83, 37, 13], ⟨15, true, (184627/500000)⟩⟩, ⟨.polynomial 54, [84, 3, 35], ⟨59, true, (166631/500000)⟩⟩, ⟨.polynomial 28, [19, 81, 77], ⟨235, true, (324199/1000000)⟩⟩, ⟨.polynomial 29, [7, 81, 37], ⟨259, true, (204239/500000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (204239/500000)⟩, ⟨235, true, (324199/1000000)⟩, ⟨59, true, (166631/500000)⟩, ⟨15, true, (184627/500000)⟩, ⟨49, true, (218679/500000)⟩, ⟨24, true, (5876/15625)⟩, ⟨79, true, (100369/1000000)⟩, ⟨679, true, (19999/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [23, 44, 72], ⟨126, true, (330657/1000000)⟩⟩, ⟨.polynomial 31, [21, 16, 44], ⟨347, true, (381041/1000000)⟩⟩, ⟨.polynomial 32, [81, 17, 49], ⟨357, true, (373661/1000000)⟩⟩, ⟨.polynomial 33, [81, 18, 75], ⟨136, true, (43141/125000)⟩⟩, ⟨.polynomial 36, [7], ⟨13, true, (184627/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 89, 93, 17, 0, 27, 65], ⟨136, false, (277539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 90, 94, 18, 10, 37], ⟨469, true, (15821/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 91, 95, 19, 9, 7, 81], ⟨569, true, (170163/1000000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (170163/1000000)⟩, ⟨469, true, (15821/100000)⟩, ⟨136, false, (277539/500000)⟩, ⟨13, true, (184627/500000)⟩, ⟨136, true, (43141/125000)⟩, ⟨357, true, (373661/1000000)⟩, ⟨347, true, (381041/1000000)⟩, ⟨126, true, (330657/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 28, 96, 44, 11, 37, 85], ⟨156, true, (227367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [77, 29, 97, 45, 96, 6, 49], ⟨567, true, (136319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 27, 51, 97, 15, 95, 42], ⟨247, true, (180573/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 28, 52, 98, 23, 94, 10], ⟨267, true, (74601/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 29, 53, 99, 100, 88, 25], ⟨467, true, (5139/50000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [59, 85, 22, 54, 15, 86, 5], ⟨579, true, (73403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [77, 27, 13, 98, 76, 32], ⟨269, false, (305309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [77, 54, 97, 4, 47, 33], ⟨127, true, (11499/100000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (11499/100000)⟩, ⟨269, false, (305309/500000)⟩, ⟨579, true, (73403/500000)⟩, ⟨467, true, (5139/50000)⟩, ⟨267, true, (74601/500000)⟩, ⟨247, true, (180573/500000)⟩, ⟨567, true, (136319/1000000)⟩, ⟨156, true, (227367/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨127, true, (11499/100000)⟩, ⟨269, false, (305309/500000)⟩, ⟨579, true, (73403/500000)⟩, ⟨467, true, (5139/50000)⟩, ⟨267, true, (74601/500000)⟩, ⟨247, true, (180573/500000)⟩, ⟨567, true, (136319/1000000)⟩, ⟨156, true, (227367/1000000)⟩, ⟨569, true, (170163/1000000)⟩, ⟨469, true, (15821/100000)⟩, ⟨136, false, (277539/500000)⟩, ⟨13, true, (184627/500000)⟩, ⟨136, true, (43141/125000)⟩, ⟨347, true, (381041/1000000)⟩, ⟨259, true, (204239/500000)⟩, ⟨235, true, (324199/1000000)⟩, ⟨15, true, (184627/500000)⟩, ⟨24, true, (5876/15625)⟩, ⟨679, true, (19999/200000)⟩, ⟨257, true, (35117/200000)⟩, ⟨47, true, (7029/50000)⟩, ⟨56, true, (17851/100000)⟩, ⟨146, true, (40603/250000)⟩, ⟨147, true, (28883/200000)⟩, ⟨367, true, (19891/125000)⟩, ⟨149, true, (49447/500000)⟩, ⟨129, true, (4931/50000)⟩, ⟨346, true, (24197/200000)⟩, ⟨123, true, (3853/20000)⟩, ⟨478, true, (314221/1000000)⟩, ⟨135, true, (721383/1000000)⟩, ⟨134, true, (350389/500000)⟩, ⟨249, true, (43881/62500)⟩, ⟨126, false, (77523/125000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 21, 23, 24, 26, 27, 29, 30, 31, 32, 34, 36, 38, 40, 45, 46, 47, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [36, 2, 57, 19, 65, 16, 61], ⟨17, true, (127119/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [34, 48, 5, 1, 61, 53, 52], ⟨457, true, (12823/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [35, 49, 6, 2, 34, 27, 11], ⟨479, true, (40069/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [36, 50, 7, 3, 17, 51, 11], ⟨579, true, (77307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [39, 26, 16, 31, 70, 21, 69], ⟨26, true, (204459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [40, 28, 58, 18, 61, 39], ⟨357, false, (25039/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [40, 13, 18, 60, 70, 17], ⟨36, true, (293699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [41, 14, 19, 61, 22, 35], ⟨236, true, (148097/1000000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (148097/1000000)⟩, ⟨36, true, (293699/1000000)⟩, ⟨357, false, (25039/40000)⟩, ⟨26, true, (204459/1000000)⟩, ⟨579, true, (77307/500000)⟩, ⟨479, true, (40069/200000)⟩, ⟨457, true, (12823/100000)⟩, ⟨17, true, (127119/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 14, 32, 62, 63, 58, 37], ⟨468, true, (62933/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 56, 33, 62, 40, 31], ⟨147, true, (72311/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 57, 34, 63, 40, 17], ⟨157, true, (158957/1000000)⟩⟩, ⟨.polynomial 37, [14, 58], ⟨124, true, (70263/100000)⟩⟩, ⟨.polynomial 38, [15, 30], ⟨249, true, (5677/8000)⟩⟩, ⟨.polynomial 39, [16, 60], ⟨134, true, (70263/100000)⟩⟩, ⟨.polynomial 40, [20, 61], ⟨135, true, (736169/1000000)⟩⟩, ⟨.polynomial 41, [10, 78, 74], ⟨24, true, (390459/1000000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (390459/1000000)⟩, ⟨135, true, (736169/1000000)⟩, ⟨134, true, (70263/100000)⟩, ⟨249, true, (5677/8000)⟩, ⟨124, true, (70263/100000)⟩, ⟨157, true, (158957/1000000)⟩, ⟨147, true, (72311/500000)⟩, ⟨468, true, (62933/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [36, 15, 6], ⟨14, true, (412321/1000000)⟩⟩, ⟨.polynomial 55, [79, 16, 6], ⟨15, true, (94769/250000)⟩⟩, ⟨.polynomial 44, [10, 76, 72], ⟨235, true, (334097/1000000)⟩⟩, ⟨.polynomial 45, [22, 10, 64], ⟨478, true, (160823/500000)⟩⟩, ⟨.polynomial 3, [8, 77, 25, 46, 57], ⟨127, true, (115187/1000000)⟩⟩, ⟨.polynomial 46, [87, 6, 32, 2, 63], ⟨123, true, (218861/1000000)⟩⟩, ⟨.polynomial 47, [3, 34, 0, 76, 56], ⟨236, true, (19347/125000)⟩⟩, ⟨.polynomial 5, [79, 35, 9, 77, 57], ⟨346, true, (123183/1000000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (123183/1000000)⟩, ⟨236, true, (19347/125000)⟩, ⟨123, true, (218861/1000000)⟩, ⟨127, true, (115187/1000000)⟩, ⟨478, true, (160823/500000)⟩, ⟨235, true, (334097/1000000)⟩, ⟨15, true, (94769/250000)⟩, ⟨14, true, (412321/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [8, 76, 7, 84, 62], ⟨45, true, (93133/500000)⟩⟩, ⟨.polynomial 8, [90, 50, 86, 13, 66], ⟨129, true, (49497/500000)⟩⟩, ⟨.polynomial 11, [11, 73, 79, 33, 36], ⟨157, true, (80717/500000)⟩⟩, ⟨.polynomial 13, [14, 75, 1, 76, 63], ⟨149, true, (9987/100000)⟩⟩, ⟨.polynomial 15, [40, 90, 75, 92, 81, 49, 68], ⟨367, true, (164869/1000000)⟩⟩, ⟨.polynomial 48, [51, 86, 76, 16, 32, 3, 30], ⟨147, true, (74739/500000)⟩⟩, ⟨.polynomial 49, [14, 42, 89, 41, 93, 8, 65], ⟨26, true, (54037/250000)⟩⟩, ⟨.polynomial 50, [6, 43, 82, 42, 94, 16, 66], ⟨56, true, (95317/500000)⟩⟩]
def state17 : List Endpoint := [⟨56, true, (95317/500000)⟩, ⟨26, true, (54037/250000)⟩, ⟨147, true, (74739/500000)⟩, ⟨367, true, (164869/1000000)⟩, ⟨149, true, (9987/100000)⟩, ⟨157, true, (80717/500000)⟩, ⟨129, true, (49497/500000)⟩, ⟨45, true, (93133/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨56, true, (95317/500000)⟩, ⟨26, true, (54037/250000)⟩, ⟨147, true, (74739/500000)⟩, ⟨367, true, (164869/1000000)⟩, ⟨149, true, (9987/100000)⟩, ⟨157, true, (80717/500000)⟩, ⟨129, true, (49497/500000)⟩, ⟨45, true, (93133/500000)⟩, ⟨346, true, (123183/1000000)⟩, ⟨236, true, (19347/125000)⟩, ⟨123, true, (218861/1000000)⟩, ⟨127, true, (115187/1000000)⟩, ⟨478, true, (160823/500000)⟩, ⟨15, true, (94769/250000)⟩, ⟨14, true, (412321/1000000)⟩, ⟨24, true, (390459/1000000)⟩, ⟨135, true, (736169/1000000)⟩, ⟨134, true, (70263/100000)⟩, ⟨249, true, (5677/8000)⟩, ⟨124, true, (70263/100000)⟩, ⟨36, true, (293699/1000000)⟩, ⟨579, true, (77307/500000)⟩, ⟨479, true, (40069/200000)⟩, ⟨457, true, (12823/100000)⟩, ⟨17, true, (127119/1000000)⟩, ⟨467, true, (5139/50000)⟩, ⟨267, true, (74601/500000)⟩, ⟨567, true, (136319/1000000)⟩, ⟨13, true, (184627/500000)⟩, ⟨136, true, (43141/125000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 25, 28, 29, 30, 31, 35, 36, 38, 43, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [7, 49, 23, 28, 58, 17, 30], ⟨47, true, (148337/1000000)⟩⟩, ⟨.polynomial 57, [1, 50, 28, 29, 59, 30, 31], ⟨67, true, (4571/40000)⟩⟩, ⟨.polynomial 58, [18, 61, 15, 10, 30, 49, 40], ⟨146, true, (34113/200000)⟩⟩, ⟨.polynomial 19, [18, 8, 22, 61, 64, 26, 40], ⟨257, true, (23291/125000)⟩⟩, ⟨.polynomial 22, [8, 30, 10, 29, 22, 47, 38], ⟨679, true, (103903/1000000)⟩⟩, ⟨.polynomial 53, [20, 47, 19, 58, 66, 27, 39], ⟨79, true, (26609/250000)⟩⟩, ⟨.polynomial 24, [7, 65, 61], ⟨24, true, (100537/250000)⟩⟩, ⟨.polynomial 26, [6, 1, 29], ⟨49, true, (227559/500000)⟩⟩]
def state18 : List Endpoint := [⟨49, true, (227559/500000)⟩, ⟨24, true, (100537/250000)⟩, ⟨79, true, (26609/250000)⟩, ⟨679, true, (103903/1000000)⟩, ⟨257, true, (23291/125000)⟩, ⟨146, true, (34113/200000)⟩, ⟨67, true, (4571/40000)⟩, ⟨47, true, (148337/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [66, 32, 13], ⟨15, true, (381553/1000000)⟩⟩, ⟨.polynomial 54, [67, 3, 30], ⟨59, true, (7081/20000)⟩⟩, ⟨.polynomial 59, [34, 8, 53], ⟨16, true, (167197/500000)⟩⟩, ⟨.polynomial 28, [20, 65, 61], ⟨235, true, (42597/125000)⟩⟩, ⟨.polynomial 60, [46, 67, 9], ⟨126, false, (61293/100000)⟩⟩, ⟨.polynomial 29, [9, 66, 34], ⟨259, true, (216971/500000)⟩⟩, ⟨.polynomial 30, [25, 40, 57], ⟨126, true, (357389/1000000)⟩⟩, ⟨.polynomial 31, [23, 18, 40], ⟨347, true, (24427/62500)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (24427/62500)⟩, ⟨126, true, (357389/1000000)⟩, ⟨259, true, (216971/500000)⟩, ⟨126, false, (61293/100000)⟩, ⟨235, true, (42597/125000)⟩, ⟨16, true, (167197/500000)⟩, ⟨59, true, (7081/20000)⟩, ⟨15, true, (381553/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [66, 19, 43], ⟨357, true, (98547/250000)⟩⟩, ⟨.polynomial 33, [66, 20, 60], ⟨136, true, (350869/1000000)⟩⟩, ⟨.polynomial 36, [9], ⟨13, true, (381553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [59, 74, 78, 20, 0, 29, 50], ⟨136, false, (549731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 75, 79, 21, 12, 38], ⟨469, true, (161721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 76, 80, 22, 11, 7, 66], ⟨569, true, (22073/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 30, 81, 42, 13, 38, 70], ⟨156, true, (115771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 31, 82, 43, 81, 6, 46], ⟨567, true, (27937/200000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (27937/200000)⟩, ⟨156, true, (115771/500000)⟩, ⟨569, true, (22073/125000)⟩, ⟨469, true, (161721/1000000)⟩, ⟨136, false, (549731/1000000)⟩, ⟨13, true, (381553/1000000)⟩, ⟨136, true, (350869/1000000)⟩, ⟨357, true, (98547/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 29, 48, 82, 17, 80, 43], ⟨247, true, (23051/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 30, 49, 83, 26, 79, 10], ⟨267, true, (160377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 31, 50, 84, 85, 73, 23], ⟨467, true, (103929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [61, 24, 12, 82, 60, 33], ⟨269, false, (301213/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [61, 50, 81, 3, 47, 34], ⟨127, true, (116207/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 72, 3, 0, 85, 77, 76], ⟨457, true, (129203/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 73, 4, 1, 48, 34, 9], ⟨479, true, (102057/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 74, 5, 2, 17, 75, 9], ⟨579, true, (80289/500000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (80289/500000)⟩, ⟨479, true, (102057/500000)⟩, ⟨457, true, (129203/1000000)⟩, ⟨127, true, (116207/1000000)⟩, ⟨269, false, (301213/500000)⟩, ⟨467, true, (103929/1000000)⟩, ⟨267, true, (160377/1000000)⟩, ⟨247, true, (23051/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨579, true, (80289/500000)⟩, ⟨479, true, (102057/500000)⟩, ⟨457, true, (129203/1000000)⟩, ⟨269, false, (301213/500000)⟩, ⟨467, true, (103929/1000000)⟩, ⟨267, true, (160377/1000000)⟩, ⟨247, true, (23051/62500)⟩, ⟨567, true, (27937/200000)⟩, ⟨156, true, (115771/500000)⟩, ⟨136, false, (549731/1000000)⟩, ⟨13, true, (381553/1000000)⟩, ⟨136, true, (350869/1000000)⟩, ⟨347, true, (24427/62500)⟩, ⟨235, true, (42597/125000)⟩, ⟨16, true, (167197/500000)⟩, ⟨24, true, (100537/250000)⟩, ⟨679, true, (103903/1000000)⟩, ⟨146, true, (34113/200000)⟩, ⟨47, true, (148337/1000000)⟩, ⟨56, true, (95317/500000)⟩, ⟨147, true, (74739/500000)⟩, ⟨367, true, (164869/1000000)⟩, ⟨149, true, (9987/100000)⟩, ⟨129, true, (49497/500000)⟩, ⟨346, true, (123183/1000000)⟩, ⟨123, true, (218861/1000000)⟩, ⟨478, true, (160823/500000)⟩, ⟨135, true, (736169/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 20, 21, 25, 27, 29, 31, 32, 34, 35, 36, 38, 40, 42, 44, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 16, 51, 5, 59, 14, 55], ⟨17, true, (26053/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [30, 18, 12, 25, 61, 16, 60], ⟨26, true, (108377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [31, 22, 49, 14, 52, 30], ⟨357, false, (38807/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 11, 14, 51, 61, 13], ⟨36, true, (299237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [32, 12, 15, 52, 17, 29], ⟨236, true, (79819/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 12, 26, 53, 54, 49, 31], ⟨468, true, (63623/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 47, 27, 53, 33, 14], ⟨157, true, (163711/1000000)⟩⟩, ⟨.polynomial 37, [11, 48], ⟨124, true, (703779/1000000)⟩⟩]
def state22 : List Endpoint := [⟨124, true, (703779/1000000)⟩, ⟨157, true, (163711/1000000)⟩, ⟨468, true, (63623/500000)⟩, ⟨236, true, (79819/500000)⟩, ⟨36, true, (299237/1000000)⟩, ⟨357, false, (38807/62500)⟩, ⟨26, true, (108377/500000)⟩, ⟨17, true, (26053/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 38, [12, 24], ⟨249, true, (357341/500000)⟩⟩, ⟨.polynomial 39, [13, 50], ⟨134, true, (703779/1000000)⟩⟩, ⟨.polynomial 40, [17, 51], ⟨135, true, (147907/200000)⟩⟩, ⟨.polynomial 41, [9, 68, 64], ⟨24, true, (201377/500000)⟩⟩, ⟨.polynomial 42, [30, 11, 32], ⟨14, true, (5351/12500)⟩⟩, ⟨.polynomial 55, [69, 12, 6], ⟨15, true, (12093/31250)⟩⟩, ⟨.polynomial 44, [9, 66, 62], ⟨235, true, (172819/500000)⟩⟩, ⟨.polynomial 45, [19, 9, 54], ⟨478, true, (12967/40000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (12967/40000)⟩, ⟨235, true, (172819/500000)⟩, ⟨15, true, (12093/31250)⟩, ⟨14, true, (5351/12500)⟩, ⟨24, true, (201377/500000)⟩, ⟨135, true, (147907/200000)⟩, ⟨134, true, (703779/1000000)⟩, ⟨249, true, (357341/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 3, [8, 67, 22, 39, 47], ⟨127, true, (116329/1000000)⟩⟩, ⟨.polynomial 46, [77, 6, 27, 2, 53], ⟨123, true, (22893/100000)⟩⟩, ⟨.polynomial 47, [3, 29, 0, 66, 46], ⟨236, true, (40663/250000)⟩⟩, ⟨.polynomial 5, [69, 30, 9, 67, 47], ⟨346, true, (62057/500000)⟩⟩, ⟨.polynomial 56, [8, 66, 7, 74, 52], ⟨45, true, (38603/200000)⟩⟩, ⟨.polynomial 8, [80, 43, 76, 13, 56], ⟨129, true, (99257/1000000)⟩⟩, ⟨.polynomial 11, [11, 63, 69, 30, 31], ⟨157, true, (4107/25000)⟩⟩, ⟨.polynomial 13, [14, 65, 1, 66, 53], ⟨149, true, (100527/1000000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (100527/1000000)⟩, ⟨157, true, (4107/25000)⟩, ⟨129, true, (99257/1000000)⟩, ⟨45, true, (38603/200000)⟩, ⟨346, true, (62057/500000)⟩, ⟨236, true, (40663/250000)⟩, ⟨123, true, (22893/100000)⟩, ⟨127, true, (116329/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [35, 80, 65, 82, 71, 43, 58], ⟨367, true, (83693/500000)⟩⟩, ⟨.polynomial 48, [42, 76, 66, 16, 29, 3, 28], ⟨147, true, (19223/125000)⟩⟩, ⟨.polynomial 49, [14, 37, 79, 36, 83, 8, 55], ⟨26, true, (226001/1000000)⟩⟩, ⟨.polynomial 50, [6, 38, 72, 37, 84, 16, 56], ⟨56, true, (98109/500000)⟩⟩, ⟨.polynomial 51, [7, 75, 30, 38, 84, 18, 56], ⟨47, true, (75699/500000)⟩⟩, ⟨.polynomial 57, [1, 76, 36, 39, 85, 40, 57], ⟨67, true, (23771/200000)⟩⟩, ⟨.polynomial 58, [19, 87, 16, 10, 40, 75, 66], ⟨146, true, (173749/1000000)⟩⟩, ⟨.polynomial 19, [19, 8, 23, 87, 90, 33, 66], ⟨257, true, (190749/1000000)⟩⟩]
def state25 : List Endpoint := [⟨257, true, (190749/1000000)⟩, ⟨146, true, (173749/1000000)⟩, ⟨67, true, (23771/200000)⟩, ⟨47, true, (75699/500000)⟩, ⟨56, true, (98109/500000)⟩, ⟨26, true, (226001/1000000)⟩, ⟨147, true, (19223/125000)⟩, ⟨367, true, (83693/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [8, 37, 10, 36, 23, 73, 64], ⟨679, true, (52997/500000)⟩⟩, ⟨.polynomial 53, [21, 73, 20, 84, 92, 34, 65], ⟨79, true, (27453/250000)⟩⟩, ⟨.polynomial 24, [7, 91, 87], ⟨24, true, (412001/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 36], ⟨49, true, (116331/250000)⟩⟩, ⟨.polynomial 27, [92, 35, 13], ⟨15, true, (77509/200000)⟩⟩, ⟨.polynomial 54, [93, 3, 37], ⟨59, true, (36339/100000)⟩⟩, ⟨.polynomial 59, [37, 8, 79], ⟨16, true, (8553/25000)⟩⟩, ⟨.polynomial 28, [20, 91, 87], ⟨235, true, (87163/250000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (87163/250000)⟩, ⟨16, true, (8553/25000)⟩, ⟨59, true, (36339/100000)⟩, ⟨15, true, (77509/200000)⟩, ⟨49, true, (116331/250000)⟩, ⟨24, true, (412001/1000000)⟩, ⟨79, true, (27453/250000)⟩, ⟨679, true, (52997/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨235, true, (87163/250000)⟩, ⟨16, true, (8553/25000)⟩, ⟨59, true, (36339/100000)⟩, ⟨15, true, (77509/200000)⟩, ⟨49, true, (116331/250000)⟩, ⟨24, true, (412001/1000000)⟩, ⟨79, true, (27453/250000)⟩, ⟨679, true, (52997/500000)⟩, ⟨257, true, (190749/1000000)⟩, ⟨146, true, (173749/1000000)⟩, ⟨47, true, (75699/500000)⟩, ⟨56, true, (98109/500000)⟩, ⟨26, true, (226001/1000000)⟩, ⟨147, true, (19223/125000)⟩, ⟨367, true, (83693/500000)⟩, ⟨149, true, (100527/1000000)⟩, ⟨157, true, (4107/25000)⟩, ⟨129, true, (99257/1000000)⟩, ⟨346, true, (62057/500000)⟩, ⟨123, true, (22893/100000)⟩, ⟨127, true, (116329/1000000)⟩, ⟨478, true, (12967/40000)⟩, ⟨135, true, (147907/200000)⟩, ⟨249, true, (357341/500000)⟩, ⟨124, true, (703779/1000000)⟩, ⟨36, true, (299237/1000000)⟩, ⟨17, true, (26053/200000)⟩, ⟨579, true, (80289/500000)⟩, ⟨479, true, (102057/500000)⟩, ⟨457, true, (129203/1000000)⟩, ⟨467, true, (103929/1000000)⟩, ⟨267, true, (160377/1000000)⟩, ⟨567, true, (27937/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 29, 31, 32, 36, 39, 40, 41, 42, 44, 45, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [37, 58, 9], ⟨126, false, (304873/500000)⟩⟩, ⟨.polynomial 29, [9, 57, 28], ⟨259, true, (444327/1000000)⟩⟩, ⟨.polynomial 30, [22, 33, 48], ⟨126, true, (184853/500000)⟩⟩, ⟨.polynomial 61, [37, 55, 16], ⟨347, false, (629711/1000000)⟩⟩, ⟨.polynomial 31, [22, 18, 34], ⟨347, true, (395429/1000000)⟩⟩, ⟨.polynomial 32, [58, 19, 37], ⟨357, true, (400071/1000000)⟩⟩, ⟨.polynomial 33, [58, 20, 52], ⟨136, true, (176693/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (77509/200000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (77509/200000)⟩, ⟨136, true, (176693/500000)⟩, ⟨357, true, (400071/1000000)⟩, ⟨347, true, (395429/1000000)⟩, ⟨347, false, (629711/1000000)⟩, ⟨126, true, (184853/500000)⟩, ⟨259, true, (444327/1000000)⟩, ⟨126, false, (304873/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 66, 70, 20, 12, 31], ⟨469, true, (512/3125)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [52, 67, 71, 21, 11, 7, 57], ⟨569, true, (179323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 28, 72, 35, 71, 4, 39], ⟨567, true, (140943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [52, 64, 22, 36, 3, 44], ⟨136, false, (136539/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 28, 38, 73, 24, 69, 9], ⟨267, true, (20637/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 29, 39, 74, 75, 63, 22], ⟨467, true, (52189/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [52, 41, 20, 75, 19, 73, 37], ⟨247, true, (23297/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [52, 24, 12, 73, 51, 32], ⟨269, false, (299607/500000)⟩⟩]
def state28 : List Endpoint := [⟨269, false, (299607/500000)⟩, ⟨247, true, (23297/62500)⟩, ⟨467, true, (52189/500000)⟩, ⟨267, true, (20637/125000)⟩, ⟨136, false, (136539/250000)⟩, ⟨567, true, (140943/1000000)⟩, ⟨569, true, (179323/1000000)⟩, ⟨469, true, (512/3125)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 44, 72, 1, 40, 33], ⟨127, true, (23377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [53, 45, 73, 2, 53], ⟨479, false, (410743/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 64, 5, 1, 77, 69, 68], ⟨457, true, (129629/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 65, 6, 2, 42, 34, 10], ⟨479, true, (3224/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 66, 7, 3, 18, 67, 10], ⟨579, true, (40783/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 28, 77, 8, 85, 22, 81], ⟨17, true, (8229/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [56, 35, 74, 17, 77, 55], ⟨357, false, (308303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 9, 37, 41, 45, 74, 39], ⟨156, true, (58413/250000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (58413/250000)⟩, ⟨357, false, (308303/500000)⟩, ⟨17, true, (8229/62500)⟩, ⟨579, true, (40783/250000)⟩, ⟨479, true, (3224/15625)⟩, ⟨457, true, (129629/1000000)⟩, ⟨479, false, (410743/1000000)⟩, ⟨127, true, (23377/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [57, 0, 17, 77, 87, 16], ⟨36, true, (301729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [58, 1, 18, 78, 25, 44], ⟨236, true, (8243/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 15, 40, 79, 80, 75, 47], ⟨468, true, (127867/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 73, 41, 79, 49, 3], ⟨157, true, (33143/200000)⟩⟩, ⟨.polynomial 37, [14, 74], ⟨124, true, (176057/250000)⟩⟩, ⟨.polynomial 38, [15, 36], ⟨249, true, (358611/500000)⟩⟩, ⟨.polynomial 39, [16, 76], ⟨134, true, (176057/250000)⟩⟩, ⟨.polynomial 40, [20, 77], ⟨135, true, (740793/1000000)⟩⟩]
def state30 : List Endpoint := [⟨135, true, (740793/1000000)⟩, ⟨134, true, (176057/250000)⟩, ⟨249, true, (358611/500000)⟩, ⟨124, true, (176057/250000)⟩, ⟨157, true, (33143/200000)⟩, ⟨468, true, (127867/1000000)⟩, ⟨236, true, (8243/50000)⟩, ⟨36, true, (301729/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨135, true, (740793/1000000)⟩, ⟨134, true, (176057/250000)⟩, ⟨249, true, (358611/500000)⟩, ⟨124, true, (176057/250000)⟩, ⟨157, true, (33143/200000)⟩, ⟨468, true, (127867/1000000)⟩, ⟨236, true, (8243/50000)⟩, ⟨36, true, (301729/1000000)⟩, ⟨156, true, (58413/250000)⟩, ⟨17, true, (8229/62500)⟩, ⟨579, true, (40783/250000)⟩, ⟨479, true, (3224/15625)⟩, ⟨457, true, (129629/1000000)⟩, ⟨479, false, (410743/1000000)⟩, ⟨269, false, (299607/500000)⟩, ⟨247, true, (23297/62500)⟩, ⟨467, true, (52189/500000)⟩, ⟨267, true, (20637/125000)⟩, ⟨136, false, (136539/250000)⟩, ⟨567, true, (140943/1000000)⟩, ⟨13, true, (77509/200000)⟩, ⟨136, true, (176693/500000)⟩, ⟨24, true, (412001/1000000)⟩, ⟨146, true, (173749/1000000)⟩, ⟨47, true, (75699/500000)⟩, ⟨56, true, (98109/500000)⟩, ⟨147, true, (19223/125000)⟩, ⟨149, true, (100527/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 37, 41, 42, 43, 45, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [24, 9, 26], ⟨14, true, (218423/500000)⟩⟩, ⟨.polynomial 55, [57, 10, 5], ⟨15, true, (390379/1000000)⟩⟩, ⟨.polynomial 44, [8, 54, 50], ⟨235, true, (17543/50000)⟩⟩, ⟨.polynomial 45, [19, 8, 42], ⟨478, true, (65049/200000)⟩⟩, ⟨.polynomial 46, [64, 4, 24, 1, 40], ⟨123, true, (46747/200000)⟩⟩, ⟨.polynomial 47, [2, 26, 0, 53, 33], ⟨236, true, (8313/50000)⟩⟩, ⟨.polynomial 5, [56, 27, 7, 54, 34], ⟨346, true, (124517/1000000)⟩⟩, ⟨.polynomial 56, [29, 53, 6, 61, 39], ⟨45, true, (49277/250000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (49277/250000)⟩, ⟨346, true, (124517/1000000)⟩, ⟨236, true, (8313/50000)⟩, ⟨123, true, (46747/200000)⟩, ⟨478, true, (65049/200000)⟩, ⟨235, true, (17543/50000)⟩, ⟨15, true, (390379/1000000)⟩, ⟨14, true, (218423/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [67, 35, 63, 11, 43], ⟨129, true, (99393/1000000)⟩⟩, ⟨.polynomial 11, [9, 50, 56, 17, 27], ⟨157, true, (165929/1000000)⟩⟩, ⟨.polynomial 62, [25, 50, 61, 36, 23], ⟨127, true, (119217/1000000)⟩⟩, ⟨.polynomial 13, [13, 53, 2, 54, 41], ⟨149, true, (50429/500000)⟩⟩, ⟨.polynomial 15, [33, 68, 53, 70, 59, 37, 46], ⟨367, true, (10533/62500)⟩⟩, ⟨.polynomial 48, [36, 64, 54, 15, 29, 4, 27], ⟨147, true, (31119/200000)⟩⟩, ⟨.polynomial 49, [36, 35, 67, 34, 71, 9, 43], ⟨26, true, (232031/1000000)⟩⟩, ⟨.polynomial 50, [7, 36, 60, 35, 72, 15, 44], ⟨56, true, (24899/125000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (24899/125000)⟩, ⟨26, true, (232031/1000000)⟩, ⟨147, true, (31119/200000)⟩, ⟨367, true, (10533/62500)⟩, ⟨149, true, (50429/500000)⟩, ⟨127, true, (119217/1000000)⟩, ⟨157, true, (165929/1000000)⟩, ⟨129, true, (99393/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [8, 63, 28, 36, 72, 17, 44], ⟨47, true, (152951/1000000)⟩⟩, ⟨.polynomial 57, [1, 64, 36, 37, 73, 38, 45], ⟨67, true, (120949/1000000)⟩⟩, ⟨.polynomial 58, [18, 75, 16, 11, 38, 63, 54], ⟨146, true, (8759/50000)⟩⟩, ⟨.polynomial 19, [41, 9, 22, 75, 78, 31, 54], ⟨257, true, (12111/62500)⟩⟩, ⟨.polynomial 22, [8, 37, 11, 36, 22, 61, 52], ⟨679, true, (53467/500000)⟩⟩, ⟨.polynomial 53, [43, 61, 20, 72, 80, 32, 53], ⟨79, true, (111959/1000000)⟩⟩, ⟨.polynomial 24, [7, 79, 75], ⟨24, true, (418031/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 34], ⟨49, true, (235623/500000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (235623/500000)⟩, ⟨24, true, (418031/1000000)⟩, ⟨79, true, (111959/1000000)⟩, ⟨679, true, (53467/500000)⟩, ⟨257, true, (12111/62500)⟩, ⟨146, true, (8759/50000)⟩, ⟨67, true, (120949/1000000)⟩, ⟨47, true, (152951/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [80, 33, 14], ⟨15, true, (390593/1000000)⟩⟩, ⟨.polynomial 54, [81, 3, 35], ⟨59, true, (368091/1000000)⟩⟩, ⟨.polynomial 59, [35, 8, 67], ⟨16, true, (345613/1000000)⟩⟩, ⟨.polynomial 28, [21, 79, 75], ⟨235, true, (17613/50000)⟩⟩, ⟨.polynomial 60, [60, 81, 9], ⟨126, false, (121663/200000)⟩⟩, ⟨.polynomial 29, [9, 80, 39], ⟨259, true, (112477/250000)⟩⟩, ⟨.polynomial 30, [19, 47, 71], ⟨126, true, (377313/1000000)⟩⟩, ⟨.polynomial 61, [60, 78, 17], ⟨347, false, (6279/10000)⟩⟩]
def state34 : List Endpoint := [⟨347, false, (6279/10000)⟩, ⟨126, true, (377313/1000000)⟩, ⟨259, true, (112477/250000)⟩, ⟨126, false, (121663/200000)⟩, ⟨235, true, (17613/50000)⟩, ⟨16, true, (345613/1000000)⟩, ⟨59, true, (368091/1000000)⟩, ⟨15, true, (390593/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 31, [25, 19, 48], ⟨347, true, (397423/1000000)⟩⟩, ⟨.polynomial 32, [81, 20, 52], ⟨357, true, (402471/1000000)⟩⟩, ⟨.polynomial 33, [81, 21, 75], ⟨136, true, (11079/31250)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (390593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [74, 89, 93, 21, 12, 38], ⟨469, true, (33003/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 90, 94, 22, 11, 7, 80], ⟨569, true, (180751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 31, 95, 45, 94, 4, 50], ⟨567, true, (3537/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [75, 87, 23, 46, 3, 67], ⟨136, false, (542859/1000000)⟩⟩]
def state35 : List Endpoint := [⟨136, false, (542859/1000000)⟩, ⟨567, true, (3537/25000)⟩, ⟨569, true, (180751/1000000)⟩, ⟨469, true, (33003/200000)⟩, ⟨13, true, (390593/1000000)⟩, ⟨136, true, (11079/31250)⟩, ⟨357, true, (402471/1000000)⟩, ⟨347, true, (397423/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨136, false, (542859/1000000)⟩, ⟨567, true, (3537/25000)⟩, ⟨569, true, (180751/1000000)⟩, ⟨469, true, (33003/200000)⟩, ⟨13, true, (390593/1000000)⟩, ⟨136, true, (11079/31250)⟩, ⟨347, true, (397423/1000000)⟩, ⟨347, false, (6279/10000)⟩, ⟨126, true, (377313/1000000)⟩, ⟨259, true, (112477/250000)⟩, ⟨126, false, (121663/200000)⟩, ⟨235, true, (17613/50000)⟩, ⟨16, true, (345613/1000000)⟩, ⟨24, true, (418031/1000000)⟩, ⟨79, true, (111959/1000000)⟩, ⟨679, true, (53467/500000)⟩, ⟨146, true, (8759/50000)⟩, ⟨47, true, (152951/1000000)⟩, ⟨56, true, (24899/125000)⟩, ⟨26, true, (232031/1000000)⟩, ⟨147, true, (31119/200000)⟩, ⟨367, true, (10533/62500)⟩, ⟨149, true, (50429/500000)⟩, ⟨127, true, (119217/1000000)⟩, ⟨157, true, (165929/1000000)⟩, ⟨129, true, (99393/1000000)⟩, ⟨346, true, (124517/1000000)⟩, ⟨123, true, (46747/200000)⟩, ⟨478, true, (65049/200000)⟩, ⟨135, true, (740793/1000000)⟩, ⟨249, true, (358611/500000)⟩, ⟨17, true, (8229/62500)⟩, ⟨579, true, (40783/250000)⟩, ⟨479, true, (3224/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 40, 42, 49, 50, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 24, 31, 62, 19, 58, 8], ⟨267, true, (10501/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 25, 32, 63, 64, 52, 17], ⟨467, true, (5229/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 34, 16, 64, 15, 62, 32], ⟨247, true, (75023/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [41, 19, 11, 62, 40, 28], ⟨269, false, (74721/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [41, 37, 61, 1, 41], ⟨479, false, (20419/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 52, 4, 28, 65, 57, 56], ⟨457, true, (129861/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 53, 5, 29, 36, 28, 9], ⟨479, true, (207661/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 54, 6, 30, 16, 55, 9], ⟨579, true, (164761/1000000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (164761/1000000)⟩, ⟨479, true, (207661/1000000)⟩, ⟨457, true, (129861/1000000)⟩, ⟨479, false, (20419/50000)⟩, ⟨269, false, (74721/125000)⟩, ⟨247, true, (75023/200000)⟩, ⟨467, true, (5229/50000)⟩, ⟨267, true, (10501/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 23, 65, 7, 73, 20, 69], ⟨17, true, (132301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [44, 29, 62, 15, 65, 43], ⟨357, false, (122959/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 8, 31, 36, 39, 62, 34], ⟨156, true, (234731/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 0, 16, 65, 75, 15], ⟨36, true, (60579/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [46, 1, 17, 66, 23, 39], ⟨236, true, (167283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 34, 67, 68, 63, 41], ⟨468, true, (128131/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 61, 35, 67, 43, 3], ⟨157, true, (83561/500000)⟩⟩, ⟨.polynomial 37, [13, 62], ⟨124, true, (70443/100000)⟩⟩]
def state37 : List Endpoint := [⟨124, true, (70443/100000)⟩, ⟨157, true, (83561/500000)⟩, ⟨468, true, (128131/1000000)⟩, ⟨236, true, (167283/1000000)⟩, ⟨36, true, (60579/200000)⟩, ⟨156, true, (234731/1000000)⟩, ⟨357, false, (122959/200000)⟩, ⟨17, true, (132301/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [14, 31], ⟨249, true, (179591/250000)⟩⟩, ⟨.polynomial 39, [15, 64], ⟨134, true, (70443/100000)⟩⟩, ⟨.polynomial 40, [19, 65], ⟨135, true, (74133/100000)⟩⟩, ⟨.polynomial 42, [36, 10, 39], ⟨14, true, (440847/1000000)⟩⟩, ⟨.polynomial 55, [82, 11, 5], ⟨15, true, (392423/1000000)⟩⟩, ⟨.polynomial 44, [8, 79, 75], ⟨235, true, (353283/1000000)⟩⟩, ⟨.polynomial 45, [20, 8, 67], ⟨478, true, (325711/1000000)⟩⟩, ⟨.polynomial 46, [89, 4, 27, 1, 65], ⟨123, true, (59023/250000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (59023/250000)⟩, ⟨478, true, (325711/1000000)⟩, ⟨235, true, (353283/1000000)⟩, ⟨15, true, (392423/1000000)⟩, ⟨14, true, (440847/1000000)⟩, ⟨135, true, (74133/100000)⟩, ⟨134, true, (70443/100000)⟩, ⟨249, true, (179591/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 47, [2, 29, 0, 78, 58], ⟨236, true, (167947/1000000)⟩⟩, ⟨.polynomial 5, [81, 30, 7, 79, 59], ⟨346, true, (124699/1000000)⟩⟩, ⟨.polynomial 56, [39, 78, 6, 86, 64], ⟨45, true, (199231/1000000)⟩⟩, ⟨.polynomial 8, [92, 49, 88, 11, 68], ⟨129, true, (99459/1000000)⟩⟩, ⟨.polynomial 11, [9, 75, 81, 17, 28], ⟨157, true, (83607/500000)⟩⟩, ⟨.polynomial 62, [26, 75, 86, 49, 24], ⟨127, true, (60429/500000)⟩⟩, ⟨.polynomial 13, [13, 78, 2, 79, 66], ⟨149, true, (101007/1000000)⟩⟩, ⟨.polynomial 15, [36, 93, 78, 95, 84, 49, 71], ⟨367, true, (42277/250000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (42277/250000)⟩, ⟨149, true, (101007/1000000)⟩, ⟨127, true, (60429/500000)⟩, ⟨157, true, (83607/500000)⟩, ⟨129, true, (99459/1000000)⟩, ⟨45, true, (199231/1000000)⟩, ⟨346, true, (124699/1000000)⟩, ⟨236, true, (167947/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (42277/250000)⟩, ⟨149, true, (101007/1000000)⟩, ⟨127, true, (60429/500000)⟩, ⟨157, true, (83607/500000)⟩, ⟨129, true, (99459/1000000)⟩, ⟨45, true, (199231/1000000)⟩, ⟨346, true, (124699/1000000)⟩, ⟨236, true, (167947/1000000)⟩, ⟨123, true, (59023/250000)⟩, ⟨478, true, (325711/1000000)⟩, ⟨15, true, (392423/1000000)⟩, ⟨14, true, (440847/1000000)⟩, ⟨135, true, (74133/100000)⟩, ⟨134, true, (70443/100000)⟩, ⟨249, true, (179591/250000)⟩, ⟨124, true, (70443/100000)⟩, ⟨36, true, (60579/200000)⟩, ⟨17, true, (132301/1000000)⟩, ⟨579, true, (164761/1000000)⟩, ⟨479, true, (207661/1000000)⟩, ⟨457, true, (129861/1000000)⟩, ⟨269, false, (74721/125000)⟩, ⟨467, true, (5229/50000)⟩, ⟨267, true, (10501/62500)⟩, ⟨567, true, (3537/25000)⟩, ⟨13, true, (390593/1000000)⟩, ⟨136, true, (11079/31250)⟩, ⟨24, true, (418031/1000000)⟩, ⟨146, true, (8759/50000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 20, 23, 24, 25, 26, 28, 30, 31, 33, 36, 37, 45, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [28, 52, 42, 14, 22, 4, 21], ⟨147, true, (2444/15625)⟩⟩, ⟨.polynomial 49, [28, 27, 55, 26, 59, 9, 31], ⟨26, true, (235581/1000000)⟩⟩, ⟨.polynomial 50, [7, 28, 48, 27, 60, 14, 32], ⟨56, true, (200687/1000000)⟩⟩, ⟨.polynomial 51, [8, 51, 23, 28, 60, 16, 32], ⟨47, true, (19219/125000)⟩⟩, ⟨.polynomial 57, [1, 52, 28, 29, 61, 30, 33], ⟨67, true, (60979/500000)⟩⟩, ⟨.polynomial 58, [17, 63, 15, 11, 30, 51, 42], ⟨146, true, (43983/250000)⟩⟩, ⟨.polynomial 19, [33, 9, 21, 63, 66, 26, 42], ⟨257, true, (6121/31250)⟩⟩, ⟨.polynomial 22, [8, 30, 11, 29, 21, 49, 40], ⟨679, true, (2149/20000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (2149/20000)⟩, ⟨257, true, (6121/31250)⟩, ⟨146, true, (43983/250000)⟩, ⟨67, true, (60979/500000)⟩, ⟨47, true, (19219/125000)⟩, ⟨56, true, (200687/1000000)⟩, ⟨26, true, (235581/1000000)⟩, ⟨147, true, (2444/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [35, 49, 19, 60, 68, 27, 41], ⟨79, true, (28291/250000)⟩⟩, ⟨.polynomial 24, [7, 67, 63], ⟨24, true, (421581/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 29], ⟨49, true, (474577/1000000)⟩⟩, ⟨.polynomial 27, [68, 28, 14], ⟨15, true, (78503/200000)⟩⟩, ⟨.polynomial 54, [69, 3, 30], ⟨59, true, (14837/40000)⟩⟩, ⟨.polynomial 59, [30, 8, 55], ⟨16, true, (347259/1000000)⟩⟩, ⟨.polynomial 28, [21, 67, 63], ⟨235, true, (353947/1000000)⟩⟩, ⟨.polynomial 60, [48, 69, 9], ⟨126, false, (607563/1000000)⟩⟩]
def state41 : List Endpoint := [⟨126, false, (607563/1000000)⟩, ⟨235, true, (353947/1000000)⟩, ⟨16, true, (347259/1000000)⟩, ⟨59, true, (14837/40000)⟩, ⟨15, true, (78503/200000)⟩, ⟨49, true, (474577/1000000)⟩, ⟨24, true, (421581/1000000)⟩, ⟨79, true, (28291/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [9, 68, 34], ⟨259, true, (453633/1000000)⟩⟩, ⟨.polynomial 30, [19, 40, 59], ⟨126, true, (190937/500000)⟩⟩, ⟨.polynomial 61, [48, 66, 17], ⟨347, false, (627079/1000000)⟩⟩, ⟨.polynomial 31, [25, 19, 41], ⟨347, true, (398387/1000000)⟩⟩, ⟨.polynomial 32, [69, 20, 44], ⟨357, true, (100897/250000)⟩⟩, ⟨.polynomial 33, [69, 21, 63], ⟨136, true, (88777/250000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (78503/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 77, 81, 21, 12, 37], ⟨469, true, (41409/250000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (41409/250000)⟩, ⟨13, true, (78503/200000)⟩, ⟨136, true, (88777/250000)⟩, ⟨357, true, (100897/250000)⟩, ⟨347, true, (398387/1000000)⟩, ⟨347, false, (627079/1000000)⟩, ⟨126, true, (190937/500000)⟩, ⟨259, true, (453633/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 78, 82, 22, 11, 7, 68], ⟨569, true, (90831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 31, 83, 41, 82, 4, 45], ⟨567, true, (8859/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [63, 75, 23, 42, 3, 55], ⟨136, false, (13529/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 30, 44, 84, 25, 80, 9], ⟨267, true, (169829/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 31, 45, 85, 86, 74, 22], ⟨467, true, (52343/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [63, 47, 20, 86, 19, 84, 43], ⟨247, true, (75301/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [63, 24, 12, 84, 62, 34], ⟨269, false, (597009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [63, 50, 83, 1, 63], ⟨479, false, (40699/100000)⟩⟩]
def state43 : List Endpoint := [⟨479, false, (40699/100000)⟩, ⟨269, false, (597009/1000000)⟩, ⟨247, true, (75301/200000)⟩, ⟨467, true, (52343/500000)⟩, ⟨267, true, (169829/1000000)⟩, ⟨136, false, (13529/25000)⟩, ⟨567, true, (8859/62500)⟩, ⟨569, true, (90831/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 74, 4, 34, 87, 79, 78], ⟨457, true, (64999/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 75, 5, 35, 47, 34, 9], ⟨479, true, (104181/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 76, 6, 36, 17, 77, 9], ⟨579, true, (165839/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 27, 87, 7, 95, 21, 91], ⟨17, true, (132607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [66, 35, 84, 16, 87, 65], ⟨357, false, (306987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 37, 43, 49, 84, 40], ⟨156, true, (117669/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [67, 0, 16, 87, 97, 15], ⟨36, true, (303527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [68, 1, 17, 88, 24, 47], ⟨236, true, (3369/20000)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (3369/20000)⟩, ⟨36, true, (303527/1000000)⟩, ⟨156, true, (117669/500000)⟩, ⟨357, false, (306987/500000)⟩, ⟨17, true, (132607/1000000)⟩, ⟨579, true, (165839/1000000)⟩, ⟨479, true, (104181/500000)⟩, ⟨457, true, (64999/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨236, true, (3369/20000)⟩, ⟨36, true, (303527/1000000)⟩, ⟨156, true, (117669/500000)⟩, ⟨357, false, (306987/500000)⟩, ⟨17, true, (132607/1000000)⟩, ⟨579, true, (165839/1000000)⟩, ⟨479, true, (104181/500000)⟩, ⟨457, true, (64999/500000)⟩, ⟨479, false, (40699/100000)⟩, ⟨269, false, (597009/1000000)⟩, ⟨247, true, (75301/200000)⟩, ⟨467, true, (52343/500000)⟩, ⟨267, true, (169829/1000000)⟩, ⟨136, false, (13529/25000)⟩, ⟨567, true, (8859/62500)⟩, ⟨13, true, (78503/200000)⟩, ⟨136, true, (88777/250000)⟩, ⟨24, true, (421581/1000000)⟩, ⟨679, true, (2149/20000)⟩, ⟨146, true, (43983/250000)⟩, ⟨47, true, (19219/125000)⟩, ⟨56, true, (200687/1000000)⟩, ⟨147, true, (2444/15625)⟩, ⟨367, true, (42277/250000)⟩, ⟨149, true, (101007/1000000)⟩, ⟨478, true, (325711/1000000)⟩, ⟨135, true, (74133/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 30, 32, 34, 36, 37, 39, 40, 41, 49, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 23, 47, 48, 43, 25], ⟨468, true, (128249/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 41, 24, 47, 27, 3], ⟨157, true, (167843/1000000)⟩⟩, ⟨.polynomial 37, [13, 42], ⟨124, true, (88067/125000)⟩⟩, ⟨.polynomial 38, [14, 21], ⟨249, true, (359493/500000)⟩⟩, ⟨.polynomial 39, [15, 44], ⟨134, true, (88067/125000)⟩⟩, ⟨.polynomial 40, [19, 45], ⟨135, true, (370797/500000)⟩⟩, ⟨.polynomial 42, [26, 10, 28], ⟨14, true, (17711/40000)⟩⟩, ⟨.polynomial 55, [62, 11, 5], ⟨15, true, (7869/20000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (7869/20000)⟩, ⟨14, true, (17711/40000)⟩, ⟨135, true, (370797/500000)⟩, ⟨134, true, (88067/125000)⟩, ⟨249, true, (359493/500000)⟩, ⟨124, true, (88067/125000)⟩, ⟨157, true, (167843/1000000)⟩, ⟨468, true, (128249/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [8, 59, 55], ⟨235, true, (7089/20000)⟩⟩, ⟨.polynomial 45, [20, 8, 47], ⟨478, true, (65187/200000)⟩⟩, ⟨.polynomial 46, [69, 4, 25, 1, 45], ⟨123, true, (237417/1000000)⟩⟩, ⟨.polynomial 47, [2, 27, 0, 58, 38], ⟨236, true, (33759/200000)⟩⟩, ⟨.polynomial 5, [61, 28, 7, 59, 39], ⟨346, true, (15599/125000)⟩⟩, ⟨.polynomial 56, [30, 58, 6, 66, 44], ⟨45, true, (40069/200000)⟩⟩, ⟨.polynomial 8, [72, 38, 68, 11, 48], ⟨129, true, (9949/100000)⟩⟩, ⟨.polynomial 11, [9, 55, 61, 17, 28], ⟨157, true, (10493/62500)⟩⟩]
def state46 : List Endpoint := [⟨157, true, (10493/62500)⟩, ⟨129, true, (9949/100000)⟩, ⟨45, true, (40069/200000)⟩, ⟨346, true, (15599/125000)⟩, ⟨236, true, (33759/200000)⟩, ⟨123, true, (237417/1000000)⟩, ⟨478, true, (65187/200000)⟩, ⟨235, true, (7089/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 62, [26, 55, 66, 38, 24], ⟨127, true, (7611/62500)⟩⟩, ⟨.polynomial 13, [13, 58, 2, 59, 46], ⟨149, true, (3159/31250)⟩⟩, ⟨.polynomial 15, [34, 73, 58, 75, 64, 39, 51], ⟨367, true, (847/5000)⟩⟩, ⟨.polynomial 48, [38, 69, 59, 15, 30, 4, 28], ⟨147, true, (39213/250000)⟩⟩, ⟨.polynomial 49, [37, 36, 72, 35, 76, 9, 48], ⟨26, true, (5941/25000)⟩⟩, ⟨.polynomial 50, [7, 37, 65, 36, 77, 15, 49], ⟨56, true, (201503/1000000)⟩⟩, ⟨.polynomial 51, [8, 68, 29, 37, 77, 17, 49], ⟨47, true, (38557/250000)⟩⟩, ⟨.polynomial 57, [1, 69, 37, 38, 78, 39, 50], ⟨67, true, (24507/200000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (24507/200000)⟩, ⟨47, true, (38557/250000)⟩, ⟨56, true, (201503/1000000)⟩, ⟨26, true, (5941/25000)⟩, ⟨147, true, (39213/250000)⟩, ⟨367, true, (847/5000)⟩, ⟨149, true, (3159/31250)⟩, ⟨127, true, (7611/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [18, 80, 16, 11, 39, 68, 59], ⟨146, true, (5511/31250)⟩⟩, ⟨.polynomial 19, [42, 9, 22, 80, 83, 32, 59], ⟨257, true, (49267/250000)⟩⟩, ⟨.polynomial 22, [8, 38, 11, 37, 22, 66, 57], ⟨679, true, (107757/1000000)⟩⟩, ⟨.polynomial 53, [44, 66, 20, 77, 85, 33, 58], ⟨79, true, (5691/50000)⟩⟩, ⟨.polynomial 24, [7, 84, 80], ⟨24, true, (10591/25000)⟩⟩, ⟨.polynomial 26, [6, 1, 35], ⟨49, true, (47641/100000)⟩⟩, ⟨.polynomial 27, [85, 34, 14], ⟨15, true, (78699/200000)⟩⟩, ⟨.polynomial 54, [86, 3, 36], ⟨59, true, (372659/1000000)⟩⟩]
def state48 : List Endpoint := [⟨59, true, (372659/1000000)⟩, ⟨15, true, (78699/200000)⟩, ⟨49, true, (47641/100000)⟩, ⟨24, true, (10591/25000)⟩, ⟨79, true, (5691/50000)⟩, ⟨679, true, (107757/1000000)⟩, ⟨257, true, (49267/250000)⟩, ⟨146, true, (5511/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [36, 8, 72], ⟨16, true, (174071/500000)⟩⟩, ⟨.polynomial 28, [21, 84, 80], ⟨235, true, (70959/200000)⟩⟩, ⟨.polynomial 60, [65, 86, 9], ⟨126, false, (607143/1000000)⟩⟩, ⟨.polynomial 29, [9, 85, 40], ⟨259, true, (455907/1000000)⟩⟩, ⟨.polynomial 30, [19, 48, 76], ⟨126, true, (76921/200000)⟩⟩, ⟨.polynomial 61, [65, 83, 17], ⟨347, false, (626643/1000000)⟩⟩, ⟨.polynomial 31, [25, 19, 49], ⟨347, true, (199439/500000)⟩⟩, ⟨.polynomial 32, [86, 20, 53], ⟨357, true, (25259/62500)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (25259/62500)⟩, ⟨347, true, (199439/500000)⟩, ⟨347, false, (626643/1000000)⟩, ⟨126, true, (76921/200000)⟩, ⟨259, true, (455907/1000000)⟩, ⟨126, false, (607143/1000000)⟩, ⟨235, true, (70959/200000)⟩, ⟨16, true, (174071/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨357, true, (25259/62500)⟩, ⟨347, true, (199439/500000)⟩, ⟨347, false, (626643/1000000)⟩, ⟨126, true, (76921/200000)⟩, ⟨259, true, (455907/1000000)⟩, ⟨126, false, (607143/1000000)⟩, ⟨235, true, (70959/200000)⟩, ⟨16, true, (174071/500000)⟩, ⟨59, true, (372659/1000000)⟩, ⟨15, true, (78699/200000)⟩, ⟨49, true, (47641/100000)⟩, ⟨24, true, (10591/25000)⟩, ⟨79, true, (5691/50000)⟩, ⟨679, true, (107757/1000000)⟩, ⟨146, true, (5511/31250)⟩, ⟨47, true, (38557/250000)⟩, ⟨56, true, (201503/1000000)⟩, ⟨26, true, (5941/25000)⟩, ⟨147, true, (39213/250000)⟩, ⟨367, true, (847/5000)⟩, ⟨149, true, (3159/31250)⟩, ⟨127, true, (7611/62500)⟩, ⟨157, true, (10493/62500)⟩, ⟨129, true, (9949/100000)⟩, ⟨346, true, (15599/125000)⟩, ⟨123, true, (237417/1000000)⟩, ⟨478, true, (65187/200000)⟩, ⟨135, true, (370797/500000)⟩, ⟨249, true, (359493/500000)⟩, ⟨36, true, (303527/1000000)⟩, ⟨17, true, (132607/1000000)⟩, ⟨579, true, (165839/1000000)⟩, ⟨479, true, (104181/500000)⟩, ⟨457, true, (64999/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨24, false, (42029967887537/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 34, 36, 41, 44, 45, 46, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [53, 19, 47], ⟨136, true, (1777/5000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (78699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [46, 61, 65, 19, 12, 30], ⟨469, true, (165977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [47, 62, 66, 20, 11, 7, 52], ⟨569, true, (91109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 28, 67, 33, 66, 4, 37], ⟨567, true, (70943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [47, 59, 21, 34, 3, 39], ⟨136, false, (6753/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 28, 36, 68, 23, 64, 9], ⟨267, true, (170883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 29, 37, 69, 70, 58, 21], ⟨467, true, (20949/200000)⟩⟩]
def state50 : List Endpoint := [⟨467, true, (20949/200000)⟩, ⟨267, true, (170883/1000000)⟩, ⟨136, false, (6753/12500)⟩, ⟨567, true, (70943/500000)⟩, ⟨569, true, (91109/500000)⟩, ⟨469, true, (165977/1000000)⟩, ⟨13, true, (78699/200000)⟩, ⟨136, true, (1777/5000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [47, 39, 20, 70, 19, 68, 36], ⟨247, true, (377343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [47, 23, 12, 68, 46, 32], ⟨269, false, (298293/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [47, 42, 67, 1, 47], ⟨479, false, (50769/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 58, 4, 32, 71, 63, 62], ⟨457, true, (32519/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 59, 5, 33, 40, 32, 9], ⟨479, true, (167/800)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 60, 6, 34, 17, 61, 9], ⟨579, true, (166483/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 27, 71, 7, 79, 21, 75], ⟨17, true, (132773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [50, 33, 68, 16, 71, 49], ⟨357, false, (306769/500000)⟩⟩]
def state51 : List Endpoint := [⟨357, false, (306769/500000)⟩, ⟨17, true, (132773/1000000)⟩, ⟨579, true, (166483/1000000)⟩, ⟨479, true, (167/800)⟩, ⟨457, true, (32519/250000)⟩, ⟨479, false, (50769/125000)⟩, ⟨269, false, (298293/500000)⟩, ⟨247, true, (377343/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 35, 40, 43, 68, 38], ⟨156, true, (235659/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 0, 16, 71, 81, 15], ⟨36, true, (151923/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 1, 17, 72, 24, 43], ⟨236, true, (42263/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 38, 73, 74, 69, 45], ⟨468, true, (32077/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 67, 39, 73, 47, 3], ⟨157, true, (168229/1000000)⟩⟩, ⟨.polynomial 37, [13, 68], ⟨124, true, (140919/200000)⟩⟩, ⟨.polynomial 38, [14, 35], ⟨249, true, (89919/125000)⟩⟩, ⟨.polynomial 39, [15, 70], ⟨134, true, (140919/200000)⟩⟩]
def state52 : List Endpoint := [⟨134, true, (140919/200000)⟩, ⟨249, true, (89919/125000)⟩, ⟨124, true, (140919/200000)⟩, ⟨157, true, (168229/1000000)⟩, ⟨468, true, (32077/250000)⟩, ⟨236, true, (42263/250000)⟩, ⟨36, true, (151923/500000)⟩, ⟨156, true, (235659/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨134, true, (140919/200000)⟩, ⟨249, true, (89919/125000)⟩, ⟨124, true, (140919/200000)⟩, ⟨157, true, (168229/1000000)⟩, ⟨468, true, (32077/250000)⟩, ⟨236, true, (42263/250000)⟩, ⟨36, true, (151923/500000)⟩, ⟨156, true, (235659/1000000)⟩, ⟨17, true, (132773/1000000)⟩, ⟨579, true, (166483/1000000)⟩, ⟨479, true, (167/800)⟩, ⟨457, true, (32519/250000)⟩, ⟨479, false, (50769/125000)⟩, ⟨269, false, (298293/500000)⟩, ⟨247, true, (377343/1000000)⟩, ⟨467, true, (20949/200000)⟩, ⟨267, true, (170883/1000000)⟩, ⟨136, false, (6753/12500)⟩, ⟨567, true, (70943/500000)⟩, ⟨13, true, (78699/200000)⟩, ⟨136, true, (1777/5000)⟩, ⟨24, true, (10591/25000)⟩, ⟨146, true, (5511/31250)⟩, ⟨47, true, (38557/250000)⟩, ⟨56, true, (201503/1000000)⟩, ⟨147, true, (39213/250000)⟩, ⟨149, true, (3159/31250)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 35, 38, 39, 40, 42, 44, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [18, 39], ⟨135, true, (92717/125000)⟩⟩, ⟨.polynomial 42, [24, 9, 26], ⟨14, true, (443853/1000000)⟩⟩, ⟨.polynomial 55, [56, 10, 5], ⟨15, true, (197001/500000)⟩⟩, ⟨.polynomial 44, [8, 53, 49], ⟨235, true, (88763/250000)⟩⟩, ⟨.polynomial 45, [19, 8, 41], ⟨478, true, (326053/1000000)⟩⟩, ⟨.polynomial 46, [63, 4, 24, 1, 40], ⟨123, true, (238099/1000000)⟩⟩, ⟨.polynomial 47, [2, 26, 0, 52, 33], ⟨236, true, (169229/1000000)⟩⟩, ⟨.polynomial 5, [55, 27, 7, 53, 34], ⟨346, true, (124839/1000000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (124839/1000000)⟩, ⟨236, true, (169229/1000000)⟩, ⟨123, true, (238099/1000000)⟩, ⟨478, true, (326053/1000000)⟩, ⟨235, true, (88763/250000)⟩, ⟨15, true, (197001/500000)⟩, ⟨14, true, (443853/1000000)⟩, ⟨135, true, (92717/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [29, 52, 6, 60, 39], ⟨45, true, (200979/1000000)⟩⟩, ⟨.polynomial 8, [66, 35, 62, 11, 43], ⟨129, true, (24877/250000)⟩⟩, ⟨.polynomial 11, [9, 49, 55, 17, 27], ⟨157, true, (84127/500000)⟩⟩, ⟨.polynomial 62, [25, 49, 60, 36, 23], ⟨127, true, (122319/1000000)⟩⟩, ⟨.polynomial 13, [13, 52, 2, 53, 41], ⟨149, true, (20227/200000)⟩⟩, ⟨.polynomial 15, [33, 67, 52, 69, 58, 37, 46], ⟨367, true, (42389/250000)⟩⟩, ⟨.polynomial 48, [36, 63, 53, 15, 29, 4, 27], ⟨147, true, (157099/1000000)⟩⟩, ⟨.polynomial 49, [36, 35, 66, 34, 70, 9, 43], ⟨26, true, (29849/125000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (29849/125000)⟩, ⟨147, true, (157099/1000000)⟩, ⟨367, true, (42389/250000)⟩, ⟨149, true, (20227/200000)⟩, ⟨127, true, (122319/1000000)⟩, ⟨157, true, (84127/500000)⟩, ⟨129, true, (24877/250000)⟩, ⟨45, true, (200979/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 50, [7, 36, 59, 35, 71, 15, 44], ⟨56, true, (40389/200000)⟩⟩, ⟨.polynomial 51, [8, 62, 28, 36, 71, 17, 44], ⟨47, true, (77241/500000)⟩⟩, ⟨.polynomial 57, [1, 63, 36, 37, 72, 38, 45], ⟨67, true, (24567/200000)⟩⟩, ⟨.polynomial 58, [18, 74, 16, 11, 38, 62, 54], ⟨146, true, (17657/100000)⟩⟩, ⟨.polynomial 22, [7, 36, 10, 35, 21, 59, 51], ⟨679, true, (21587/200000)⟩⟩, ⟨.polynomial 53, [42, 59, 19, 70, 78, 31, 52], ⟨79, true, (57097/500000)⟩⟩, ⟨.polynomial 24, [6, 77, 73], ⟨24, true, (53099/125000)⟩⟩, ⟨.polynomial 27, [77, 31, 12], ⟨15, true, (394027/1000000)⟩⟩]
def state55 : List Endpoint := [⟨15, true, (394027/1000000)⟩, ⟨24, true, (53099/125000)⟩, ⟨79, true, (57097/500000)⟩, ⟨679, true, (21587/200000)⟩, ⟨146, true, (17657/100000)⟩, ⟨67, true, (24567/200000)⟩, ⟨47, true, (77241/500000)⟩, ⟨56, true, (40389/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [32, 5, 63], ⟨16, true, (5447/15625)⟩⟩, ⟨.polynomial 28, [18, 75, 71], ⟨235, true, (355229/1000000)⟩⟩, ⟨.polynomial 60, [57, 77, 6], ⟨126, false, (24277/40000)⟩⟩, ⟨.polynomial 30, [15, 43, 66], ⟨126, true, (193101/500000)⟩⟩, ⟨.polynomial 61, [56, 73, 13], ⟨347, false, (156599/250000)⟩⟩, ⟨.polynomial 31, [21, 15, 44], ⟨347, true, (19957/50000)⟩⟩, ⟨.polynomial 32, [76, 16, 48], ⟨357, true, (202221/500000)⟩⟩, ⟨.polynomial 33, [76, 17, 70], ⟨136, true, (88889/250000)⟩⟩]
def state56 : List Endpoint := [⟨136, true, (88889/250000)⟩, ⟨357, true, (202221/500000)⟩, ⟨347, true, (19957/50000)⟩, ⟨347, false, (156599/250000)⟩, ⟨126, true, (193101/500000)⟩, ⟨126, false, (24277/40000)⟩, ⟨235, true, (355229/1000000)⟩, ⟨16, true, (5447/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [8], ⟨13, true, (394027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 25, 88, 39, 87, 2, 44], ⟨567, true, (141963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [69, 80, 17, 40, 1, 61], ⟨136, false, (539741/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 24, 43, 89, 19, 85, 7], ⟨267, true, (85741/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 25, 44, 90, 91, 79, 16], ⟨467, true, (4191/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 46, 15, 91, 14, 89, 38], ⟨247, true, (188913/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [69, 18, 10, 89, 68, 28], ⟨269, false, (298183/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [69, 49, 88, 1, 69], ⟨479, false, (405669/1000000)⟩⟩]
def state57 : List Endpoint := [⟨479, false, (405669/1000000)⟩, ⟨269, false, (298183/500000)⟩, ⟨247, true, (188913/500000)⟩, ⟨467, true, (4191/40000)⟩, ⟨267, true, (85741/500000)⟩, ⟨136, false, (539741/1000000)⟩, ⟨567, true, (141963/1000000)⟩, ⟨13, true, (394027/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨479, false, (405669/1000000)⟩, ⟨269, false, (298183/500000)⟩, ⟨247, true, (188913/500000)⟩, ⟨467, true, (4191/40000)⟩, ⟨267, true, (85741/500000)⟩, ⟨136, false, (539741/1000000)⟩, ⟨567, true, (141963/1000000)⟩, ⟨13, true, (394027/1000000)⟩, ⟨136, true, (88889/250000)⟩, ⟨347, true, (19957/50000)⟩, ⟨347, false, (156599/250000)⟩, ⟨126, false, (24277/40000)⟩, ⟨235, true, (355229/1000000)⟩, ⟨16, true, (5447/15625)⟩, ⟨24, true, (53099/125000)⟩, ⟨679, true, (21587/200000)⟩, ⟨146, true, (17657/100000)⟩, ⟨47, true, (77241/500000)⟩, ⟨56, true, (40389/200000)⟩, ⟨147, true, (157099/1000000)⟩, ⟨367, true, (42389/250000)⟩, ⟨149, true, (20227/200000)⟩, ⟨127, true, (122319/1000000)⟩, ⟨157, true, (84127/500000)⟩, ⟨346, true, (124839/1000000)⟩, ⟨123, true, (238099/1000000)⟩, ⟨478, true, (326053/1000000)⟩, ⟨135, true, (92717/125000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 28, 29, 32, 34, 35, 39, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [11, 39, 4, 22, 52, 44, 43], ⟨457, true, (3253/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 16, 50, 5, 58, 14, 54], ⟨17, true, (6643/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [31, 21, 47, 11, 50, 30], ⟨357, false, (613291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 6, 23, 27, 30, 47, 26], ⟨156, true, (235833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [32, 0, 12, 50, 60, 11], ⟨36, true, (304017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [33, 1, 13, 51, 17, 30], ⟨236, true, (42341/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 26, 52, 53, 48, 32], ⟨468, true, (6417/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 46, 27, 52, 34, 3], ⟨157, true, (168439/1000000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (168439/1000000)⟩, ⟨468, true, (6417/50000)⟩, ⟨236, true, (42341/250000)⟩, ⟨36, true, (304017/1000000)⟩, ⟨156, true, (235833/1000000)⟩, ⟨357, false, (613291/1000000)⟩, ⟨17, true, (6643/50000)⟩, ⟨457, true, (3253/25000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 37, [11, 47], ⟨124, true, (5637/8000)⟩⟩, ⟨.polynomial 38, [12, 24], ⟨249, true, (17989/25000)⟩⟩, ⟨.polynomial 39, [13, 49], ⟨134, true, (5637/8000)⟩⟩, ⟨.polynomial 40, [17, 50], ⟨135, true, (741813/1000000)⟩⟩, ⟨.polynomial 42, [29, 10, 31], ⟨14, true, (444441/1000000)⟩⟩, ⟨.polynomial 55, [67, 11, 5], ⟨15, true, (394299/1000000)⟩⟩, ⟨.polynomial 44, [8, 64, 60], ⟨235, true, (88841/250000)⟩⟩, ⟨.polynomial 45, [18, 8, 52], ⟨478, true, (65223/200000)⟩⟩]
def state59 : List Endpoint := [⟨478, true, (65223/200000)⟩, ⟨235, true, (88841/250000)⟩, ⟨15, true, (394299/1000000)⟩, ⟨14, true, (444441/1000000)⟩, ⟨135, true, (741813/1000000)⟩, ⟨134, true, (5637/8000)⟩, ⟨249, true, (17989/25000)⟩, ⟨124, true, (5637/8000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [74, 4, 23, 1, 51], ⟨123, true, (238463/1000000)⟩⟩, ⟨.polynomial 47, [2, 25, 0, 63, 45], ⟨236, true, (169457/1000000)⟩⟩, ⟨.polynomial 5, [66, 26, 7, 64, 46], ⟨346, true, (1951/15625)⟩⟩, ⟨.polynomial 56, [33, 63, 6, 71, 51], ⟨45, true, (12583/62500)⟩⟩, ⟨.polynomial 8, [77, 41, 73, 11, 54], ⟨129, true, (99517/1000000)⟩⟩, ⟨.polynomial 11, [9, 60, 66, 17, 26], ⟨157, true, (168453/1000000)⟩⟩, ⟨.polynomial 62, [24, 60, 71, 41, 22], ⟨127, true, (15329/125000)⟩⟩, ⟨.polynomial 13, [13, 63, 2, 64, 53], ⟨149, true, (50581/500000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (50581/500000)⟩, ⟨127, true, (15329/125000)⟩, ⟨157, true, (168453/1000000)⟩, ⟨129, true, (99517/1000000)⟩, ⟨45, true, (12583/62500)⟩, ⟨346, true, (1951/15625)⟩, ⟨236, true, (169457/1000000)⟩, ⟨123, true, (238463/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 15, [32, 78, 63, 80, 69, 42, 57], ⟨367, true, (4241/25000)⟩⟩, ⟨.polynomial 48, [41, 74, 64, 15, 28, 4, 26], ⟨147, true, (15723/100000)⟩⟩, ⟨.polynomial 49, [40, 34, 77, 33, 81, 9, 55], ⟨26, true, (239429/1000000)⟩⟩, ⟨.polynomial 50, [7, 35, 70, 34, 82, 15, 56], ⟨56, true, (202187/1000000)⟩⟩, ⟨.polynomial 57, [0, 73, 34, 35, 82, 36, 56], ⟨67, true, (61499/500000)⟩⟩, ⟨.polynomial 58, [17, 84, 15, 10, 36, 72, 64], ⟨146, true, (176689/1000000)⟩⟩, ⟨.polynomial 22, [6, 34, 9, 33, 20, 69, 62], ⟨679, true, (27009/250000)⟩⟩, ⟨.polynomial 27, [85, 29, 9], ⟨15, true, (394313/1000000)⟩⟩]
def state61 : List Endpoint := [⟨15, true, (394313/1000000)⟩, ⟨679, true, (27009/250000)⟩, ⟨146, true, (176689/1000000)⟩, ⟨67, true, (61499/500000)⟩, ⟨56, true, (202187/1000000)⟩, ⟨26, true, (239429/1000000)⟩, ⟨147, true, (15723/100000)⟩, ⟨367, true, (4241/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨15, true, (394313/1000000)⟩, ⟨679, true, (27009/250000)⟩, ⟨146, true, (176689/1000000)⟩, ⟨67, true, (61499/500000)⟩, ⟨56, true, (202187/1000000)⟩, ⟨26, true, (239429/1000000)⟩, ⟨147, true, (15723/100000)⟩, ⟨367, true, (4241/25000)⟩, ⟨149, true, (50581/500000)⟩, ⟨127, true, (15329/125000)⟩, ⟨157, true, (168453/1000000)⟩, ⟨129, true, (99517/1000000)⟩, ⟨346, true, (1951/15625)⟩, ⟨236, true, (169457/1000000)⟩, ⟨123, true, (238463/1000000)⟩, ⟨478, true, (65223/200000)⟩, ⟨135, true, (741813/1000000)⟩, ⟨36, true, (304017/1000000)⟩, ⟨17, true, (6643/50000)⟩, ⟨457, true, (3253/25000)⟩, ⟨467, true, (4191/40000)⟩, ⟨267, true, (85741/500000)⟩, ⟨567, true, (141963/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51762722551/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 27, 30, 31, 35, 36, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 59, [18, 3, 33], ⟨16, true, (174429/500000)⟩⟩, ⟨.polynomial 28, [14, 45, 41], ⟨235, true, (355457/1000000)⟩⟩, ⟨.polynomial 30, [11, 23, 35], ⟨126, true, (193557/500000)⟩⟩, ⟨.polynomial 61, [27, 42, 9], ⟨347, false, (125253/200000)⟩⟩, ⟨.polynomial 31, [16, 11, 24], ⟨347, true, (399279/1000000)⟩⟩, ⟨.polynomial 32, [45, 12, 27], ⟨357, true, (404603/1000000)⟩⟩, ⟨.polynomial 33, [45, 13, 39], ⟨136, true, (8891/25000)⟩⟩, ⟨.polynomial 36, [7], ⟨13, true, (394313/1000000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (394313/1000000)⟩, ⟨136, true, (8891/25000)⟩, ⟨357, true, (404603/1000000)⟩, ⟨347, true, (399279/1000000)⟩, ⟨347, false, (125253/200000)⟩, ⟨126, true, (193557/500000)⟩, ⟨235, true, (355457/1000000)⟩, ⟨16, true, (174429/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [39, 20, 56, 25, 55, 2, 27], ⟨567, true, (71003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [39, 49, 13, 26, 1, 32], ⟨136, false, (539469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 20, 28, 57, 15, 54, 7], ⟨267, true, (171817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 21, 29, 58, 59, 48, 13], ⟨467, true, (13099/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 14, 9, 57, 38, 23], ⟨269, false, (298123/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 14, 56, 2, 63, 12, 59], ⟨17, true, (132907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [38, 20, 53, 9, 56, 37], ⟨357, false, (15329/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 3, 22, 27, 31, 53, 25], ⟨156, true, (235927/1000000)⟩⟩]
def state63 : List Endpoint := [⟨156, true, (235927/1000000)⟩, ⟨357, false, (15329/25000)⟩, ⟨17, true, (132907/1000000)⟩, ⟨269, false, (298123/500000)⟩, ⟨467, true, (13099/125000)⟩, ⟨267, true, (171817/1000000)⟩, ⟨136, false, (539469/1000000)⟩, ⟨567, true, (71003/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [39, 0, 9, 56, 14, 30], ⟨236, true, (169529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 8, 24, 57, 58, 53, 32], ⟨468, true, (128357/1000000)⟩⟩, ⟨.polynomial 37, [6, 51], ⟨124, true, (352321/500000)⟩⟩, ⟨.polynomial 38, [7, 20], ⟨249, true, (359839/500000)⟩⟩, ⟨.polynomial 39, [8, 53], ⟨134, true, (352321/500000)⟩⟩, ⟨.polynomial 40, [12, 54], ⟨135, true, (23183/31250)⟩⟩, ⟨.polynomial 44, [5, 66, 62], ⟨235, true, (355529/1000000)⟩⟩, ⟨.polynomial 45, [11, 5, 55], ⟨478, true, (326149/1000000)⟩⟩]
def state64 : List Endpoint := [⟨478, true, (326149/1000000)⟩, ⟨235, true, (355529/1000000)⟩, ⟨135, true, (23183/31250)⟩, ⟨134, true, (352321/500000)⟩, ⟨249, true, (359839/500000)⟩, ⟨124, true, (352321/500000)⟩, ⟨468, true, (128357/1000000)⟩, ⟨236, true, (169529/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨478, true, (326149/1000000)⟩, ⟨235, true, (355529/1000000)⟩, ⟨135, true, (23183/31250)⟩, ⟨134, true, (352321/500000)⟩, ⟨249, true, (359839/500000)⟩, ⟨124, true, (352321/500000)⟩, ⟨156, true, (235927/1000000)⟩, ⟨17, true, (132907/1000000)⟩, ⟨467, true, (13099/125000)⟩, ⟨267, true, (171817/1000000)⟩, ⟨136, false, (539469/1000000)⟩, ⟨567, true, (71003/500000)⟩, ⟨13, true, (394313/1000000)⟩, ⟨136, true, (8891/25000)⟩, ⟨56, true, (202187/1000000)⟩, ⟨149, true, (50581/500000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (646383/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 8, 10, 12, 13, 14, 15, 16, 17, 28, 32, 47, 49, 51, 52, 53, 54, 57, 58, 59, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [35, 2, 12, 1, 21], ⟨123, true, (119329/500000)⟩⟩, ⟨.polynomial 47, [2, 14, 0, 27, 17], ⟨236, true, (169579/1000000)⟩⟩, ⟨.polynomial 8, [36, 17, 32, 7, 22], ⟨129, true, (99523/1000000)⟩⟩, ⟨.polynomial 11, [5, 25, 28, 9, 13], ⟨157, true, (168561/1000000)⟩⟩, ⟨.polynomial 13, [8, 27, 1, 28, 21], ⟨149, true, (101177/1000000)⟩⟩, ⟨.polynomial 15, [18, 36, 27, 38, 30, 19, 24], ⟨367, true, (84843/500000)⟩⟩, ⟨.polynomial 22, [1, 15, 3, 14, 10, 28, 24], ⟨679, true, (108093/1000000)⟩⟩, ⟨.polynomial 27, [38, 14, 3], ⟨15, true, (98617/250000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (98617/250000)⟩, ⟨679, true, (108093/1000000)⟩, ⟨367, true, (84843/500000)⟩, ⟨149, true, (101177/1000000)⟩, ⟨157, true, (168561/1000000)⟩, ⟨129, true, (99523/1000000)⟩, ⟨236, true, (169579/1000000)⟩, ⟨123, true, (119329/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 28, [6, 37, 34], ⟨235, true, (355579/1000000)⟩⟩, ⟨.polynomial 63, [18, 37, 2], ⟨269, true, (37291/100000)⟩⟩, ⟨.polynomial 32, [36, 4, 21], ⟨357, true, (101173/250000)⟩⟩, ⟨.polynomial 33, [36, 5, 33], ⟨136, true, (177843/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨13, true, (98617/250000)⟩⟩, ⟨.polynomial 64, [16], ⟨145, false, (147679/500000)⟩⟩, ⟨.polynomial 65, [16], ⟨345, false, (8067/31250)⟩⟩]
def state66 : List Endpoint := [⟨345, false, (8067/31250)⟩, ⟨145, false, (147679/500000)⟩, ⟨13, true, (98617/250000)⟩, ⟨136, true, (177843/500000)⟩, ⟨357, true, (101173/250000)⟩, ⟨269, true, (37291/100000)⟩, ⟨235, true, (355579/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-98617/250000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-355579/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-359839/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-23183/31250),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-352321/500000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-352321/500000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-177843/500000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-326149/1000000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-37291/100000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-101173/250000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (98617/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((98617/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (355579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((355579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (359839/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((359839/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (8067/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((8067/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (352321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((352321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (147679/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((147679/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (177843/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((177843/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (326149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((326149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (37291/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((37291/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (101173/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((101173/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(213221/500000)), ((31/251),(130229/250000)), ((328797/500000),(220/251)), ((615159/1000000),(220/251)), ((328797/500000),(220/251)), ((615159/1000000),(220/251)), ((99283/200000),(156699/200000)), ((46613/125000),(85757/125000)), ((43301/200000),(471803/1000000)), ((89223/200000),(705171/1000000)), ((3247/4000),1), ((31/251),(23011/50000)), ((31/251),(11827/31250)), ((193853/250000),1)]

def box0 : Box := [((31/251),(213221/500000)), ((31/251),(130229/250000)), ((646383/1000000),(220/251)), ((614429/1000000),(220/251)), ((327881/500000),(220/251)), ((609963/1000000),(220/251)), ((244473/500000),(156699/200000)), ((33369/100000),(10739/15625)), ((43301/200000),(7436/15625)), ((89223/200000),(352757/500000)), ((160463/200000),1), ((31/251),(461001/1000000)), ((31/251),(190299/500000)), ((387563/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(213221/500000)⟩, ⟨1,1,false,(130229/250000)⟩, ⟨2,12,false,(190299/500000)⟩, ⟨2,13,true,(387563/500000)⟩, ⟨3,10,true,(160463/200000)⟩, ⟨4,4,true,(327881/500000)⟩, ⟨5,3,true,(305313/500000)⟩, ⟨6,3,true,(614429/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(213221/500000)), ((31/251),(130229/250000)), ((327881/500000),(220/251)), ((614429/1000000),(220/251)), ((327881/500000),(220/251)), ((614429/1000000),(220/251)), ((99283/200000),(156699/200000)), ((364347/1000000),(85757/125000)), ((43301/200000),(471803/1000000)), ((89223/200000),(352757/500000)), ((160463/200000),1), ((31/251),(23011/50000)), ((31/251),(378729/1000000)), ((387563/500000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(364347/1000000)⟩, ⟨8,11,false,(23011/50000)⟩, ⟨9,7,false,(85757/125000)⟩, ⟨10,6,true,(99283/200000)⟩, ⟨11,8,false,(471803/1000000)⟩, ⟨12,5,true,(614429/1000000)⟩, ⟨13,2,true,(327881/500000)⟩, ⟨2,12,false,(378729/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(213221/500000)), ((31/251),(130229/250000)), ((328683/500000),(220/251)), ((153767/250000),(220/251)), ((328683/500000),(220/251)), ((153767/250000),(220/251)), ((99283/200000),(156699/200000)), ((46459/125000),(85757/125000)), ((43301/200000),(471803/1000000)), ((89223/200000),(705171/1000000)), ((202593/250000),1), ((31/251),(23011/50000)), ((31/251),(11827/31250)), ((387563/500000),1)]
def cutGroup2 : List Cut := [⟨3,10,true,(202593/250000)⟩, ⟨4,4,true,(328683/500000)⟩, ⟨6,3,true,(153767/250000)⟩, ⟨7,7,true,(46459/125000)⟩, ⟨14,9,false,(705171/1000000)⟩, ⟨12,5,true,(153767/250000)⟩, ⟨13,2,true,(328683/500000)⟩, ⟨2,12,false,(11827/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,10,true,(3247/4000)⟩, ⟨4,4,true,(328797/500000)⟩, ⟨6,3,true,(615159/1000000)⟩, ⟨15,13,true,(193853/250000)⟩, ⟨7,7,true,(46613/125000)⟩, ⟨12,5,true,(615159/1000000)⟩, ⟨13,2,true,(328797/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmpp
