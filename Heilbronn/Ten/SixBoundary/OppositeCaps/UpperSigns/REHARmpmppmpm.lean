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

/-! The scalar contradiction of the RE/HA route Rmpmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmpm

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

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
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

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26007627453/31500500000))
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
    cap_seed hs (3,4,5) true (232313/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((232313/500000))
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
    cap_seed hs (0,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26007627453/31500500000))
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
    cap_seed hs (0,3,8) true (135664239/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((135664239/251000000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21586590322219/62750000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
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
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 0 2 4 7
def clause : Clause := [[(-1,[24, 678]), (1,[247, 68]), (-1,[47, 268]), (-1,[27, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 45, 26], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 46, 23], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [70, 48, 68, 52, 16], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [70, 45, 69, 46, 9], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [50, 44, 48, 46, 9], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [73, 38, 68, 53, 17], ⟨235, true, (2703/25000)⟩⟩, ⟨.polynomial 6, [70, 40, 69, 43, 9], ⟨36, true, (88009/500000)⟩⟩, ⟨.polynomial 7, [4, 43, 55, 45, 7], ⟨234, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨36, true, (88009/500000)⟩, ⟨235, true, (2703/25000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [5, 44, 56, 46, 15], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 8, [69, 54, 68, 55, 23], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [69, 53, 68, 55, 24], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [74, 40, 72, 45, 14], ⟨56, true, (70961/500000)⟩⟩, ⟨.polynomial 11, [75, 33, 68, 47, 21], ⟨357, true, (943/6250)⟩⟩, ⟨.polynomial 12, [79, 38, 65, 59, 24], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 13, [57, 34, 0, 41, 18], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [47, 71, 33, 78, 46, 3, 24], ⟨367, true, (4211/31250)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (4211/31250)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (943/6250)⟩, ⟨56, true, (70961/500000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [63, 67, 43, 81, 59, 72, 20], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 16, [7, 57, 35, 60, 41, 3, 15], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 17, [85, 52, 63, 81, 77, 12, 21], ⟨26, true, (184647/1000000)⟩⟩, ⟨.polynomial 18, [64, 6, 43, 13, 63, 53, 22], ⟨267, true, (53843/500000)⟩⟩, ⟨.polynomial 19, [14, 9, 54, 63, 69, 47, 21], ⟨256, true, (52911/500000)⟩⟩, ⟨.polynomial 20, [88, 42, 67, 77, 87, 49, 32], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 21, [66, 39, 62, 12, 65, 40, 21], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 22, [8, 3, 9, 47, 66, 41, 29], ⟨679, true, (19191/200000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (19191/200000)⟩, ⟨479, true, (18589/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨256, true, (52911/500000)⟩, ⟨267, true, (53843/500000)⟩, ⟨26, true, (184647/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨47, true, (131659/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [5, 83, 69], ⟨24, true, (370647/1000000)⟩⟩, ⟨.polynomial 24, [18, 84, 62], ⟨34, true, (181009/500000)⟩⟩, ⟨.polynomial 25, [9, 79, 8], ⟨14, true, (69777/200000)⟩⟩, ⟨.polynomial 26, [10, 78, 4], ⟨49, true, (373371/1000000)⟩⟩, ⟨.polynomial 27, [73, 7, 57], ⟨245, true, (145911/500000)⟩⟩, ⟨.polynomial 28, [7, 69, 48], ⟨259, true, (317659/1000000)⟩⟩, ⟨.polynomial 29, [25, 10, 48], ⟨126, true, (12157/40000)⟩⟩, ⟨.polynomial 30, [11, 71, 7], ⟨269, true, (296641/1000000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (296641/1000000)⟩, ⟨126, true, (12157/40000)⟩, ⟨259, true, (317659/1000000)⟩, ⟨245, true, (145911/500000)⟩, ⟨49, true, (373371/1000000)⟩, ⟨14, true, (69777/200000)⟩, ⟨34, true, (181009/500000)⟩, ⟨24, true, (370647/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [63, 16, 50], ⟨136, true, (20047/62500)⟩⟩, ⟨.polynomial 32, [25], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 33, [91], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 34, [74], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [50, 81, 95, 17, 102, 42], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [51, 82, 96, 18, 33, 42], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [52, 83, 97, 19, 3, 4, 40], ⟨136, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [53, 84, 98, 20, 12, 85], ⟨146, true, (70281/500000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (70281/500000)⟩, ⟨136, false, (147021/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨136, true, (20047/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (70281/500000)⟩, ⟨136, false, (147021/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨136, true, (20047/62500)⟩, ⟨269, true, (296641/1000000)⟩, ⟨126, true, (12157/40000)⟩, ⟨259, true, (317659/1000000)⟩, ⟨245, true, (145911/500000)⟩, ⟨49, true, (373371/1000000)⟩, ⟨34, true, (181009/500000)⟩, ⟨24, true, (370647/1000000)⟩, ⟨679, true, (19191/200000)⟩, ⟨479, true, (18589/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨256, true, (52911/500000)⟩, ⟨26, true, (184647/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨36, true, (88009/500000)⟩, ⟨235, true, (2703/25000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 31, 32, 33, 34, 36, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 63, 67, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 88, 91, 92, 93, 94, 95, 96, 97, 99, 102, 103, 106, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [42, 62, 72, 19, 12, 61], ⟨469, true, (143863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [43, 63, 73, 20, 70, 11, 50], ⟨569, true, (148349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [43, 58, 74, 28, 73, 56, 53], ⟨156, true, (1171/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [42, 23, 70, 24, 79, 28, 9], ⟨237, true, (48713/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [43, 24, 71, 25, 73, 53, 50], ⟨579, true, (24737/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, false⟩, [42, 52, 72, 75, 79, 10], ⟨37, true, (57377/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 53, 73, 76, 19, 64, 63], ⟨347, true, (43647/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [44, 54, 74, 77, 33, 60, 14], ⟨367, true, (136791/1000000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (136791/1000000)⟩, ⟨347, true, (43647/125000)⟩, ⟨37, true, (57377/500000)⟩, ⟨579, true, (24737/200000)⟩, ⟨237, true, (48713/500000)⟩, ⟨156, true, (1171/6250)⟩, ⟨569, true, (148349/1000000)⟩, ⟨469, true, (143863/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [44, 3, 73, 78, 22, 19, 69], ⟨247, true, (72653/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [45, 4, 74, 79, 28, 27, 17], ⟨267, true, (73741/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [46, 5, 75, 80, 82, 60, 9], ⟨467, true, (100167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 11, 20, 73, 75, 66, 35], ⟨368, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [45, 28, 71, 3, 75, 35], ⟨127, true, (113921/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 58, 3, 0, 24, 64, 63], ⟨457, true, (1037/8000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [17, 59, 4, 1, 77, 14], ⟨147, true, (8021/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 60, 5, 2, 76, 37, 14], ⟨479, true, (4861/25000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (4861/25000)⟩, ⟨147, true, (8021/62500)⟩, ⟨457, true, (1037/8000)⟩, ⟨127, true, (113921/1000000)⟩, ⟨368, true, (47547/500000)⟩, ⟨467, true, (100167/1000000)⟩, ⟨267, true, (73741/500000)⟩, ⟨247, true, (72653/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 61, 6, 3, 26, 62, 14], ⟨579, true, (136331/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [19, 32, 76, 7, 92, 85, 83], ⟨17, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [50, 68, 71, 74, 12, 39, 88], ⟨67, true, (26273/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 69, 72, 75, 15, 10, 36], ⟨267, true, (9843/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 20, 27, 76, 96, 34, 95], ⟨26, true, (48651/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 6, 73, 14, 97, 35, 96], ⟨27, true, (122459/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [23, 67, 14, 74, 79, 22], ⟨147, true, (65989/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [24, 68, 15, 75, 77, 20], ⟨157, true, (114293/1000000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (114293/1000000)⟩, ⟨147, true, (65989/500000)⟩, ⟨27, true, (122459/1000000)⟩, ⟨26, true, (48651/250000)⟩, ⟨267, true, (9843/62500)⟩, ⟨67, true, (26273/250000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (136331/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨157, true, (114293/1000000)⟩, ⟨147, true, (65989/500000)⟩, ⟨27, true, (122459/1000000)⟩, ⟨26, true, (48651/250000)⟩, ⟨267, true, (9843/62500)⟩, ⟨67, true, (26273/250000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (136331/1000000)⟩, ⟨479, true, (4861/25000)⟩, ⟨457, true, (1037/8000)⟩, ⟨368, true, (47547/500000)⟩, ⟨467, true, (100167/1000000)⟩, ⟨247, true, (72653/200000)⟩, ⟨367, true, (136791/1000000)⟩, ⟨156, true, (1171/6250)⟩, ⟨569, true, (148349/1000000)⟩, ⟨136, false, (147021/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨679, true, (19191/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (2703/25000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 21, 22, 25, 26, 27, 28, 29, 39, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 90, 94, 96, 97, 98, 99, 100] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [11, 44], ⟨124, true, (700017/1000000)⟩⟩, ⟨.polynomial 36, [12, 22], ⟨249, true, (175743/250000)⟩⟩, ⟨.polynomial 37, [13, 46], ⟨134, true, (700017/1000000)⟩⟩, ⟨.polynomial 38, [6, 65, 61], ⟨24, true, (95151/250000)⟩⟩, ⟨.polynomial 39, [26, 10, 5], ⟨14, true, (6004/15625)⟩⟩, ⟨.polynomial 40, [66, 11, 5], ⟨15, true, (40989/125000)⟩⟩, ⟨.polynomial 41, [12, 11, 50], ⟨16, true, (318711/1000000)⟩⟩, ⟨.polynomial 42, [39, 63, 15], ⟨247, false, (117811/200000)⟩⟩]
def state8 : List Endpoint := [⟨247, false, (117811/200000)⟩, ⟨16, true, (318711/1000000)⟩, ⟨15, true, (40989/125000)⟩, ⟨14, true, (6004/15625)⟩, ⟨24, true, (95151/250000)⟩, ⟨134, true, (700017/1000000)⟩, ⟨249, true, (175743/250000)⟩, ⟨124, true, (700017/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [58, 21, 52], ⟨136, true, (322791/1000000)⟩⟩, ⟨.polynomial 44, [75, 7, 36, 34, 50], ⟨239, true, (55441/500000)⟩⟩, ⟨.polynomial 3, [6, 34, 75, 8, 43], ⟨29, true, (29199/250000)⟩⟩, ⟨.polynomial 4, [10, 67, 23, 35, 43], ⟨127, true, (114559/1000000)⟩⟩, ⟨.polynomial 45, [78, 9, 32, 37, 52], ⟨123, true, (115193/1000000)⟩⟩, ⟨.polynomial 7, [0, 66, 72, 10, 41], ⟨234, true, (27469/250000)⟩⟩, ⟨.polynomial 7, [1, 67, 73, 11, 48], ⟨138, true, (14359/125000)⟩⟩, ⟨.polynomial 46, [67, 25, 66, 0, 31], ⟨358, true, (3273/31250)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (3273/31250)⟩, ⟨138, true, (14359/125000)⟩, ⟨234, true, (27469/250000)⟩, ⟨123, true, (115193/1000000)⟩, ⟨127, true, (114559/1000000)⟩, ⟨29, true, (29199/250000)⟩, ⟨239, true, (55441/500000)⟩, ⟨136, true, (322791/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [11, 74, 78, 15, 57], ⟨146, true, (146141/1000000)⟩⟩, ⟨.polynomial 47, [81, 66, 11, 72, 36], ⟨45, true, (109299/500000)⟩⟩, ⟨.polynomial 48, [82, 32, 12, 69, 37], ⟨56, true, (181419/1000000)⟩⟩, ⟨.polynomial 12, [84, 42, 79, 18, 57], ⟨129, true, (49263/500000)⟩⟩, ⟨.polynomial 49, [40, 43, 80, 17, 58], ⟨139, true, (15333/125000)⟩⟩, ⟨.polynomial 50, [18, 66, 0, 70, 40], ⟨149, true, (22261/200000)⟩⟩, ⟨.polynomial 14, [13, 83, 66, 86, 72, 3, 58], ⟨367, true, (146489/1000000)⟩⟩, ⟨.polynomial 51, [43, 81, 14, 19, 16, 9, 56], ⟨36, true, (209723/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (209723/1000000)⟩, ⟨367, true, (146489/1000000)⟩, ⟨149, true, (22261/200000)⟩, ⟨139, true, (15333/125000)⟩, ⟨129, true, (49263/500000)⟩, ⟨56, true, (181419/1000000)⟩, ⟨45, true, (109299/500000)⟩, ⟨146, true, (146141/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [7, 80, 68, 22, 35, 4, 41], ⟨147, true, (141841/1000000)⟩⟩, ⟨.polynomial 17, [21, 76, 83, 89, 87, 51, 56], ⟨26, true, (25623/125000)⟩⟩, ⟨.polynomial 52, [8, 76, 35, 46, 87, 23, 45], ⟨47, true, (168649/1000000)⟩⟩, ⟨.polynomial 53, [13, 42, 25, 78, 17, 75, 56], ⟨256, true, (13927/125000)⟩⟩, ⟨.polynomial 54, [24, 35, 26, 89, 17, 37, 65], ⟨257, true, (10023/62500)⟩⟩, ⟨.polynomial 22, [7, 33, 9, 40, 27, 73, 62], ⟨679, true, (105847/1000000)⟩⟩, ⟨.polynomial 55, [26, 72, 3, 87, 32, 76, 22], ⟨68, true, (106049/1000000)⟩⟩, ⟨.polynomial 56, [27, 74, 26, 87, 96, 39, 64], ⟨79, true, (50893/500000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (50893/500000)⟩, ⟨68, true, (106049/1000000)⟩, ⟨679, true, (105847/1000000)⟩, ⟨257, true, (10023/62500)⟩, ⟨256, true, (13927/125000)⟩, ⟨47, true, (168649/1000000)⟩, ⟨26, true, (25623/125000)⟩, ⟨147, true, (141841/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨79, true, (50893/500000)⟩, ⟨68, true, (106049/1000000)⟩, ⟨679, true, (105847/1000000)⟩, ⟨257, true, (10023/62500)⟩, ⟨256, true, (13927/125000)⟩, ⟨47, true, (168649/1000000)⟩, ⟨26, true, (25623/125000)⟩, ⟨147, true, (141841/1000000)⟩, ⟨36, true, (209723/1000000)⟩, ⟨367, true, (146489/1000000)⟩, ⟨149, true, (22261/200000)⟩, ⟨129, true, (49263/500000)⟩, ⟨358, true, (3273/31250)⟩, ⟨138, true, (14359/125000)⟩, ⟨234, true, (27469/250000)⟩, ⟨123, true, (115193/1000000)⟩, ⟨127, true, (114559/1000000)⟩, ⟨29, true, (29199/250000)⟩, ⟨15, true, (40989/125000)⟩, ⟨134, true, (700017/1000000)⟩, ⟨249, true, (175743/250000)⟩, ⟨124, true, (700017/1000000)⟩, ⟨157, true, (114293/1000000)⟩, ⟨267, true, (9843/62500)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (136331/1000000)⟩, ⟨479, true, (4861/25000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21, 26, 29, 30, 31, 32, 36, 38, 39, 40, 50, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [6, 61, 57], ⟨24, true, (48873/125000)⟩⟩, ⟨.polynomial 25, [6, 25, 8], ⟨14, true, (431109/1000000)⟩⟩, ⟨.polynomial 57, [63, 3, 49], ⟨48, true, (292049/1000000)⟩⟩, ⟨.polynomial 26, [8, 3, 29], ⟨49, true, (3719/8000)⟩⟩, ⟨.polynomial 58, [64, 4, 29], ⟨59, true, (331117/1000000)⟩⟩, ⟨.polynomial 27, [62, 9, 54], ⟨245, true, (37177/125000)⟩⟩, ⟨.polynomial 28, [9, 62, 31], ⟨259, true, (389699/1000000)⟩⟩, ⟨.polynomial 29, [23, 30, 52], ⟨126, true, (365047/1000000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (365047/1000000)⟩, ⟨259, true, (389699/1000000)⟩, ⟨245, true, (37177/125000)⟩, ⟨59, true, (331117/1000000)⟩, ⟨49, true, (3719/8000)⟩, ⟨48, true, (292049/1000000)⟩, ⟨14, true, (431109/1000000)⟩, ⟨24, true, (48873/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [31, 64, 10], ⟨269, true, (71267/200000)⟩⟩, ⟨.polynomial 31, [60, 18, 54], ⟨136, true, (332489/1000000)⟩⟩, ⟨.polynomial 33, [28], ⟨13, true, (40989/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 68, 72, 17, 0, 26, 42], ⟨136, false, (580499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [54, 69, 73, 18, 10, 33], ⟨146, true, (19057/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 70, 74, 19, 9, 33], ⟨469, true, (31481/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 71, 75, 20, 9, 7, 62], ⟨569, true, (165083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 70, 76, 23, 33, 68, 65], ⟨156, true, (38573/200000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (38573/200000)⟩, ⟨569, true, (165083/1000000)⟩, ⟨469, true, (31481/200000)⟩, ⟨146, true, (19057/125000)⟩, ⟨136, false, (580499/1000000)⟩, ⟨13, true, (40989/125000)⟩, ⟨136, true, (332489/1000000)⟩, ⟨269, true, (71267/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [55, 23, 40, 21, 81, 30, 31], ⟨237, true, (100673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 24, 41, 22, 12, 65, 63], ⟨579, true, (68927/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [55, 40, 42, 78, 26, 70, 8], ⟨367, true, (1837/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 1, 19, 79, 18, 13, 39], ⟨247, true, (374107/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [56, 2, 20, 80, 26, 24, 11], ⟨267, true, (165471/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 3, 21, 81, 82, 70, 7], ⟨467, true, (4083/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [56, 9, 14, 79, 55, 33], ⟨269, false, (77573/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [57, 10, 15, 80, 37, 42], ⟨346, true, (46693/500000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (46693/500000)⟩, ⟨269, false, (77573/125000)⟩, ⟨467, true, (4083/40000)⟩, ⟨267, true, (165471/1000000)⟩, ⟨247, true, (374107/1000000)⟩, ⟨367, true, (1837/12500)⟩, ⟨579, true, (68927/500000)⟩, ⟨237, true, (100673/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 11, 16, 81, 82, 78, 37], ⟨368, true, (2383/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 51, 81, 5, 89, 23, 84], ⟨17, true, (64437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [59, 52, 82, 6, 47, 37], ⟨127, true, (14541/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [60, 53, 83, 7, 60], ⟨479, false, (102347/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [55, 73, 7, 1, 22, 78, 77], ⟨457, true, (2052/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [56, 74, 8, 2, 49, 39, 15], ⟨479, true, (207511/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [57, 75, 9, 3, 23, 76, 15], ⟨579, true, (75159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [63, 80, 83, 7, 20, 29, 49], ⟨16, true, (43571/125000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (43571/125000)⟩, ⟨579, true, (75159/500000)⟩, ⟨479, true, (207511/1000000)⟩, ⟨457, true, (2052/15625)⟩, ⟨479, false, (102347/250000)⟩, ⟨127, true, (14541/125000)⟩, ⟨17, true, (64437/500000)⟩, ⟨368, true, (2383/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [64, 81, 84, 8, 15, 12, 35], ⟨267, true, (83701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 20, 23, 9, 98, 32, 97], ⟨26, true, (206037/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 79, 15, 85, 87, 18], ⟨157, true, (29167/250000)⟩⟩, ⟨.polynomial 35, [13, 80], ⟨124, true, (28077/40000)⟩⟩, ⟨.polynomial 36, [14, 38], ⟨249, true, (178693/250000)⟩⟩, ⟨.polynomial 37, [15, 82], ⟨134, true, (28077/40000)⟩⟩, ⟨.polynomial 38, [4, 99, 95], ⟨24, true, (392037/1000000)⟩⟩, ⟨.polynomial 39, [44, 13, 46], ⟨14, true, (109841/250000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (109841/250000)⟩, ⟨24, true, (392037/1000000)⟩, ⟨134, true, (28077/40000)⟩, ⟨249, true, (178693/250000)⟩, ⟨124, true, (28077/40000)⟩, ⟨157, true, (29167/250000)⟩, ⟨26, true, (206037/1000000)⟩, ⟨267, true, (83701/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨14, true, (109841/250000)⟩, ⟨24, true, (392037/1000000)⟩, ⟨134, true, (28077/40000)⟩, ⟨249, true, (178693/250000)⟩, ⟨124, true, (28077/40000)⟩, ⟨157, true, (29167/250000)⟩, ⟨267, true, (83701/500000)⟩, ⟨16, true, (43571/125000)⟩, ⟨579, true, (75159/500000)⟩, ⟨479, true, (207511/1000000)⟩, ⟨457, true, (2052/15625)⟩, ⟨479, false, (102347/250000)⟩, ⟨17, true, (64437/500000)⟩, ⟨368, true, (2383/25000)⟩, ⟨346, true, (46693/500000)⟩, ⟨269, false, (77573/125000)⟩, ⟨467, true, (4083/40000)⟩, ⟨247, true, (374107/1000000)⟩, ⟨367, true, (1837/12500)⟩, ⟨156, true, (38573/200000)⟩, ⟨569, true, (165083/1000000)⟩, ⟨136, false, (580499/1000000)⟩, ⟨13, true, (40989/125000)⟩, ⟨48, true, (292049/1000000)⟩, ⟨147, true, (141841/1000000)⟩, ⟨149, true, (22261/200000)⟩, ⟨129, true, (49263/500000)⟩, ⟨358, true, (3273/31250)⟩, ⟨234, true, (27469/250000)⟩, ⟨29, true, (29199/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 24, 25, 28, 29, 37, 47, 50, 51, 52, 54, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [61, 12, 5], ⟨15, true, (169271/500000)⟩⟩, ⟨.polynomial 42, [36, 58, 10], ⟨247, false, (35999/62500)⟩⟩, ⟨.polynomial 59, [16, 56, 53], ⟨345, true, (139693/500000)⟩⟩, ⟨.polynomial 43, [56, 21, 50], ⟨136, true, (2081/6250)⟩⟩, ⟨.polynomial 60, [20, 53, 49], ⟨478, true, (11523/40000)⟩⟩, ⟨.polynomial 44, [71, 8, 34, 33, 49], ⟨239, true, (114937/1000000)⟩⟩, ⟨.polynomial 3, [7, 32, 71, 9, 42], ⟨29, true, (119909/1000000)⟩⟩, ⟨.polynomial 45, [73, 9, 29, 35, 50], ⟨123, true, (613/5000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (613/5000)⟩, ⟨29, true, (119909/1000000)⟩, ⟨239, true, (114937/1000000)⟩, ⟨478, true, (11523/40000)⟩, ⟨136, true, (2081/6250)⟩, ⟨345, true, (139693/500000)⟩, ⟨247, false, (35999/62500)⟩, ⟨15, true, (169271/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 5, [74, 35, 72, 67, 50], ⟨235, true, (5507/50000)⟩⟩, ⟨.polynomial 7, [1, 65, 68, 11, 40], ⟨234, true, (111131/1000000)⟩⟩, ⟨.polynomial 7, [2, 66, 69, 12, 47], ⟨138, true, (14523/125000)⟩⟩, ⟨.polynomial 46, [66, 24, 65, 0, 32], ⟨358, true, (106523/1000000)⟩⟩, ⟨.polynomial 8, [12, 70, 74, 16, 56], ⟨146, true, (6153/40000)⟩⟩, ⟨.polynomial 61, [3, 0, 71, 15, 49], ⟨346, true, (4699/50000)⟩⟩, ⟨.polynomial 47, [78, 66, 13, 11, 44], ⟨45, true, (55723/250000)⟩⟩, ⟨.polynomial 48, [79, 34, 14, 69, 45], ⟨56, true, (93439/500000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (93439/500000)⟩, ⟨45, true, (55723/250000)⟩, ⟨346, true, (4699/50000)⟩, ⟨146, true, (6153/40000)⟩, ⟨358, true, (106523/1000000)⟩, ⟨138, true, (14523/125000)⟩, ⟨234, true, (111131/1000000)⟩, ⟨235, true, (5507/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [81, 41, 76, 20, 57], ⟨129, true, (2511/25000)⟩⟩, ⟨.polynomial 49, [39, 42, 77, 19, 58], ⟨139, true, (33791/250000)⟩⟩, ⟨.polynomial 50, [20, 66, 0, 70, 48], ⟨149, true, (28423/250000)⟩⟩, ⟨.polynomial 62, [36, 65, 76, 43, 30], ⟨127, true, (117207/1000000)⟩⟩, ⟨.polynomial 14, [16, 81, 67, 84, 73, 4, 59], ⟨367, true, (148691/1000000)⟩⟩, ⟨.polynomial 51, [43, 79, 17, 22, 28, 11, 57], ⟨36, true, (227913/1000000)⟩⟩, ⟨.polynomial 63, [44, 39, 75, 23, 34, 12, 58], ⟨37, true, (24737/125000)⟩⟩, ⟨.polynomial 16, [10, 80, 70, 26, 39, 6, 38], ⟨147, true, (146687/1000000)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (146687/1000000)⟩, ⟨37, true, (24737/125000)⟩, ⟨36, true, (227913/1000000)⟩, ⟨367, true, (148691/1000000)⟩, ⟨127, true, (117207/1000000)⟩, ⟨149, true, (28423/250000)⟩, ⟨139, true, (33791/250000)⟩, ⟨129, true, (2511/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 17, [25, 78, 82, 88, 86, 15, 58], ⟨26, true, (207677/1000000)⟩⟩, ⟨.polynomial 52, [10, 78, 35, 47, 86, 27, 55], ⟨47, true, (89509/500000)⟩⟩, ⟨.polynomial 64, [0, 15, 21, 48, 49, 79, 59], ⟨78, true, (162491/1000000)⟩⟩, ⟨.polynomial 53, [17, 47, 30, 81, 21, 78, 59], ⟨256, true, (723/6250)⟩⟩, ⟨.polynomial 54, [29, 36, 31, 89, 21, 38, 68], ⟨257, true, (85481/500000)⟩⟩, ⟨.polynomial 22, [10, 35, 12, 45, 32, 76, 65], ⟨679, true, (109251/1000000)⟩⟩, ⟨.polynomial 56, [31, 76, 30, 87, 95, 39, 66], ⟨79, true, (110233/1000000)⟩⟩, ⟨.polynomial 23, [6, 93, 89], ⟨24, true, (393677/1000000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (393677/1000000)⟩, ⟨79, true, (110233/1000000)⟩, ⟨679, true, (109251/1000000)⟩, ⟨257, true, (85481/500000)⟩, ⟨256, true, (723/6250)⟩, ⟨78, true, (162491/1000000)⟩, ⟨47, true, (89509/500000)⟩, ⟨26, true, (207677/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨24, true, (393677/1000000)⟩, ⟨79, true, (110233/1000000)⟩, ⟨679, true, (109251/1000000)⟩, ⟨257, true, (85481/500000)⟩, ⟨256, true, (723/6250)⟩, ⟨78, true, (162491/1000000)⟩, ⟨47, true, (89509/500000)⟩, ⟨26, true, (207677/1000000)⟩, ⟨147, true, (146687/1000000)⟩, ⟨37, true, (24737/125000)⟩, ⟨36, true, (227913/1000000)⟩, ⟨367, true, (148691/1000000)⟩, ⟨127, true, (117207/1000000)⟩, ⟨149, true, (28423/250000)⟩, ⟨129, true, (2511/25000)⟩, ⟨346, true, (4699/50000)⟩, ⟨358, true, (106523/1000000)⟩, ⟨234, true, (111131/1000000)⟩, ⟨123, true, (613/5000)⟩, ⟨29, true, (119909/1000000)⟩, ⟨478, true, (11523/40000)⟩, ⟨247, false, (35999/62500)⟩, ⟨15, true, (169271/500000)⟩, ⟨134, true, (28077/40000)⟩, ⟨249, true, (178693/250000)⟩, ⟨124, true, (28077/40000)⟩, ⟨157, true, (29167/250000)⟩, ⟨267, true, (83701/500000)⟩, ⟨16, true, (43571/125000)⟩, ⟨579, true, (75159/500000)⟩, ⟨479, true, (207511/1000000)⟩, ⟨17, true, (64437/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 22, 24, 25, 27, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 44, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [6, 31, 8], ⟨14, true, (454579/1000000)⟩⟩, ⟨.polynomial 26, [7, 2, 31], ⟨49, true, (248381/500000)⟩⟩, ⟨.polynomial 58, [63, 3, 31], ⟨59, true, (353551/1000000)⟩⟩, ⟨.polynomial 27, [61, 7, 54], ⟨245, true, (3771/12500)⟩⟩, ⟨.polynomial 28, [7, 61, 33], ⟨259, true, (10357/25000)⟩⟩, ⟨.polynomial 29, [17, 32, 52], ⟨126, true, (377609/1000000)⟩⟩, ⟨.polynomial 30, [33, 63, 8], ⟨269, true, (369653/1000000)⟩⟩, ⟨.polynomial 65, [22, 61, 58], ⟨345, true, (13999/50000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (13999/50000)⟩, ⟨269, true, (369653/1000000)⟩, ⟨126, true, (377609/1000000)⟩, ⟨259, true, (10357/25000)⟩, ⟨245, true, (3771/12500)⟩, ⟨59, true, (353551/1000000)⟩, ⟨49, true, (248381/500000)⟩, ⟨14, true, (454579/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [61, 19, 55], ⟨136, true, (334691/1000000)⟩⟩, ⟨.polynomial 66, [29, 30], ⟨248, true, (62939/500000)⟩⟩, ⟨.polynomial 33, [32], ⟨13, true, (169271/500000)⟩⟩, ⟨.polynomial 34, [3], ⟨135, false, (36001/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 70, 74, 19, 1, 30, 46], ⟨136, false, (144517/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 71, 75, 20, 12, 38], ⟨146, true, (38969/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 72, 76, 21, 12, 38], ⟨469, true, (163293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [59, 73, 77, 22, 12, 10, 65], ⟨569, true, (8571/50000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (8571/50000)⟩, ⟨469, true, (163293/1000000)⟩, ⟨146, true, (38969/250000)⟩, ⟨136, false, (144517/250000)⟩, ⟨135, false, (36001/50000)⟩, ⟨13, true, (169271/500000)⟩, ⟨248, true, (62939/500000)⟩, ⟨136, true, (334691/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [59, 31, 78, 26, 38, 71, 68], ⟨156, true, (48579/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [58, 25, 48, 23, 83, 34, 35], ⟨237, true, (5157/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [57, 44, 49, 79, 28, 72, 9], ⟨367, true, (30181/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 48, 20, 80, 19, 15, 43], ⟨247, true, (190421/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [58, 49, 21, 81, 27, 24, 13], ⟨267, true, (8621/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [59, 50, 22, 82, 83, 72, 6], ⟨467, true, (20581/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [59, 8, 16, 80, 59], ⟨126, false, (627619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 9, 17, 81, 59, 37], ⟨269, false, (616961/1000000)⟩⟩]
def state23 : List Endpoint := [⟨269, false, (616961/1000000)⟩, ⟨126, false, (627619/1000000)⟩, ⟨467, true, (20581/200000)⟩, ⟨267, true, (8621/50000)⟩, ⟨247, true, (190421/500000)⟩, ⟨367, true, (30181/200000)⟩, ⟨237, true, (5157/50000)⟩, ⟨156, true, (48579/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 10, 18, 82, 41, 47], ⟨346, true, (94241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [61, 55, 82, 5, 50, 39], ⟨127, true, (118119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [62, 56, 83, 6, 62], ⟨479, false, (402653/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [4, 74, 6, 1, 23, 79, 78], ⟨457, true, (66151/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [5, 75, 7, 2, 52, 41, 13], ⟨479, true, (106047/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 76, 8, 3, 24, 77, 13], ⟨579, true, (31073/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 32, 87, 9, 95, 58, 90], ⟨17, true, (32881/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 82, 85, 6, 20, 30, 53], ⟨16, true, (45221/125000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (45221/125000)⟩, ⟨17, true, (32881/250000)⟩, ⟨579, true, (31073/200000)⟩, ⟨479, true, (106047/500000)⟩, ⟨457, true, (66151/500000)⟩, ⟨479, false, (402653/1000000)⟩, ⟨127, true, (118119/1000000)⟩, ⟨346, true, (94241/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨16, true, (45221/125000)⟩, ⟨17, true, (32881/250000)⟩, ⟨579, true, (31073/200000)⟩, ⟨479, true, (106047/500000)⟩, ⟨457, true, (66151/500000)⟩, ⟨479, false, (402653/1000000)⟩, ⟨346, true, (94241/1000000)⟩, ⟨269, false, (616961/1000000)⟩, ⟨467, true, (20581/200000)⟩, ⟨247, true, (190421/500000)⟩, ⟨367, true, (30181/200000)⟩, ⟨237, true, (5157/50000)⟩, ⟨156, true, (48579/250000)⟩, ⟨569, true, (8571/50000)⟩, ⟨146, true, (38969/250000)⟩, ⟨136, false, (144517/250000)⟩, ⟨135, false, (36001/50000)⟩, ⟨13, true, (169271/500000)⟩, ⟨248, true, (62939/500000)⟩, ⟨136, true, (334691/1000000)⟩, ⟨24, true, (393677/1000000)⟩, ⟨679, true, (109251/1000000)⟩, ⟨257, true, (85481/500000)⟩, ⟨78, true, (162491/1000000)⟩, ⟨47, true, (89509/500000)⟩, ⟨147, true, (146687/1000000)⟩, ⟨37, true, (24737/125000)⟩, ⟨149, true, (28423/250000)⟩, ⟨129, true, (2511/25000)⟩, ⟨358, true, (106523/1000000)⟩, ⟨234, true, (111131/1000000)⟩, ⟨29, true, (119909/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 32, 34, 35, 37, 38, 40, 41, 45, 46, 48, 49, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [35, 51, 54, 6, 26, 24, 61], ⟨67, true, (131213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [36, 52, 55, 7, 12, 10, 23], ⟨267, true, (172481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 16, 21, 8, 68, 22, 67], ⟨26, true, (103907/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 50, 13, 56, 58, 15], ⟨157, true, (117393/1000000)⟩⟩, ⟨.polynomial 35, [12, 51], ⟨124, true, (140551/200000)⟩⟩, ⟨.polynomial 36, [13, 26], ⟨249, true, (359503/500000)⟩⟩, ⟨.polynomial 37, [14, 53], ⟨134, true, (140551/200000)⟩⟩, ⟨.polynomial 38, [4, 69, 65], ⟨24, true, (196907/500000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (196907/500000)⟩, ⟨134, true, (140551/200000)⟩, ⟨249, true, (359503/500000)⟩, ⟨124, true, (140551/200000)⟩, ⟨157, true, (117393/1000000)⟩, ⟨26, true, (103907/500000)⟩, ⟨267, true, (172481/1000000)⟩, ⟨67, true, (131213/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [32, 9, 33], ⟨14, true, (457229/1000000)⟩⟩, ⟨.polynomial 40, [70, 10, 5], ⟨15, true, (341917/1000000)⟩⟩, ⟨.polynomial 42, [46, 67, 13], ⟨247, false, (571401/1000000)⟩⟩, ⟨.polynomial 59, [17, 65, 62], ⟨345, true, (280241/1000000)⟩⟩, ⟨.polynomial 43, [65, 22, 59], ⟨136, true, (67381/200000)⟩⟩, ⟨.polynomial 44, [79, 7, 44, 43, 57], ⟨239, true, (116221/1000000)⟩⟩, ⟨.polynomial 3, [6, 42, 79, 8, 51], ⟨29, true, (60709/500000)⟩⟩, ⟨.polynomial 45, [81, 8, 32, 45, 58], ⟨123, true, (124621/1000000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (124621/1000000)⟩, ⟨29, true, (60709/500000)⟩, ⟨239, true, (116221/1000000)⟩, ⟨136, true, (67381/200000)⟩, ⟨345, true, (280241/1000000)⟩, ⟨247, false, (571401/1000000)⟩, ⟨15, true, (341917/1000000)⟩, ⟨14, true, (457229/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 5, [82, 45, 80, 75, 58], ⟨235, true, (110447/1000000)⟩⟩, ⟨.polynomial 7, [1, 73, 76, 10, 49], ⟨234, true, (22303/200000)⟩⟩, ⟨.polynomial 8, [9, 76, 80, 13, 62], ⟨146, true, (31269/200000)⟩⟩, ⟨.polynomial 61, [1, 0, 77, 12, 56], ⟨346, true, (94457/1000000)⟩⟩, ⟨.polynomial 47, [84, 72, 10, 8, 36], ⟨45, true, (224911/1000000)⟩⟩, ⟨.polynomial 12, [86, 48, 81, 16, 62], ⟨129, true, (100837/1000000)⟩⟩, ⟨.polynomial 49, [39, 49, 82, 15, 63], ⟨139, true, (137911/1000000)⟩⟩, ⟨.polynomial 50, [16, 71, 0, 75, 39], ⟨149, true, (57213/500000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (57213/500000)⟩, ⟨139, true, (137911/1000000)⟩, ⟨129, true, (100837/1000000)⟩, ⟨45, true, (224911/1000000)⟩, ⟨346, true, (94457/1000000)⟩, ⟨146, true, (31269/200000)⟩, ⟨234, true, (22303/200000)⟩, ⟨235, true, (110447/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [33, 70, 81, 49, 29], ⟨127, true, (60921/500000)⟩⟩, ⟨.polynomial 51, [42, 83, 12, 17, 25, 7, 62], ⟨36, true, (233321/1000000)⟩⟩, ⟨.polynomial 67, [25, 44, 71, 18, 49, 84, 15], ⟨68, true, (14931/125000)⟩⟩, ⟨.polynomial 16, [8, 84, 74, 21, 35, 5, 34], ⟨147, true, (4649/31250)⟩⟩, ⟨.polynomial 17, [20, 82, 86, 92, 90, 11, 63], ⟨26, true, (104047/500000)⟩⟩, ⟨.polynomial 52, [8, 82, 33, 46, 90, 22, 45], ⟨47, true, (91013/500000)⟩⟩, ⟨.polynomial 53, [12, 43, 24, 84, 16, 81, 63], ⟨256, true, (58617/500000)⟩⟩, ⟨.polynomial 54, [23, 33, 25, 92, 16, 35, 71], ⟨257, true, (87277/500000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (87277/500000)⟩, ⟨256, true, (58617/500000)⟩, ⟨47, true, (91013/500000)⟩, ⟨26, true, (104047/500000)⟩, ⟨147, true, (4649/31250)⟩, ⟨68, true, (14931/125000)⟩, ⟨36, true, (233321/1000000)⟩, ⟨127, true, (60921/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨257, true, (87277/500000)⟩, ⟨256, true, (58617/500000)⟩, ⟨47, true, (91013/500000)⟩, ⟨26, true, (104047/500000)⟩, ⟨147, true, (4649/31250)⟩, ⟨68, true, (14931/125000)⟩, ⟨36, true, (233321/1000000)⟩, ⟨127, true, (60921/500000)⟩, ⟨149, true, (57213/500000)⟩, ⟨129, true, (100837/1000000)⟩, ⟨346, true, (94457/1000000)⟩, ⟨234, true, (22303/200000)⟩, ⟨123, true, (124621/1000000)⟩, ⟨29, true, (60709/500000)⟩, ⟨136, true, (67381/200000)⟩, ⟨15, true, (341917/1000000)⟩, ⟨14, true, (457229/1000000)⟩, ⟨24, true, (196907/500000)⟩, ⟨134, true, (140551/200000)⟩, ⟨249, true, (359503/500000)⟩, ⟨124, true, (140551/200000)⟩, ⟨157, true, (117393/1000000)⟩, ⟨267, true, (172481/1000000)⟩, ⟨16, true, (45221/125000)⟩, ⟨17, true, (32881/250000)⟩, ⟨579, true, (31073/200000)⟩, ⟨479, true, (106047/500000)⟩, ⟨467, true, (20581/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 40, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [8, 22, 9, 27, 19, 42, 33], ⟨679, true, (22129/200000)⟩⟩, ⟨.polynomial 56, [18, 42, 17, 53, 61, 27, 34], ⟨79, true, (112803/1000000)⟩⟩, ⟨.polynomial 23, [5, 59, 55], ⟨24, true, (197047/500000)⟩⟩, ⟨.polynomial 25, [5, 27, 7], ⟨14, true, (231159/500000)⟩⟩, ⟨.polynomial 57, [61, 9, 48], ⟨48, true, (38181/125000)⟩⟩, ⟨.polynomial 26, [7, 3, 31], ⟨49, true, (506923/1000000)⟩⟩, ⟨.polynomial 58, [62, 4, 31], ⟨59, true, (22573/62500)⟩⟩, ⟨.polynomial 27, [60, 8, 53], ⟨245, true, (151617/500000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (151617/500000)⟩, ⟨59, true, (22573/62500)⟩, ⟨49, true, (506923/1000000)⟩, ⟨48, true, (38181/125000)⟩, ⟨14, true, (231159/500000)⟩, ⟨24, true, (197047/500000)⟩, ⟨79, true, (112803/1000000)⟩, ⟨679, true, (22129/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 28, [8, 60, 33], ⟨259, true, (422919/1000000)⟩⟩, ⟨.polynomial 29, [16, 31, 51], ⟨126, true, (387323/1000000)⟩⟩, ⟨.polynomial 30, [32, 62, 9], ⟨269, true, (188063/500000)⟩⟩, ⟨.polynomial 65, [21, 60, 57], ⟨345, true, (280457/1000000)⟩⟩, ⟨.polynomial 33, [27], ⟨13, true, (341917/1000000)⟩⟩, ⟨.polynomial 34, [1], ⟨135, false, (719543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 67, 71, 17, 1, 26, 44], ⟨136, false, (577341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [54, 68, 72, 18, 11, 35], ⟨146, true, (157031/1000000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (157031/1000000)⟩, ⟨136, false, (577341/1000000)⟩, ⟨135, false, (719543/1000000)⟩, ⟨13, true, (341917/1000000)⟩, ⟨345, true, (280457/1000000)⟩, ⟨269, true, (188063/500000)⟩, ⟨126, true, (387323/1000000)⟩, ⟨259, true, (422919/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 69, 73, 19, 10, 35], ⟨469, true, (165233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 70, 74, 20, 10, 8, 62], ⟨569, true, (173611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 28, 75, 24, 33, 68, 65], ⟨156, true, (97413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [54, 40, 43, 75, 25, 68, 33], ⟨367, true, (19041/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 45, 18, 76, 17, 12, 39], ⟨247, true, (383209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 46, 19, 77, 24, 22, 10], ⟨267, true, (175103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 47, 20, 78, 79, 68, 5], ⟨467, true, (51589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [56, 7, 13, 76, 56], ⟨126, false, (19577/31250)⟩⟩]
def state31 : List Endpoint := [⟨126, false, (19577/31250)⟩, ⟨467, true, (51589/500000)⟩, ⟨267, true, (175103/1000000)⟩, ⟨247, true, (383209/1000000)⟩, ⟨367, true, (19041/125000)⟩, ⟨156, true, (97413/500000)⟩, ⟨569, true, (173611/1000000)⟩, ⟨469, true, (165233/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [57, 8, 14, 77, 56, 33], ⟨269, false, (153941/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 9, 15, 78, 36, 43], ⟨346, true, (5909/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [58, 52, 78, 5, 58], ⟨479, false, (200143/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 69, 5, 34, 19, 74, 73], ⟨457, true, (2074/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 70, 6, 35, 47, 36, 11], ⟨479, true, (107029/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 71, 7, 36, 20, 72, 11], ⟨579, true, (31531/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 29, 82, 8, 90, 53, 85], ⟨17, true, (16699/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [62, 77, 80, 5, 18, 27, 46], ⟨16, true, (5719/15625)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (5719/15625)⟩, ⟨17, true, (16699/125000)⟩, ⟨579, true, (31531/200000)⟩, ⟨479, true, (107029/500000)⟩, ⟨457, true, (2074/15625)⟩, ⟨479, false, (200143/500000)⟩, ⟨346, true, (5909/62500)⟩, ⟨269, false, (153941/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 16, 46, 6, 93, 29, 92], ⟨26, true, (208733/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 75, 13, 81, 83, 14], ⟨157, true, (117623/1000000)⟩⟩, ⟨.polynomial 35, [11, 76], ⟨124, true, (175757/250000)⟩⟩, ⟨.polynomial 36, [12, 34], ⟨249, true, (720673/1000000)⟩⟩, ⟨.polynomial 37, [13, 78], ⟨134, true, (175757/250000)⟩⟩, ⟨.polynomial 38, [4, 94, 90], ⟨24, true, (394733/1000000)⟩⟩, ⟨.polynomial 39, [40, 7, 42], ⟨14, true, (232193/500000)⟩⟩, ⟨.polynomial 40, [95, 8, 5], ⟨15, true, (68843/200000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (68843/200000)⟩, ⟨14, true, (232193/500000)⟩, ⟨24, true, (394733/1000000)⟩, ⟨134, true, (175757/250000)⟩, ⟨249, true, (720673/1000000)⟩, ⟨124, true, (175757/250000)⟩, ⟨157, true, (117623/1000000)⟩, ⟨26, true, (208733/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨15, true, (68843/200000)⟩, ⟨14, true, (232193/500000)⟩, ⟨24, true, (394733/1000000)⟩, ⟨134, true, (175757/250000)⟩, ⟨249, true, (720673/1000000)⟩, ⟨124, true, (175757/250000)⟩, ⟨26, true, (208733/1000000)⟩, ⟨16, true, (5719/15625)⟩, ⟨17, true, (16699/125000)⟩, ⟨579, true, (31531/200000)⟩, ⟨479, true, (107029/500000)⟩, ⟨457, true, (2074/15625)⟩, ⟨479, false, (200143/500000)⟩, ⟨346, true, (5909/62500)⟩, ⟨269, false, (153941/250000)⟩, ⟨467, true, (51589/500000)⟩, ⟨267, true, (175103/1000000)⟩, ⟨247, true, (383209/1000000)⟩, ⟨367, true, (19041/125000)⟩, ⟨569, true, (173611/1000000)⟩, ⟨135, false, (719543/1000000)⟩, ⟨13, true, (341917/1000000)⟩, ⟨245, true, (151617/500000)⟩, ⟨48, true, (38181/125000)⟩, ⟨257, true, (87277/500000)⟩, ⟨147, true, (4649/31250)⟩, ⟨149, true, (57213/500000)⟩, ⟨129, true, (100837/1000000)⟩, ⟨234, true, (22303/200000)⟩, ⟨29, true, (60709/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 26, 27, 32, 35, 40, 44, 48, 49, 51, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [34, 53, 10], ⟨247, false, (569437/1000000)⟩⟩, ⟨.polynomial 68, [25, 54, 10], ⟨259, true, (425209/1000000)⟩⟩, ⟨.polynomial 59, [15, 53, 50], ⟨345, true, (8767/31250)⟩⟩, ⟨.polynomial 43, [53, 21, 47], ⟨136, true, (42291/125000)⟩⟩, ⟨.polynomial 60, [19, 50, 46], ⟨478, true, (144589/500000)⟩⟩, ⟨.polynomial 44, [67, 9, 34, 33, 46], ⟨239, true, (116757/1000000)⟩⟩, ⟨.polynomial 3, [8, 33, 67, 10, 41], ⟨29, true, (121879/1000000)⟩⟩, ⟨.polynomial 45, [69, 10, 28, 35, 47], ⟨123, true, (25053/200000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (25053/200000)⟩, ⟨29, true, (121879/1000000)⟩, ⟨239, true, (116757/1000000)⟩, ⟨478, true, (144589/500000)⟩, ⟨136, true, (42291/125000)⟩, ⟨345, true, (8767/31250)⟩, ⟨259, true, (425209/1000000)⟩, ⟨247, false, (569437/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 69, [29, 60, 67, 11, 48], ⟨138, true, (29401/250000)⟩⟩, ⟨.polynomial 7, [1, 61, 64, 12, 39], ⟨234, true, (111639/1000000)⟩⟩, ⟨.polynomial 8, [11, 64, 68, 15, 51], ⟨146, true, (157347/1000000)⟩⟩, ⟨.polynomial 61, [1, 0, 65, 14, 46], ⟨346, true, (18927/200000)⟩⟩, ⟨.polynomial 47, [72, 61, 12, 9, 32], ⟨45, true, (2261/10000)⟩⟩, ⟨.polynomial 12, [74, 39, 69, 18, 52], ⟨129, true, (50481/500000)⟩⟩, ⟨.polynomial 49, [35, 40, 70, 17, 53], ⟨139, true, (34697/250000)⟩⟩, ⟨.polynomial 50, [18, 60, 0, 64, 35], ⟨149, true, (114687/1000000)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (114687/1000000)⟩, ⟨139, true, (34697/250000)⟩, ⟨129, true, (50481/500000)⟩, ⟨45, true, (2261/10000)⟩, ⟨346, true, (18927/200000)⟩, ⟨146, true, (157347/1000000)⟩, ⟨234, true, (111639/1000000)⟩, ⟨138, true, (29401/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [33, 59, 69, 41, 28], ⟨127, true, (30899/250000)⟩⟩, ⟨.polynomial 51, [38, 71, 13, 19, 24, 7, 52], ⟨36, true, (47053/200000)⟩⟩, ⟨.polynomial 63, [39, 35, 68, 20, 26, 8, 53], ⟨37, true, (104193/500000)⟩⟩, ⟨.polynomial 16, [8, 72, 63, 23, 34, 5, 33], ⟨147, true, (74763/500000)⟩⟩, ⟨.polynomial 52, [7, 70, 31, 41, 77, 23, 40], ⟨47, true, (91581/500000)⟩⟩, ⟨.polynomial 64, [0, 12, 16, 42, 44, 71, 53], ⟨78, true, (2653/15625)⟩⟩, ⟨.polynomial 53, [12, 41, 26, 73, 16, 70, 53], ⟨256, true, (29451/250000)⟩⟩, ⟨.polynomial 54, [25, 32, 27, 80, 16, 34, 61], ⟨257, true, (176147/1000000)⟩⟩]
def state36 : List Endpoint := [⟨257, true, (176147/1000000)⟩, ⟨256, true, (29451/250000)⟩, ⟨78, true, (2653/15625)⟩, ⟨47, true, (91581/500000)⟩, ⟨147, true, (74763/500000)⟩, ⟨37, true, (104193/500000)⟩, ⟨36, true, (47053/200000)⟩, ⟨127, true, (30899/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [46, 67, 71, 7, 22, 4, 58], ⟨157, true, (117827/1000000)⟩⟩, ⟨.polynomial 22, [9, 41, 11, 40, 29, 69, 60], ⟨679, true, (111263/1000000)⟩⟩, ⟨.polynomial 56, [28, 69, 27, 79, 87, 36, 61], ⟨79, true, (28467/250000)⟩⟩, ⟨.polynomial 25, [6, 35, 7], ⟨14, true, (11657/25000)⟩⟩, ⟨.polynomial 26, [7, 1, 38], ⟨49, true, (31943/62500)⟩⟩, ⟨.polynomial 71, [86, 37, 4], ⟨15, true, (344419/1000000)⟩⟩, ⟨.polynomial 58, [87, 3, 39], ⟨59, true, (364523/1000000)⟩⟩, ⟨.polynomial 27, [85, 8, 79], ⟨245, true, (75951/250000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (75951/250000)⟩, ⟨59, true, (364523/1000000)⟩, ⟨15, true, (344419/1000000)⟩, ⟨49, true, (31943/62500)⟩, ⟨14, true, (11657/25000)⟩, ⟨79, true, (28467/250000)⟩, ⟨679, true, (111263/1000000)⟩, ⟨157, true, (117827/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [8, 85, 41], ⟨259, true, (213401/500000)⟩⟩, ⟨.polynomial 29, [16, 49, 77], ⟨126, true, (391699/1000000)⟩⟩, ⟨.polynomial 30, [50, 87, 8], ⟨269, true, (189683/500000)⟩⟩, ⟨.polynomial 65, [23, 86, 83], ⟨345, true, (56127/200000)⟩⟩, ⟨.polynomial 66, [31, 35], ⟨248, true, (128211/1000000)⟩⟩, ⟨.polynomial 33, [7], ⟨13, true, (344419/1000000)⟩⟩, ⟨.polynomial 34, [2], ⟨135, false, (143873/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [80, 93, 97, 45, 11, 44], ⟨146, true, (78801/500000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (78801/500000)⟩, ⟨135, false, (143873/200000)⟩, ⟨13, true, (344419/1000000)⟩, ⟨248, true, (128211/1000000)⟩, ⟨345, true, (56127/200000)⟩, ⟨269, true, (189683/500000)⟩, ⟨126, true, (391699/1000000)⟩, ⟨259, true, (213401/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨146, true, (78801/500000)⟩, ⟨135, false, (143873/200000)⟩, ⟨13, true, (344419/1000000)⟩, ⟨248, true, (128211/1000000)⟩, ⟨269, true, (189683/500000)⟩, ⟨126, true, (391699/1000000)⟩, ⟨259, true, (213401/500000)⟩, ⟨245, true, (75951/250000)⟩, ⟨59, true, (364523/1000000)⟩, ⟨15, true, (344419/1000000)⟩, ⟨49, true, (31943/62500)⟩, ⟨14, true, (11657/25000)⟩, ⟨79, true, (28467/250000)⟩, ⟨679, true, (111263/1000000)⟩, ⟨157, true, (117827/1000000)⟩, ⟨257, true, (176147/1000000)⟩, ⟨256, true, (29451/250000)⟩, ⟨78, true, (2653/15625)⟩, ⟨47, true, (91581/500000)⟩, ⟨147, true, (74763/500000)⟩, ⟨37, true, (104193/500000)⟩, ⟨36, true, (47053/200000)⟩, ⟨127, true, (30899/250000)⟩, ⟨149, true, (114687/1000000)⟩, ⟨129, true, (50481/500000)⟩, ⟨234, true, (111639/1000000)⟩, ⟨29, true, (121879/1000000)⟩, ⟨136, true, (42291/125000)⟩, ⟨24, true, (394733/1000000)⟩, ⟨134, true, (175757/250000)⟩, ⟨249, true, (720673/1000000)⟩, ⟨26, true, (208733/1000000)⟩, ⟨16, true, (5719/15625)⟩, ⟨17, true, (16699/125000)⟩, ⟨579, true, (31531/200000)⟩, ⟨479, true, (107029/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 33, 36, 42, 43, 44, 46, 47, 48, 49, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [47, 60, 64, 31, 10, 30], ⟨469, true, (166019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [48, 61, 65, 32, 9, 7, 54], ⟨569, true, (174587/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [45, 16, 35, 65, 23, 59, 29], ⟨367, true, (152967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [45, 37, 15, 66, 31, 10, 33], ⟨247, true, (192133/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [46, 38, 16, 67, 35, 20, 8], ⟨267, true, (176381/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [47, 39, 17, 68, 69, 59, 4], ⟨467, true, (103289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [47, 6, 11, 66, 47], ⟨126, false, (625893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [48, 7, 12, 67, 47, 31], ⟨269, false, (30759/50000)⟩⟩]
def state39 : List Endpoint := [⟨269, false, (30759/50000)⟩, ⟨126, false, (625893/1000000)⟩, ⟨467, true, (103289/1000000)⟩, ⟨267, true, (176381/1000000)⟩, ⟨247, true, (192133/500000)⟩, ⟨367, true, (152967/1000000)⟩, ⟨569, true, (174587/1000000)⟩, ⟨469, true, (166019/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [49, 8, 13, 68, 33, 37], ⟨346, true, (23667/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [49, 44, 68, 5, 49], ⟨479, false, (399229/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 60, 5, 32, 17, 65, 64], ⟨457, true, (132919/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 61, 6, 33, 41, 34, 10], ⟨479, true, (42973/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 62, 7, 34, 18, 63, 10], ⟨579, true, (158709/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 26, 72, 8, 80, 45, 75], ⟨17, true, (134273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 68, 71, 5, 16, 25, 23], ⟨16, true, (36881/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [54, 69, 72, 6, 35, 33, 78], ⟨67, true, (67071/500000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (67071/500000)⟩, ⟨16, true, (36881/100000)⟩, ⟨17, true, (134273/1000000)⟩, ⟨579, true, (158709/1000000)⟩, ⟨479, true, (42973/200000)⟩, ⟨457, true, (132919/1000000)⟩, ⟨479, false, (399229/1000000)⟩, ⟨346, true, (23667/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 16, 43, 7, 84, 44, 83], ⟨26, true, (209469/1000000)⟩⟩, ⟨.polynomial 35, [11, 67], ⟨124, true, (703139/1000000)⟩⟩, ⟨.polynomial 36, [12, 31], ⟨249, true, (360701/500000)⟩⟩, ⟨.polynomial 37, [13, 69], ⟨134, true, (703139/1000000)⟩⟩, ⟨.polynomial 38, [3, 84, 80], ⟨24, true, (395469/1000000)⟩⟩, ⟨.polynomial 39, [39, 7, 40], ⟨14, true, (466961/1000000)⟩⟩, ⟨.polynomial 40, [85, 8, 36], ⟨15, true, (3451/10000)⟩⟩, ⟨.polynomial 42, [63, 82, 11], ⟨247, false, (56863/100000)⟩⟩]
def state41 : List Endpoint := [⟨247, false, (56863/100000)⟩, ⟨15, true, (3451/10000)⟩, ⟨14, true, (466961/1000000)⟩, ⟨24, true, (395469/1000000)⟩, ⟨134, true, (703139/1000000)⟩, ⟨249, true, (360701/500000)⟩, ⟨124, true, (703139/1000000)⟩, ⟨26, true, (209469/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [39, 83, 11], ⟨259, true, (26741/62500)⟩⟩, ⟨.polynomial 59, [16, 82, 79], ⟨345, true, (70167/250000)⟩⟩, ⟨.polynomial 43, [82, 23, 76], ⟨136, true, (338967/1000000)⟩⟩, ⟨.polynomial 44, [95, 8, 53, 52, 74], ⟨239, true, (116951/1000000)⟩⟩, ⟨.polynomial 3, [7, 52, 95, 9, 69], ⟨29, true, (122097/1000000)⟩⟩, ⟨.polynomial 45, [97, 9, 31, 54, 75], ⟨123, true, (125667/1000000)⟩⟩, ⟨.polynomial 7, [0, 88, 91, 10, 66], ⟨234, true, (27927/250000)⟩⟩, ⟨.polynomial 8, [9, 91, 95, 13, 78], ⟨146, true, (157709/1000000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (157709/1000000)⟩, ⟨234, true, (27927/250000)⟩, ⟨123, true, (125667/1000000)⟩, ⟨29, true, (122097/1000000)⟩, ⟨239, true, (116951/1000000)⟩, ⟨136, true, (338967/1000000)⟩, ⟨345, true, (70167/250000)⟩, ⟨259, true, (26741/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨146, true, (157709/1000000)⟩, ⟨234, true, (27927/250000)⟩, ⟨29, true, (122097/1000000)⟩, ⟨239, true, (116951/1000000)⟩, ⟨136, true, (338967/1000000)⟩, ⟨345, true, (70167/250000)⟩, ⟨259, true, (26741/62500)⟩, ⟨247, false, (56863/100000)⟩, ⟨15, true, (3451/10000)⟩, ⟨14, true, (466961/1000000)⟩, ⟨24, true, (395469/1000000)⟩, ⟨134, true, (703139/1000000)⟩, ⟨249, true, (360701/500000)⟩, ⟨124, true, (703139/1000000)⟩, ⟨26, true, (209469/1000000)⟩, ⟨67, true, (67071/500000)⟩, ⟨16, true, (36881/100000)⟩, ⟨17, true, (134273/1000000)⟩, ⟨579, true, (158709/1000000)⟩, ⟨479, true, (42973/200000)⟩, ⟨457, true, (132919/1000000)⟩, ⟨479, false, (399229/1000000)⟩, ⟨269, false, (30759/50000)⟩, ⟨467, true, (103289/1000000)⟩, ⟨267, true, (176381/1000000)⟩, ⟨247, true, (192133/500000)⟩, ⟨569, true, (174587/1000000)⟩, ⟨135, false, (143873/200000)⟩, ⟨13, true, (344419/1000000)⟩, ⟨248, true, (128211/1000000)⟩, ⟨245, true, (75951/250000)⟩, ⟨78, true, (2653/15625)⟩, ⟨147, true, (74763/500000)⟩, ⟨149, true, (114687/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 30, 33, 34, 35, 39, 49, 51, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 61, [1, 0, 58, 11, 39], ⟨346, true, (47353/500000)⟩⟩, ⟨.polynomial 47, [65, 54, 9, 6, 28], ⟨45, true, (226561/1000000)⟩⟩, ⟨.polynomial 12, [67, 35, 62, 15, 45], ⟨129, true, (6313/62500)⟩⟩, ⟨.polynomial 49, [31, 36, 63, 14, 46], ⟨139, true, (139301/1000000)⟩⟩, ⟨.polynomial 50, [15, 53, 0, 57, 31], ⟨149, true, (57409/500000)⟩⟩, ⟨.polynomial 62, [30, 52, 62, 37, 26], ⟨127, true, (62173/500000)⟩⟩, ⟨.polynomial 51, [34, 64, 10, 16, 22, 7, 45], ⟨36, true, (29561/125000)⟩⟩, ⟨.polynomial 67, [22, 36, 53, 17, 38, 65, 14], ⟨68, true, (61347/500000)⟩⟩]
def state43 : List Endpoint := [⟨68, true, (61347/500000)⟩, ⟨36, true, (29561/125000)⟩, ⟨127, true, (62173/500000)⟩, ⟨149, true, (57409/500000)⟩, ⟨139, true, (139301/1000000)⟩, ⟨129, true, (6313/62500)⟩, ⟨45, true, (226561/1000000)⟩, ⟨346, true, (47353/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [8, 65, 56, 20, 31, 5, 30], ⟨147, true, (149859/1000000)⟩⟩, ⟨.polynomial 52, [7, 63, 29, 37, 70, 20, 36], ⟨47, true, (183831/1000000)⟩⟩, ⟨.polynomial 53, [11, 36, 22, 65, 13, 62, 45], ⟨256, true, (23611/200000)⟩⟩, ⟨.polynomial 54, [21, 29, 23, 72, 13, 31, 53], ⟨257, true, (176937/1000000)⟩⟩, ⟨.polynomial 70, [42, 59, 63, 6, 18, 3, 50], ⟨157, true, (118581/1000000)⟩⟩, ⟨.polynomial 22, [8, 37, 10, 36, 25, 61, 52], ⟨679, true, (1743/15625)⟩⟩, ⟨.polynomial 56, [24, 61, 23, 71, 79, 33, 53], ⟨79, true, (22861/200000)⟩⟩, ⟨.polynomial 25, [5, 32, 6], ⟨14, true, (467963/1000000)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (467963/1000000)⟩, ⟨79, true, (22861/200000)⟩, ⟨679, true, (1743/15625)⟩, ⟨157, true, (118581/1000000)⟩, ⟨257, true, (176937/1000000)⟩, ⟨256, true, (23611/200000)⟩, ⟨47, true, (183831/1000000)⟩, ⟨147, true, (149859/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [78, 8, 66], ⟨48, true, (154347/500000)⟩⟩, ⟨.polynomial 26, [7, 2, 36], ⟨49, true, (513001/1000000)⟩⟩, ⟨.polynomial 71, [79, 35, 5], ⟨15, true, (172927/500000)⟩⟩, ⟨.polynomial 58, [80, 4, 37], ⟨59, true, (183007/500000)⟩⟩, ⟨.polynomial 27, [78, 9, 72], ⟨245, true, (60811/200000)⟩⟩, ⟨.polynomial 28, [9, 78, 39], ⟨259, true, (214323/500000)⟩⟩, ⟨.polynomial 29, [16, 46, 70], ⟨126, true, (393727/1000000)⟩⟩, ⟨.polynomial 30, [47, 80, 9], ⟨269, true, (380933/1000000)⟩⟩]
def state45 : List Endpoint := [⟨269, true, (380933/1000000)⟩, ⟨126, true, (393727/1000000)⟩, ⟨259, true, (214323/500000)⟩, ⟨245, true, (60811/200000)⟩, ⟨59, true, (183007/500000)⟩, ⟨15, true, (172927/500000)⟩, ⟨49, true, (513001/1000000)⟩, ⟨48, true, (154347/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [23, 79, 76], ⟨345, true, (140353/500000)⟩⟩, ⟨.polynomial 33, [6], ⟨13, true, (172927/500000)⟩⟩, ⟨.polynomial 34, [1], ⟨135, false, (359647/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [72, 85, 89, 41, 11, 40], ⟨146, true, (39461/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [73, 86, 90, 42, 10, 40], ⟨469, true, (20797/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [74, 87, 91, 43, 9, 7, 80], ⟨569, true, (43759/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [71, 17, 47, 91, 23, 85, 34], ⟨367, true, (959/6250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 49, 16, 92, 41, 10, 43], ⟨247, true, (192423/500000)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (192423/500000)⟩, ⟨367, true, (959/6250)⟩, ⟨569, true, (43759/250000)⟩, ⟨469, true, (20797/125000)⟩, ⟨146, true, (39461/250000)⟩, ⟨135, false, (359647/500000)⟩, ⟨13, true, (172927/500000)⟩, ⟨345, true, (140353/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨247, true, (192423/500000)⟩, ⟨367, true, (959/6250)⟩, ⟨569, true, (43759/250000)⟩, ⟨469, true, (20797/125000)⟩, ⟨146, true, (39461/250000)⟩, ⟨135, false, (359647/500000)⟩, ⟨13, true, (172927/500000)⟩, ⟨269, true, (380933/1000000)⟩, ⟨126, true, (393727/1000000)⟩, ⟨259, true, (214323/500000)⟩, ⟨245, true, (60811/200000)⟩, ⟨15, true, (172927/500000)⟩, ⟨48, true, (154347/500000)⟩, ⟨14, true, (467963/1000000)⟩, ⟨79, true, (22861/200000)⟩, ⟨679, true, (1743/15625)⟩, ⟨157, true, (118581/1000000)⟩, ⟨257, true, (176937/1000000)⟩, ⟨256, true, (23611/200000)⟩, ⟨47, true, (183831/1000000)⟩, ⟨147, true, (149859/1000000)⟩, ⟨127, true, (62173/500000)⟩, ⟨149, true, (57409/500000)⟩, ⟨129, true, (6313/62500)⟩, ⟨234, true, (27927/250000)⟩, ⟨29, true, (122097/1000000)⟩, ⟨136, true, (338967/1000000)⟩, ⟨24, true, (395469/1000000)⟩, ⟨134, true, (703139/1000000)⟩, ⟨249, true, (360701/500000)⟩, ⟨26, true, (209469/1000000)⟩, ⟨16, true, (36881/100000)⟩, ⟨579, true, (158709/1000000)⟩, ⟨479, true, (42973/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 33, 34, 36, 42, 43, 44, 46, 48, 50, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [40, 32, 14, 61, 30, 18, 7], ⟨267, true, (177079/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [41, 33, 15, 62, 63, 53, 4], ⟨467, true, (103339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [41, 6, 10, 60, 41], ⟨126, false, (625651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [42, 7, 11, 61, 41, 26], ⟨269, false, (614933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [43, 8, 12, 62, 28, 32], ⟨346, true, (94723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [43, 38, 62, 5, 43], ⟨479, false, (398649/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 54, 5, 27, 16, 59, 58], ⟨457, true, (66503/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 55, 6, 28, 36, 29, 10], ⟨479, true, (21523/100000)⟩⟩]
def state47 : List Endpoint := [⟨479, true, (21523/100000)⟩, ⟨457, true, (66503/500000)⟩, ⟨479, false, (398649/1000000)⟩, ⟨346, true, (94723/1000000)⟩, ⟨269, false, (614933/1000000)⟩, ⟨126, false, (625651/1000000)⟩, ⟨467, true, (103339/1000000)⟩, ⟨267, true, (177079/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 56, 7, 29, 17, 57, 10], ⟨579, true, (39799/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 24, 66, 8, 74, 40, 69], ⟨17, true, (16839/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [47, 62, 65, 5, 16, 23, 21], ⟨16, true, (74059/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 15, 37, 6, 77, 38, 76], ⟨26, true, (209973/1000000)⟩⟩, ⟨.polynomial 35, [10, 60], ⟨124, true, (703189/1000000)⟩⟩, ⟨.polynomial 36, [11, 28], ⟨249, true, (721741/1000000)⟩⟩, ⟨.polynomial 37, [12, 62], ⟨134, true, (703189/1000000)⟩⟩, ⟨.polynomial 38, [3, 77, 73], ⟨24, true, (395973/1000000)⟩⟩]
def state48 : List Endpoint := [⟨24, true, (395973/1000000)⟩, ⟨134, true, (703189/1000000)⟩, ⟨249, true, (721741/1000000)⟩, ⟨124, true, (703189/1000000)⟩, ⟨26, true, (209973/1000000)⟩, ⟨16, true, (74059/200000)⟩, ⟨17, true, (16839/125000)⟩, ⟨579, true, (39799/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 39, [35, 6, 36], ⟨14, true, (234201/500000)⟩⟩, ⟨.polynomial 40, [78, 7, 33], ⟨15, true, (346293/1000000)⟩⟩, ⟨.polynomial 42, [56, 75, 10], ⟨247, false, (113653/200000)⟩⟩, ⟨.polynomial 68, [36, 76, 10], ⟨259, true, (429133/1000000)⟩⟩, ⟨.polynomial 59, [15, 75, 72], ⟨345, true, (280723/1000000)⟩⟩, ⟨.polynomial 43, [75, 22, 69], ⟨136, true, (4243/12500)⟩⟩, ⟨.polynomial 60, [20, 72, 68], ⟨478, true, (289339/1000000)⟩⟩, ⟨.polynomial 44, [89, 9, 48, 47, 68], ⟨239, true, (23409/200000)⟩⟩]
def state49 : List Endpoint := [⟨239, true, (23409/200000)⟩, ⟨478, true, (289339/1000000)⟩, ⟨136, true, (4243/12500)⟩, ⟨345, true, (280723/1000000)⟩, ⟨259, true, (429133/1000000)⟩, ⟨247, false, (113653/200000)⟩, ⟨15, true, (346293/1000000)⟩, ⟨14, true, (234201/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 3, [8, 47, 89, 10, 63], ⟨29, true, (30553/250000)⟩⟩, ⟨.polynomial 45, [91, 10, 31, 49, 69], ⟨123, true, (25179/200000)⟩⟩, ⟨.polynomial 69, [32, 82, 89, 11, 70], ⟨138, true, (23613/200000)⟩⟩, ⟨.polynomial 7, [1, 83, 86, 12, 61], ⟨234, true, (55873/500000)⟩⟩, ⟨.polynomial 8, [11, 86, 90, 15, 73], ⟨146, true, (15791/100000)⟩⟩, ⟨.polynomial 61, [1, 0, 87, 14, 68], ⟨346, true, (94743/1000000)⟩⟩, ⟨.polynomial 47, [94, 83, 12, 9, 35], ⟨45, true, (9083/40000)⟩⟩, ⟨.polynomial 12, [96, 53, 91, 18, 74], ⟨129, true, (10103/100000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (10103/100000)⟩, ⟨45, true, (9083/40000)⟩, ⟨346, true, (94743/1000000)⟩, ⟨146, true, (15791/100000)⟩, ⟨234, true, (55873/500000)⟩, ⟨138, true, (23613/200000)⟩, ⟨123, true, (25179/200000)⟩, ⟨29, true, (30553/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 49, [38, 54, 92, 17, 75], ⟨139, true, (69793/500000)⟩⟩, ⟨.polynomial 50, [18, 82, 0, 86, 38], ⟨149, true, (22977/200000)⟩⟩, ⟨.polynomial 62, [34, 81, 91, 54, 28], ⟨127, true, (6237/50000)⟩⟩, ⟨.polynomial 51, [41, 93, 13, 19, 24, 7, 74], ⟨36, true, (118627/500000)⟩⟩, ⟨.polynomial 63, [42, 36, 90, 20, 26, 8, 75], ⟨37, true, (52761/250000)⟩⟩, ⟨.polynomial 16, [8, 94, 85, 23, 35, 5, 33], ⟨147, true, (37503/250000)⟩⟩, ⟨.polynomial 52, [7, 92, 31, 44, 99, 23, 43], ⟨47, true, (184229/1000000)⟩⟩, ⟨.polynomial 64, [0, 12, 16, 45, 51, 93, 75], ⟨78, true, (171739/1000000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (171739/1000000)⟩, ⟨47, true, (184229/1000000)⟩, ⟨147, true, (37503/250000)⟩, ⟨37, true, (52761/250000)⟩, ⟨36, true, (118627/500000)⟩, ⟨127, true, (6237/50000)⟩, ⟨149, true, (22977/200000)⟩, ⟨139, true, (69793/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨78, true, (171739/1000000)⟩, ⟨47, true, (184229/1000000)⟩, ⟨147, true, (37503/250000)⟩, ⟨37, true, (52761/250000)⟩, ⟨36, true, (118627/500000)⟩, ⟨127, true, (6237/50000)⟩, ⟨149, true, (22977/200000)⟩, ⟨129, true, (10103/100000)⟩, ⟨346, true, (94743/1000000)⟩, ⟨234, true, (55873/500000)⟩, ⟨29, true, (30553/250000)⟩, ⟨239, true, (23409/200000)⟩, ⟨478, true, (289339/1000000)⟩, ⟨136, true, (4243/12500)⟩, ⟨259, true, (429133/1000000)⟩, ⟨247, false, (113653/200000)⟩, ⟨14, true, (234201/500000)⟩, ⟨24, true, (395973/1000000)⟩, ⟨134, true, (703189/1000000)⟩, ⟨249, true, (721741/1000000)⟩, ⟨124, true, (703189/1000000)⟩, ⟨26, true, (209973/1000000)⟩, ⟨16, true, (74059/200000)⟩, ⟨17, true, (16839/125000)⟩, ⟨579, true, (39799/250000)⟩, ⟨479, true, (21523/100000)⟩, ⟨457, true, (66503/500000)⟩, ⟨467, true, (103339/1000000)⟩, ⟨267, true, (177079/1000000)⟩, ⟨569, true, (43759/250000)⟩, ⟨245, true, (60811/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 42, 50, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [9, 29, 19, 52, 11, 49, 32], ⟨256, true, (29543/250000)⟩⟩, ⟨.polynomial 54, [18, 25, 20, 59, 11, 27, 40], ⟨257, true, (177337/1000000)⟩⟩, ⟨.polynomial 70, [32, 46, 50, 7, 16, 4, 37], ⟨157, true, (118943/1000000)⟩⟩, ⟨.polynomial 22, [9, 31, 10, 30, 22, 48, 39], ⟨679, true, (111701/1000000)⟩⟩, ⟨.polynomial 56, [21, 48, 20, 58, 66, 29, 40], ⟨79, true, (2291/20000)⟩⟩, ⟨.polynomial 25, [6, 28, 7], ⟨14, true, (468953/1000000)⟩⟩, ⟨.polynomial 26, [7, 1, 31], ⟨49, true, (514009/1000000)⟩⟩, ⟨.polynomial 71, [65, 30, 4], ⟨15, true, (69331/200000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (69331/200000)⟩, ⟨49, true, (514009/1000000)⟩, ⟨14, true, (468953/1000000)⟩, ⟨79, true, (2291/20000)⟩, ⟨679, true, (111701/1000000)⟩, ⟨157, true, (118943/1000000)⟩, ⟨257, true, (177337/1000000)⟩, ⟨256, true, (29543/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 58, [66, 3, 32], ⟨59, true, (183373/500000)⟩⟩, ⟨.polynomial 27, [64, 8, 58], ⟨245, true, (76043/250000)⟩⟩, ⟨.polynomial 28, [8, 64, 34], ⟨259, true, (429533/1000000)⟩⟩, ⟨.polynomial 29, [16, 39, 56], ⟨126, true, (394819/1000000)⟩⟩, ⟨.polynomial 30, [40, 66, 8], ⟨269, true, (19089/50000)⟩⟩, ⟨.polynomial 65, [21, 65, 62], ⟨345, true, (280743/1000000)⟩⟩, ⟨.polynomial 66, [26, 29], ⟨248, true, (64307/500000)⟩⟩, ⟨.polynomial 33, [7], ⟨13, true, (69331/200000)⟩⟩]
def state53 : List Endpoint := [⟨13, true, (69331/200000)⟩, ⟨248, true, (64307/500000)⟩, ⟨345, true, (280743/1000000)⟩, ⟨269, true, (19089/50000)⟩, ⟨126, true, (394819/1000000)⟩, ⟨259, true, (429533/1000000)⟩, ⟨245, true, (76043/250000)⟩, ⟨59, true, (183373/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [2], ⟨135, false, (719257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [59, 72, 76, 38, 11, 37], ⟨146, true, (4937/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 73, 77, 39, 11, 37], ⟨469, true, (166557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 74, 78, 40, 10, 8, 67], ⟨569, true, (87627/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [58, 17, 43, 78, 24, 72, 33], ⟨367, true, (153723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [58, 45, 16, 79, 38, 11, 40], ⟨247, true, (77031/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [59, 46, 17, 80, 43, 21, 9], ⟨267, true, (8873/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [60, 47, 18, 81, 82, 72, 4], ⟨467, true, (20673/200000)⟩⟩]
def state54 : List Endpoint := [⟨467, true, (20673/200000)⟩, ⟨267, true, (8873/50000)⟩, ⟨247, true, (77031/200000)⟩, ⟨367, true, (153723/1000000)⟩, ⟨569, true, (87627/500000)⟩, ⟨469, true, (166557/1000000)⟩, ⟨146, true, (4937/31250)⟩, ⟨135, false, (719257/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [60, 6, 12, 79, 60], ⟨126, false, (625511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [61, 7, 13, 80, 60, 32], ⟨269, false, (614791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 8, 14, 81, 35, 44], ⟨346, true, (94753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [62, 52, 81, 5, 62], ⟨479, false, (19917/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 73, 5, 33, 18, 78, 77], ⟨457, true, (133051/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 74, 6, 34, 48, 35, 10], ⟨479, true, (43083/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 75, 7, 35, 19, 76, 10], ⟨579, true, (79719/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 27, 85, 8, 93, 53, 88], ⟨17, true, (67473/500000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (67473/500000)⟩, ⟨579, true, (79719/500000)⟩, ⟨479, true, (43083/200000)⟩, ⟨457, true, (133051/1000000)⟩, ⟨479, false, (19917/50000)⟩, ⟨346, true, (94753/1000000)⟩, ⟨269, false, (614791/1000000)⟩, ⟨126, false, (625511/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 81, 84, 5, 16, 26, 24], ⟨16, true, (185567/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [67, 82, 85, 6, 36, 34, 91], ⟨67, true, (16861/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [67, 16, 47, 7, 97, 51, 96], ⟨26, true, (52583/250000)⟩⟩, ⟨.polynomial 35, [11, 80], ⟨124, true, (140643/200000)⟩⟩, ⟨.polynomial 36, [12, 32], ⟨249, true, (180479/250000)⟩⟩, ⟨.polynomial 37, [13, 82], ⟨134, true, (140643/200000)⟩⟩, ⟨.polynomial 38, [3, 97, 93], ⟨24, true, (99083/250000)⟩⟩, ⟨.polynomial 39, [40, 7, 41], ⟨14, true, (469187/1000000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (469187/1000000)⟩, ⟨24, true, (99083/250000)⟩, ⟨134, true, (140643/200000)⟩, ⟨249, true, (180479/250000)⟩, ⟨124, true, (140643/200000)⟩, ⟨26, true, (52583/250000)⟩, ⟨67, true, (16861/125000)⟩, ⟨16, true, (185567/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨14, true, (469187/1000000)⟩, ⟨24, true, (99083/250000)⟩, ⟨134, true, (140643/200000)⟩, ⟨249, true, (180479/250000)⟩, ⟨124, true, (140643/200000)⟩, ⟨26, true, (52583/250000)⟩, ⟨67, true, (16861/125000)⟩, ⟨16, true, (185567/500000)⟩, ⟨17, true, (67473/500000)⟩, ⟨579, true, (79719/500000)⟩, ⟨479, true, (43083/200000)⟩, ⟨457, true, (133051/1000000)⟩, ⟨479, false, (19917/50000)⟩, ⟨346, true, (94753/1000000)⟩, ⟨269, false, (614791/1000000)⟩, ⟨467, true, (20673/200000)⟩, ⟨267, true, (8873/50000)⟩, ⟨247, true, (77031/200000)⟩, ⟨367, true, (153723/1000000)⟩, ⟨569, true, (87627/500000)⟩, ⟨135, false, (719257/1000000)⟩, ⟨13, true, (69331/200000)⟩, ⟨248, true, (64307/500000)⟩, ⟨245, true, (76043/250000)⟩, ⟨157, true, (118943/1000000)⟩, ⟨257, true, (177337/1000000)⟩, ⟨78, true, (171739/1000000)⟩, ⟨147, true, (37503/250000)⟩, ⟨149, true, (22977/200000)⟩, ⟨129, true, (10103/100000)⟩, ⟨234, true, (55873/500000)⟩, ⟨29, true, (30553/250000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 30, 37, 38, 40, 42, 46, 47, 49, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 40, [59, 8, 24], ⟨15, true, (346889/1000000)⟩⟩, ⟨.polynomial 42, [37, 56, 11], ⟨247, false, (7101/12500)⟩⟩, ⟨.polynomial 68, [27, 57, 11], ⟨259, true, (17191/40000)⟩⟩, ⟨.polynomial 59, [16, 56, 53], ⟨345, true, (280753/1000000)⟩⟩, ⟨.polynomial 43, [56, 22, 50], ⟨136, true, (339723/1000000)⟩⟩, ⟨.polynomial 44, [69, 8, 36, 35, 48], ⟨239, true, (58547/500000)⟩⟩, ⟨.polynomial 3, [7, 35, 69, 9, 43], ⟨29, true, (61141/500000)⟩⟩, ⟨.polynomial 45, [71, 9, 28, 37, 49], ⟨123, true, (63011/500000)⟩⟩]
def state57 : List Endpoint := [⟨123, true, (63011/500000)⟩, ⟨29, true, (61141/500000)⟩, ⟨239, true, (58547/500000)⟩, ⟨136, true, (339723/1000000)⟩, ⟨345, true, (280753/1000000)⟩, ⟨259, true, (17191/40000)⟩, ⟨247, false, (7101/12500)⟩, ⟨15, true, (346889/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 7, [0, 62, 65, 10, 40], ⟨234, true, (55883/500000)⟩⟩, ⟨.polynomial 8, [9, 65, 69, 13, 52], ⟨146, true, (158019/1000000)⟩⟩, ⟨.polynomial 61, [1, 0, 66, 12, 47], ⟨346, true, (23691/250000)⟩⟩, ⟨.polynomial 47, [73, 62, 10, 7, 31], ⟨45, true, (113667/500000)⟩⟩, ⟨.polynomial 12, [75, 40, 70, 16, 53], ⟨129, true, (101041/1000000)⟩⟩, ⟨.polynomial 49, [34, 41, 71, 15, 54], ⟨139, true, (69871/500000)⟩⟩, ⟨.polynomial 50, [16, 61, 0, 65, 34], ⟨149, true, (114921/1000000)⟩⟩, ⟨.polynomial 62, [32, 60, 70, 42, 27], ⟨127, true, (7809/62500)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (7809/62500)⟩, ⟨149, true, (114921/1000000)⟩, ⟨139, true, (69871/500000)⟩, ⟨129, true, (101041/1000000)⟩, ⟨45, true, (113667/500000)⟩, ⟨346, true, (23691/250000)⟩, ⟨146, true, (158019/1000000)⟩, ⟨234, true, (55883/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [37, 72, 11, 17, 23, 7, 53], ⟨36, true, (118861/500000)⟩⟩, ⟨.polynomial 67, [23, 39, 61, 18, 43, 73, 15], ⟨68, true, (123537/1000000)⟩⟩, ⟨.polynomial 16, [8, 73, 64, 21, 33, 5, 32], ⟨147, true, (9381/62500)⟩⟩, ⟨.polynomial 52, [7, 71, 30, 40, 78, 21, 39], ⟨47, true, (36889/200000)⟩⟩, ⟨.polynomial 53, [11, 39, 23, 73, 14, 70, 53], ⟨256, true, (118231/1000000)⟩⟩, ⟨.polynomial 54, [22, 30, 24, 80, 14, 32, 61], ⟨257, true, (4439/25000)⟩⟩, ⟨.polynomial 70, [45, 67, 71, 6, 19, 3, 58], ⟨157, true, (14891/125000)⟩⟩, ⟨.polynomial 22, [8, 39, 10, 38, 26, 69, 60], ⟨679, true, (111781/1000000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (111781/1000000)⟩, ⟨157, true, (14891/125000)⟩, ⟨257, true, (4439/25000)⟩, ⟨256, true, (118231/1000000)⟩, ⟨47, true, (36889/200000)⟩, ⟨147, true, (9381/62500)⟩, ⟨68, true, (123537/1000000)⟩, ⟨36, true, (118861/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 56, [25, 69, 24, 79, 87, 34, 61], ⟨79, true, (28673/250000)⟩⟩, ⟨.polynomial 25, [5, 33, 6], ⟨14, true, (469487/1000000)⟩⟩, ⟨.polynomial 57, [86, 8, 74], ⟨48, true, (309537/1000000)⟩⟩, ⟨.polynomial 26, [7, 2, 37], ⟨49, true, (64319/125000)⟩⟩, ⟨.polynomial 71, [87, 36, 5], ⟨15, true, (173537/500000)⟩⟩, ⟨.polynomial 58, [88, 4, 38], ⟨59, true, (36713/100000)⟩⟩, ⟨.polynomial 27, [86, 9, 80], ⟨245, true, (304231/1000000)⟩⟩, ⟨.polynomial 28, [9, 86, 40], ⟨259, true, (214999/500000)⟩⟩]
def state60 : List Endpoint := [⟨259, true, (214999/500000)⟩, ⟨245, true, (304231/1000000)⟩, ⟨59, true, (36713/100000)⟩, ⟨15, true, (173537/500000)⟩, ⟨49, true, (64319/125000)⟩, ⟨48, true, (309537/1000000)⟩, ⟨14, true, (469487/1000000)⟩, ⟨79, true, (28673/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨259, true, (214999/500000)⟩, ⟨245, true, (304231/1000000)⟩, ⟨59, true, (36713/100000)⟩, ⟨15, true, (173537/500000)⟩, ⟨49, true, (64319/125000)⟩, ⟨48, true, (309537/1000000)⟩, ⟨14, true, (469487/1000000)⟩, ⟨79, true, (28673/250000)⟩, ⟨679, true, (111781/1000000)⟩, ⟨157, true, (14891/125000)⟩, ⟨257, true, (4439/25000)⟩, ⟨256, true, (118231/1000000)⟩, ⟨47, true, (36889/200000)⟩, ⟨147, true, (9381/62500)⟩, ⟨36, true, (118861/500000)⟩, ⟨127, true, (7809/62500)⟩, ⟨149, true, (114921/1000000)⟩, ⟨129, true, (101041/1000000)⟩, ⟨346, true, (23691/250000)⟩, ⟨234, true, (55883/500000)⟩, ⟨29, true, (61141/500000)⟩, ⟨136, true, (339723/1000000)⟩, ⟨24, true, (99083/250000)⟩, ⟨134, true, (140643/200000)⟩, ⟨249, true, (180479/250000)⟩, ⟨124, true, (140643/200000)⟩, ⟨26, true, (52583/250000)⟩, ⟨16, true, (185567/500000)⟩, ⟨17, true, (67473/500000)⟩, ⟨579, true, (79719/500000)⟩, ⟨479, true, (43083/200000)⟩, ⟨267, true, (8873/50000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 25, 27, 33, 34, 35, 36, 37, 39, 40, 41, 42, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 29, [15, 31, 46], ⟨126, true, (98851/250000)⟩⟩, ⟨.polynomial 30, [32, 56, 9], ⟨269, true, (382241/1000000)⟩⟩, ⟨.polynomial 65, [20, 55, 52], ⟨345, true, (70191/250000)⟩⟩, ⟨.polynomial 33, [6], ⟨13, true, (173537/500000)⟩⟩, ⟨.polynomial 34, [1], ⟨135, false, (179809/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [48, 61, 65, 31, 11, 30], ⟨146, true, (158059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 62, 66, 32, 10, 30], ⟨469, true, (83327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 63, 67, 33, 9, 7, 56], ⟨569, true, (175369/1000000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (175369/1000000)⟩, ⟨469, true, (83327/500000)⟩, ⟨146, true, (158059/1000000)⟩, ⟨135, false, (179809/250000)⟩, ⟨13, true, (173537/500000)⟩, ⟨345, true, (70191/250000)⟩, ⟨269, true, (382241/1000000)⟩, ⟨126, true, (98851/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [47, 17, 36, 67, 22, 61, 29], ⟨367, true, (4809/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [47, 38, 16, 68, 31, 10, 33], ⟨247, true, (48167/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 39, 17, 69, 36, 21, 8], ⟨267, true, (88841/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 40, 18, 70, 71, 61, 4], ⟨467, true, (51689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [49, 6, 11, 68, 49], ⟨126, false, (156359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [50, 7, 12, 69, 49, 30], ⟨269, false, (122943/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [51, 8, 13, 70, 33, 37], ⟨346, true, (94769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [51, 45, 70, 5, 51], ⟨479, false, (398159/1000000)⟩⟩]
def state62 : List Endpoint := [⟨479, false, (398159/1000000)⟩, ⟨346, true, (94769/1000000)⟩, ⟨269, false, (122943/200000)⟩, ⟨126, false, (156359/250000)⟩, ⟨467, true, (51689/500000)⟩, ⟨267, true, (88841/500000)⟩, ⟨247, true, (48167/125000)⟩, ⟨367, true, (4809/31250)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 62, 5, 31, 17, 67, 66], ⟨457, true, (5323/40000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 63, 6, 32, 41, 33, 10], ⟨479, true, (215513/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 64, 7, 33, 18, 65, 10], ⟨579, true, (31913/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 27, 74, 8, 82, 46, 77], ⟨17, true, (67539/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [55, 70, 73, 5, 16, 26, 23], ⟨16, true, (46447/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 15, 42, 6, 85, 43, 84], ⟨26, true, (210569/1000000)⟩⟩, ⟨.polynomial 35, [10, 68], ⟨124, true, (175807/250000)⟩⟩, ⟨.polynomial 36, [11, 31], ⟨249, true, (722009/1000000)⟩⟩]
def state63 : List Endpoint := [⟨249, true, (722009/1000000)⟩, ⟨124, true, (175807/250000)⟩, ⟨26, true, (210569/1000000)⟩, ⟨16, true, (46447/125000)⟩, ⟨17, true, (67539/500000)⟩, ⟨579, true, (31913/200000)⟩, ⟨479, true, (215513/1000000)⟩, ⟨457, true, (5323/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 37, [12, 70], ⟨134, true, (175807/250000)⟩⟩, ⟨.polynomial 38, [3, 85, 81], ⟨24, true, (396569/1000000)⟩⟩, ⟨.polynomial 39, [38, 6, 39], ⟨14, true, (469619/1000000)⟩⟩, ⟨.polynomial 40, [86, 7, 36], ⟨15, true, (173603/500000)⟩⟩, ⟨.polynomial 42, [64, 83, 10], ⟨247, false, (283991/500000)⟩⟩, ⟨.polynomial 68, [39, 84, 10], ⟨259, true, (3441/8000)⟩⟩, ⟨.polynomial 59, [15, 83, 80], ⟨345, true, (280769/1000000)⟩⟩, ⟨.polynomial 43, [83, 22, 77], ⟨136, true, (21243/62500)⟩⟩]
def state64 : List Endpoint := [⟨136, true, (21243/62500)⟩, ⟨345, true, (280769/1000000)⟩, ⟨259, true, (3441/8000)⟩, ⟨247, false, (283991/500000)⟩, ⟨15, true, (173603/500000)⟩, ⟨14, true, (469619/1000000)⟩, ⟨24, true, (396569/1000000)⟩, ⟨134, true, (175807/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨136, true, (21243/62500)⟩, ⟨345, true, (280769/1000000)⟩, ⟨259, true, (3441/8000)⟩, ⟨247, false, (283991/500000)⟩, ⟨15, true, (173603/500000)⟩, ⟨14, true, (469619/1000000)⟩, ⟨24, true, (396569/1000000)⟩, ⟨134, true, (175807/250000)⟩, ⟨249, true, (722009/1000000)⟩, ⟨124, true, (175807/250000)⟩, ⟨26, true, (210569/1000000)⟩, ⟨16, true, (46447/125000)⟩, ⟨17, true, (67539/500000)⟩, ⟨579, true, (31913/200000)⟩, ⟨479, true, (215513/1000000)⟩, ⟨457, true, (5323/40000)⟩, ⟨479, false, (398159/1000000)⟩, ⟨269, false, (122943/200000)⟩, ⟨467, true, (51689/500000)⟩, ⟨267, true, (88841/500000)⟩, ⟨247, true, (48167/125000)⟩, ⟨569, true, (175369/1000000)⟩, ⟨135, false, (179809/250000)⟩, ⟨13, true, (173537/500000)⟩, ⟨245, true, (304231/1000000)⟩, ⟨48, true, (309537/1000000)⟩, ⟨147, true, (9381/62500)⟩, ⟨149, true, (114921/1000000)⟩, ⟨129, true, (101041/1000000)⟩, ⟨234, true, (55883/500000)⟩, ⟨29, true, (61141/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 27, 28, 33, 37, 45, 48, 49, 51, 52, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 60, [18, 46, 42], ⟨478, true, (144689/500000)⟩⟩, ⟨.polynomial 44, [63, 9, 31, 30, 42], ⟨239, true, (117121/1000000)⟩⟩, ⟨.polynomial 3, [8, 30, 63, 10, 38], ⟨29, true, (30581/250000)⟩⟩, ⟨.polynomial 45, [65, 10, 26, 32, 43], ⟨123, true, (126089/1000000)⟩⟩, ⟨.polynomial 69, [27, 56, 63, 11, 44], ⟨138, true, (118207/1000000)⟩⟩, ⟨.polynomial 7, [1, 57, 60, 12, 36], ⟨234, true, (111777/1000000)⟩⟩, ⟨.polynomial 8, [11, 60, 64, 15, 47], ⟨146, true, (158079/1000000)⟩⟩, ⟨.polynomial 61, [1, 0, 61, 14, 43], ⟨346, true, (3791/40000)⟩⟩]
def state65 : List Endpoint := [⟨346, true, (3791/40000)⟩, ⟨146, true, (158079/1000000)⟩, ⟨234, true, (111777/1000000)⟩, ⟨138, true, (118207/1000000)⟩, ⟨123, true, (126089/1000000)⟩, ⟨29, true, (30581/250000)⟩, ⟨239, true, (117121/1000000)⟩, ⟨478, true, (144689/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 47, [68, 57, 12, 9, 30], ⟨45, true, (14217/62500)⟩⟩, ⟨.polynomial 12, [70, 36, 65, 18, 48], ⟨129, true, (101047/1000000)⟩⟩, ⟨.polynomial 49, [33, 37, 66, 17, 49], ⟨139, true, (8739/62500)⟩⟩, ⟨.polynomial 50, [18, 56, 0, 60, 33], ⟨149, true, (5747/50000)⟩⟩, ⟨.polynomial 62, [32, 55, 65, 38, 28], ⟨127, true, (125063/1000000)⟩⟩, ⟨.polynomial 63, [36, 33, 63, 19, 25, 7, 49], ⟨37, true, (211889/1000000)⟩⟩, ⟨.polynomial 16, [7, 67, 58, 22, 32, 4, 31], ⟨147, true, (150141/1000000)⟩⟩, ⟨.polynomial 52, [6, 65, 30, 38, 72, 22, 37], ⟨47, true, (184559/1000000)⟩⟩]
def state66 : List Endpoint := [⟨47, true, (184559/1000000)⟩, ⟨147, true, (150141/1000000)⟩, ⟨37, true, (211889/1000000)⟩, ⟨127, true, (125063/1000000)⟩, ⟨149, true, (5747/50000)⟩, ⟨139, true, (8739/62500)⟩, ⟨129, true, (101047/1000000)⟩, ⟨45, true, (14217/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [0, 11, 15, 39, 41, 66, 49], ⟨78, true, (172321/1000000)⟩⟩, ⟨.polynomial 53, [11, 38, 25, 68, 15, 65, 49], ⟨256, true, (118263/1000000)⟩⟩, ⟨.polynomial 54, [24, 31, 26, 75, 15, 33, 56], ⟨257, true, (177687/1000000)⟩⟩, ⟨.polynomial 70, [43, 62, 66, 6, 21, 4, 54], ⟨157, true, (119229/1000000)⟩⟩, ⟨.polynomial 22, [8, 39, 10, 38, 28, 64, 56], ⟨679, true, (55913/500000)⟩⟩, ⟨.polynomial 56, [27, 64, 26, 74, 82, 35, 57], ⟨79, true, (114773/1000000)⟩⟩, ⟨.polynomial 25, [6, 34, 7], ⟨14, true, (234889/500000)⟩⟩, ⟨.polynomial 26, [7, 1, 37], ⟨49, true, (102969/200000)⟩⟩]
def state67 : List Endpoint := [⟨49, true, (102969/200000)⟩, ⟨14, true, (234889/500000)⟩, ⟨79, true, (114773/1000000)⟩, ⟨679, true, (55913/500000)⟩, ⟨157, true, (119229/1000000)⟩, ⟨257, true, (177687/1000000)⟩, ⟨256, true, (118263/1000000)⟩, ⟨78, true, (172321/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [81, 36, 4], ⟨15, true, (347307/1000000)⟩⟩, ⟨.polynomial 58, [82, 3, 38], ⟨59, true, (183669/500000)⟩⟩, ⟨.polynomial 27, [80, 8, 74], ⟨245, true, (304263/1000000)⟩⟩, ⟨.polynomial 28, [8, 80, 40], ⟨259, true, (107563/250000)⟩⟩, ⟨.polynomial 29, [15, 47, 72], ⟨126, true, (79149/200000)⟩⟩, ⟨.polynomial 30, [48, 82, 8], ⟨269, true, (95627/250000)⟩⟩, ⟨.polynomial 65, [22, 81, 78], ⟨345, true, (11231/40000)⟩⟩, ⟨.polynomial 66, [30, 34], ⟨248, true, (128711/1000000)⟩⟩]
def state68 : List Endpoint := [⟨248, true, (128711/1000000)⟩, ⟨345, true, (11231/40000)⟩, ⟨269, true, (95627/250000)⟩, ⟨126, true, (79149/200000)⟩, ⟨259, true, (107563/250000)⟩, ⟨245, true, (304263/1000000)⟩, ⟨59, true, (183669/500000)⟩, ⟨15, true, (347307/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 33, [7], ⟨13, true, (347307/1000000)⟩⟩, ⟨.polynomial 34, [2], ⟨135, false, (28769/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [75, 88, 92, 44, 11, 43], ⟨146, true, (1581/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [76, 89, 93, 45, 11, 43], ⟨469, true, (83353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [77, 90, 94, 46, 10, 8, 83], ⟨569, true, (175431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 50, 15, 94, 43, 10, 45], ⟨247, true, (96361/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 51, 16, 95, 48, 20, 8], ⟨267, true, (88907/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 52, 17, 96, 97, 87, 3], ⟨467, true, (51693/500000)⟩⟩]
def state69 : List Endpoint := [⟨467, true, (51693/500000)⟩, ⟨267, true, (88907/500000)⟩, ⟨247, true, (96361/250000)⟩, ⟨569, true, (175431/1000000)⟩, ⟨469, true, (83353/500000)⟩, ⟨146, true, (1581/10000)⟩, ⟨135, false, (28769/40000)⟩, ⟨13, true, (347307/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨467, true, (51693/500000)⟩, ⟨267, true, (88907/500000)⟩, ⟨247, true, (96361/250000)⟩, ⟨569, true, (175431/1000000)⟩, ⟨146, true, (1581/10000)⟩, ⟨135, false, (28769/40000)⟩, ⟨13, true, (347307/1000000)⟩, ⟨248, true, (128711/1000000)⟩, ⟨126, true, (79149/200000)⟩, ⟨259, true, (107563/250000)⟩, ⟨245, true, (304263/1000000)⟩, ⟨15, true, (347307/1000000)⟩, ⟨14, true, (234889/500000)⟩, ⟨679, true, (55913/500000)⟩, ⟨157, true, (119229/1000000)⟩, ⟨257, true, (177687/1000000)⟩, ⟨78, true, (172321/1000000)⟩, ⟨47, true, (184559/1000000)⟩, ⟨147, true, (150141/1000000)⟩, ⟨37, true, (211889/1000000)⟩, ⟨127, true, (125063/1000000)⟩, ⟨149, true, (5747/50000)⟩, ⟨129, true, (101047/1000000)⟩, ⟨234, true, (111777/1000000)⟩, ⟨29, true, (30581/250000)⟩, ⟨136, true, (21243/62500)⟩, ⟨247, false, (283991/500000)⟩, ⟨24, true, (396569/1000000)⟩, ⟨134, true, (175807/250000)⟩, ⟨249, true, (722009/1000000)⟩, ⟨16, true, (46447/125000)⟩, ⟨479, true, (215513/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 34, 37, 40, 43, 46, 47, 48, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [37, 4, 8, 55, 37], ⟨126, false, (125079/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [38, 5, 9, 56, 37, 23], ⟨269, false, (614673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [39, 6, 10, 57, 25, 30], ⟨346, true, (94777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [29, 3, 4, 58, 32, 34], ⟨469, true, (16671/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [40, 35, 58, 6, 40], ⟨479, false, (398051/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [4, 50, 6, 25, 15, 55, 54], ⟨457, true, (133089/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [5, 51, 7, 26, 35, 27, 2], ⟨479, true, (215567/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 52, 8, 27, 16, 53, 10], ⟨579, true, (31927/200000)⟩⟩]
def state70 : List Endpoint := [⟨579, true, (31927/200000)⟩, ⟨479, true, (215567/1000000)⟩, ⟨457, true, (133089/1000000)⟩, ⟨479, false, (398051/1000000)⟩, ⟨469, true, (16671/100000)⟩, ⟨346, true, (94777/1000000)⟩, ⟨269, false, (614673/1000000)⟩, ⟨126, false, (125079/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 21, 62, 9, 69, 38, 65], ⟨17, true, (33787/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [44, 58, 61, 6, 15, 21, 20], ⟨16, true, (18591/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [45, 59, 62, 7, 29, 27, 68], ⟨67, true, (135123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 15, 36, 8, 73, 38, 72], ⟨26, true, (105359/500000)⟩⟩, ⟨.polynomial 35, [12, 57], ⟨124, true, (175809/250000)⟩⟩, ⟨.polynomial 36, [13, 26], ⟨249, true, (361031/500000)⟩⟩, ⟨.polynomial 37, [14, 59], ⟨134, true, (175809/250000)⟩⟩, ⟨.polynomial 38, [3, 74, 70], ⟨24, true, (198359/500000)⟩⟩]
def state71 : List Endpoint := [⟨24, true, (198359/500000)⟩, ⟨134, true, (175809/250000)⟩, ⟨249, true, (361031/500000)⟩, ⟨124, true, (175809/250000)⟩, ⟨26, true, (105359/500000)⟩, ⟨67, true, (135123/1000000)⟩, ⟨16, true, (18591/50000)⟩, ⟨17, true, (33787/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 39, [33, 7, 34], ⟨14, true, (58731/125000)⟩⟩, ⟨.polynomial 40, [75, 8, 31], ⟨15, true, (347377/1000000)⟩⟩, ⟨.polynomial 42, [54, 72, 11], ⟨247, false, (70991/125000)⟩⟩, ⟨.polynomial 68, [34, 73, 11], ⟨259, true, (215161/500000)⟩⟩, ⟨.polynomial 59, [17, 72, 69], ⟨345, true, (280777/1000000)⟩⟩, ⟨.polynomial 60, [21, 68, 64], ⟨478, true, (144693/500000)⟩⟩, ⟨.polynomial 44, [84, 8, 46, 45, 64], ⟨239, true, (117137/1000000)⟩⟩, ⟨.polynomial 3, [7, 45, 84, 9, 60], ⟨29, true, (122349/1000000)⟩⟩]
def state72 : List Endpoint := [⟨29, true, (122349/1000000)⟩, ⟨239, true, (117137/1000000)⟩, ⟨478, true, (144693/500000)⟩, ⟨345, true, (280777/1000000)⟩, ⟨259, true, (215161/500000)⟩, ⟨247, false, (70991/125000)⟩, ⟨15, true, (347377/1000000)⟩, ⟨14, true, (58731/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 45, [86, 9, 30, 47, 65], ⟨123, true, (63063/500000)⟩⟩, ⟨.polynomial 7, [0, 78, 81, 10, 57], ⟨234, true, (111783/1000000)⟩⟩, ⟨.polynomial 8, [9, 81, 85, 13, 68], ⟨146, true, (158111/1000000)⟩⟩, ⟨.polynomial 61, [1, 0, 82, 12, 64], ⟨346, true, (94781/1000000)⟩⟩, ⟨.polynomial 72, [83, 21, 14, 28, 9], ⟨469, true, (20843/125000)⟩⟩, ⟨.polynomial 47, [89, 79, 11, 8, 34], ⟨45, true, (113773/500000)⟩⟩, ⟨.polynomial 12, [91, 51, 87, 17, 70], ⟨129, true, (101051/1000000)⟩⟩, ⟨.polynomial 49, [37, 52, 88, 16, 71], ⟨139, true, (139869/1000000)⟩⟩]
def state73 : List Endpoint := [⟨139, true, (139869/1000000)⟩, ⟨129, true, (101051/1000000)⟩, ⟨45, true, (113773/500000)⟩, ⟨469, true, (20843/125000)⟩, ⟨346, true, (94781/1000000)⟩, ⟨146, true, (158111/1000000)⟩, ⟨234, true, (111783/1000000)⟩, ⟨123, true, (63063/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨139, true, (139869/1000000)⟩, ⟨129, true, (101051/1000000)⟩, ⟨45, true, (113773/500000)⟩, ⟨469, true, (20843/125000)⟩, ⟨346, true, (94781/1000000)⟩, ⟨146, true, (158111/1000000)⟩, ⟨234, true, (111783/1000000)⟩, ⟨29, true, (122349/1000000)⟩, ⟨239, true, (117137/1000000)⟩, ⟨478, true, (144693/500000)⟩, ⟨259, true, (215161/500000)⟩, ⟨247, false, (70991/125000)⟩, ⟨14, true, (58731/125000)⟩, ⟨24, true, (198359/500000)⟩, ⟨134, true, (175809/250000)⟩, ⟨249, true, (361031/500000)⟩, ⟨124, true, (175809/250000)⟩, ⟨26, true, (105359/500000)⟩, ⟨67, true, (135123/1000000)⟩, ⟨16, true, (18591/50000)⟩, ⟨17, true, (33787/250000)⟩, ⟨579, true, (31927/200000)⟩, ⟨479, true, (215567/1000000)⟩, ⟨457, true, (133089/1000000)⟩, ⟨479, false, (398051/1000000)⟩, ⟨269, false, (614673/1000000)⟩, ⟨467, true, (51693/500000)⟩, ⟨267, true, (88907/500000)⟩, ⟨247, true, (96361/250000)⟩, ⟨569, true, (175431/1000000)⟩, ⟨135, false, (28769/40000)⟩, ⟨13, true, (347307/1000000)⟩, ⟨248, true, (128711/1000000)⟩, ⟨245, true, (304263/1000000)⟩, ⟨78, true, (172321/1000000)⟩, ⟨147, true, (150141/1000000)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 37, 38, 39, 42, 48, 50, 65, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 50, [14, 46, 0, 50, 30], ⟨149, true, (2299/20000)⟩⟩, ⟨.polynomial 62, [29, 45, 55, 36, 25], ⟨127, true, (125133/1000000)⟩⟩, ⟨.polynomial 67, [20, 34, 45, 15, 36, 57, 13], ⟨68, true, (24761/200000)⟩⟩, ⟨.polynomial 16, [8, 57, 48, 18, 29, 4, 28], ⟨147, true, (75083/500000)⟩⟩, ⟨.polynomial 52, [6, 55, 27, 35, 62, 18, 34], ⟨47, true, (92311/500000)⟩⟩, ⟨.polynomial 53, [11, 34, 20, 57, 13, 54, 41], ⟨256, true, (2957/25000)⟩⟩, ⟨.polynomial 54, [19, 27, 21, 64, 13, 29, 47], ⟨257, true, (88881/500000)⟩⟩, ⟨.polynomial 70, [40, 51, 55, 5, 17, 3, 45], ⟨157, true, (59643/500000)⟩⟩]
def state74 : List Endpoint := [⟨157, true, (59643/500000)⟩, ⟨257, true, (88881/500000)⟩, ⟨256, true, (2957/25000)⟩, ⟨47, true, (92311/500000)⟩, ⟨147, true, (75083/500000)⟩, ⟨68, true, (24761/200000)⟩, ⟨127, true, (125133/1000000)⟩, ⟨149, true, (2299/20000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 22, [7, 35, 9, 34, 23, 53, 47], ⟨679, true, (111853/1000000)⟩⟩, ⟨.polynomial 56, [22, 53, 21, 63, 69, 31, 48], ⟨79, true, (114819/1000000)⟩⟩, ⟨.polynomial 25, [5, 30, 6], ⟨14, true, (29371/62500)⟩⟩, ⟨.polynomial 57, [70, 8, 58], ⟨48, true, (61961/200000)⟩⟩, ⟨.polynomial 71, [70, 32, 4], ⟨15, true, (173717/500000)⟩⟩, ⟨.polynomial 58, [71, 3, 34], ⟨59, true, (183727/500000)⟩⟩, ⟨.polynomial 28, [7, 68, 35], ⟨259, true, (430397/1000000)⟩⟩, ⟨.polynomial 29, [13, 42, 60], ⟨126, true, (395947/1000000)⟩⟩]
def state75 : List Endpoint := [⟨126, true, (395947/1000000)⟩, ⟨259, true, (430397/1000000)⟩, ⟨59, true, (183727/500000)⟩, ⟨15, true, (173717/500000)⟩, ⟨48, true, (61961/200000)⟩, ⟨14, true, (29371/62500)⟩, ⟨79, true, (114819/1000000)⟩, ⟨679, true, (111853/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨126, true, (395947/1000000)⟩, ⟨259, true, (430397/1000000)⟩, ⟨59, true, (183727/500000)⟩, ⟨15, true, (173717/500000)⟩, ⟨48, true, (61961/200000)⟩, ⟨14, true, (29371/62500)⟩, ⟨79, true, (114819/1000000)⟩, ⟨679, true, (111853/1000000)⟩, ⟨256, true, (2957/25000)⟩, ⟨147, true, (75083/500000)⟩, ⟨68, true, (24761/200000)⟩, ⟨129, true, (101051/1000000)⟩, ⟨469, true, (20843/125000)⟩, ⟨346, true, (94781/1000000)⟩, ⟨234, true, (111783/1000000)⟩, ⟨478, true, (144693/500000)⟩, ⟨134, true, (175809/250000)⟩, ⟨249, true, (361031/500000)⟩, ⟨124, true, (175809/250000)⟩, ⟨26, true, (105359/500000)⟩, ⟨16, true, (18591/50000)⟩, ⟨579, true, (31927/200000)⟩, ⟨267, true, (88907/500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 17, 19, 20, 22, 25, 30, 31, 32, 33, 35, 37, 43, 53, 54, 55, 56, 58, 61, 62, 63, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 30, [22, 34, 7], ⟨269, true, (382667/1000000)⟩⟩, ⟨.polynomial 65, [14, 33, 32], ⟨345, true, (280781/1000000)⟩⟩, ⟨.polynomial 33, [5], ⟨13, true, (173717/500000)⟩⟩, ⟨.polynomial 73, [19], ⟨145, false, (74191/250000)⟩⟩, ⟨.polynomial 34, [2], ⟨135, false, (719219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [32, 40, 44, 24, 10, 23], ⟨146, true, (158123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [32, 27, 12, 44, 25, 14, 5], ⟨267, true, (177893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [33, 28, 13, 45, 46, 38, 19], ⟨467, true, (103391/1000000)⟩⟩]
def state76 : List Endpoint := [⟨467, true, (103391/1000000)⟩, ⟨267, true, (177893/1000000)⟩, ⟨146, true, (158123/1000000)⟩, ⟨135, false, (719219/1000000)⟩, ⟨145, false, (74191/250000)⟩, ⟨13, true, (173717/500000)⟩, ⟨345, true, (280781/1000000)⟩, ⟨269, true, (382667/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [33, 2, 8, 43, 32, 19], ⟨269, false, (12293/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [34, 3, 9, 44, 23, 25], ⟨346, true, (47391/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [1, 17, 44, 3, 50, 30, 47], ⟨17, true, (135187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [34, 42, 43, 1, 8, 16, 14], ⟨16, true, (185977/500000)⟩⟩]
def state77 : List Endpoint := [⟨16, true, (185977/500000)⟩, ⟨17, true, (135187/1000000)⟩, ⟨346, true, (47391/500000)⟩, ⟨269, false, (12293/20000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-29371/62500),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-183727/500000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-361031/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-430397/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-175809/250000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((719219/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-175809/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-185977/500000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-144693/500000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-135187/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-103391/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-158123/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-75083/500000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-24761/200000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-61961/200000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [((719219/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor34 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (29371/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((29371/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (183727/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((183727/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (361031/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((361031/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (430397/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((430397/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (175809/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((175809/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (719219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((719219/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (74191/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((74191/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (185977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((185977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (144693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((144693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (135187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((135187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (103391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((103391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (158123/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((158123/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (75083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((75083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (24761/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((24761/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (61961/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((61961/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (280781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((280781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15653/125000),(397917/1000000)), ((62757/500000),(273189/500000)), ((579703/1000000),(433853/500000)), ((579703/1000000),(164013/200000)), ((579703/1000000),(164013/200000)), ((59463/100000),(866173/1000000)), ((664291/1000000),(173561/200000)), ((169421/500000),(676583/1000000)), ((218141/1000000),(110003/250000)), ((117547/250000),(707751/1000000)), ((74813/100000),1), ((15653/125000),(229203/500000)), ((62757/500000),(392601/1000000)), ((411321/500000),1)]

def box0 : Box := [((31/251),(406559/1000000)), ((31/251),(31657/55000)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((273671/500000),(220/251)), ((593441/1000000),(220/251)), ((370523/1000000),(220/251)), ((8993/50000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((176737/250000),1), ((31/251),(275191/500000)), ((31/251),(411963/1000000)), ((383843/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(406559/1000000)⟩, ⟨0,5,true,(593441/1000000)⟩, ⟨1,4,true,(542737/1000000)⟩, ⟨1,12,false,(457263/1000000)⟩, ⟨2,12,false,(411963/1000000)⟩, ⟨2,13,true,(383843/500000)⟩, ⟨3,4,true,(273671/500000)⟩, ⟨4,10,true,(176737/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(406559/1000000)), ((31/251),(31657/55000)), ((267687/500000),(220/251)), ((559949/1000000),(220/251)), ((273671/500000),(845169/1000000)), ((593441/1000000),(871131/1000000)), ((248757/500000),(220/251)), ((8993/50000),(182553/250000)), ((180821/1000000),(513769/1000000)), ((88279/250000),(743379/1000000)), ((176737/250000),1), ((31/251),(546331/1000000)), ((31/251),(411963/1000000)), ((383843/500000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(552873/1000000)⟩, ⟨6,4,false,(845169/1000000)⟩, ⟨7,3,true,(559949/1000000)⟩, ⟨8,5,false,(871131/1000000)⟩, ⟨9,6,true,(248757/500000)⟩, ⟨10,11,false,(546331/1000000)⟩, ⟨11,8,true,(180821/1000000)⟩, ⟨12,7,false,(182553/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(406559/1000000)), ((31/251),(31657/55000)), ((267687/500000),(220/251)), ((559949/1000000),(220/251)), ((273671/500000),(845169/1000000)), ((593441/1000000),(871131/1000000)), ((126227/200000),(220/251)), ((230747/1000000),(717709/1000000)), ((43301/200000),(23633/50000)), ((210533/500000),(723721/1000000)), ((176737/250000),1), ((31/251),(546331/1000000)), ((31/251),(411963/1000000)), ((383843/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(147191/200000)⟩, ⟨14,7,false,(717709/1000000)⟩, ⟨15,9,false,(723721/1000000)⟩, ⟨16,7,true,(230747/1000000)⟩, ⟨17,8,false,(23633/50000)⟩, ⟨17,9,true,(210533/500000)⟩, ⟨18,8,true,(43301/200000)⟩, ⟨19,6,true,(126227/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(406559/1000000)), ((124393/1000000),(139963/250000)), ((273671/500000),(875607/1000000)), ((559949/1000000),(845169/1000000)), ((559949/1000000),(845169/1000000)), ((593441/1000000),(871131/1000000)), ((126227/200000),(220/251)), ((230747/1000000),(717709/1000000)), ((43301/200000),(23633/50000)), ((210533/500000),(723721/1000000)), ((176737/250000),1), ((31/251),(546331/1000000)), ((124393/1000000),(411963/1000000)), ((383843/500000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(871131/1000000)⟩, ⟨21,2,true,(273671/500000)⟩, ⟨22,2,false,(875607/1000000)⟩, ⟨23,12,true,(124393/1000000)⟩, ⟨24,1,true,(124393/1000000)⟩, ⟨25,3,false,(845169/1000000)⟩, ⟨25,4,true,(559949/1000000)⟩, ⟨26,1,false,(139963/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123799/1000000),(80239/200000)), ((62221/500000),(139963/250000)), ((559949/1000000),(875607/1000000)), ((559949/1000000),(845169/1000000)), ((559949/1000000),(845169/1000000)), ((118747/200000),(871131/1000000)), ((126227/200000),(220/251)), ((230747/1000000),(717709/1000000)), ((43301/200000),(23633/50000)), ((210533/500000),(723721/1000000)), ((176737/250000),1), ((123807/1000000),(133841/250000)), ((62221/500000),(411963/1000000)), ((383843/500000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(559949/1000000)⟩, ⟨28,0,true,(123799/1000000)⟩, ⟨29,1,true,(62221/500000)⟩, ⟨30,11,false,(133841/250000)⟩, ⟨0,0,false,(80239/200000)⟩, ⟨0,5,true,(118747/200000)⟩, ⟨31,12,true,(62221/500000)⟩, ⟨32,11,true,(123807/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123799/1000000),(80239/200000)), ((62221/500000),(139963/250000)), ((559949/1000000),(435539/500000)), ((571291/1000000),(845169/1000000)), ((559949/1000000),(4141/5000)), ((118747/200000),(867853/1000000)), ((126227/200000),(220/251)), ((230747/1000000),(717709/1000000)), ((43301/200000),(23633/50000)), ((210533/500000),(723721/1000000)), ((45903/62500),1), ((123807/1000000),(133841/250000)), ((62221/500000),(398567/1000000)), ((804427/1000000),1)]
def cutGroup5 : List Cut := [⟨2,12,false,(398567/1000000)⟩, ⟨2,13,true,(804427/1000000)⟩, ⟨4,2,false,(435539/500000)⟩, ⟨4,10,true,(45903/62500)⟩, ⟨33,4,false,(422193/500000)⟩, ⟨5,3,true,(571291/1000000)⟩, ⟨6,4,false,(4141/5000)⟩, ⟨8,5,false,(867853/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123799/1000000),(80239/200000)), ((62221/500000),(139963/250000)), ((559949/1000000),(435539/500000)), ((571291/1000000),(845169/1000000)), ((559949/1000000),(4141/5000)), ((118747/200000),(867853/1000000)), ((126227/200000),(220/251)), ((151907/500000),(43379/62500)), ((43301/200000),(450571/1000000)), ((465143/1000000),(89097/125000)), ((45903/62500),1), ((123807/1000000),(475817/1000000)), ((62221/500000),(398567/1000000)), ((804427/1000000),1)]
def cutGroup6 : List Cut := [⟨10,11,false,(475817/1000000)⟩, ⟨12,7,false,(43379/62500)⟩, ⟨13,9,false,(718821/1000000)⟩, ⟨15,9,false,(89097/125000)⟩, ⟨16,7,true,(238727/1000000)⟩, ⟨17,8,false,(450571/1000000)⟩, ⟨17,9,true,(465143/1000000)⟩, ⟨34,7,true,(151907/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62279/500000),(80239/200000)), ((62559/500000),(139963/250000)), ((559949/1000000),(870943/1000000)), ((571291/1000000),(4141/5000)), ((559949/1000000),(4141/5000)), ((118747/200000),(867853/1000000)), ((652949/1000000),(220/251)), ((151907/500000),(43379/62500)), ((108721/500000),(450571/1000000)), ((465143/1000000),(89097/125000)), ((45903/62500),1), ((62279/500000),(475817/1000000)), ((62559/500000),(398567/1000000)), ((804427/1000000),1)]
def cutGroup7 : List Cut := [⟨18,8,true,(108721/500000)⟩, ⟨19,6,true,(652949/1000000)⟩, ⟨35,0,true,(62279/500000)⟩, ⟨36,11,true,(62279/500000)⟩, ⟨22,2,false,(870943/1000000)⟩, ⟨23,12,true,(62559/500000)⟩, ⟨24,1,true,(62559/500000)⟩, ⟨25,3,false,(4141/5000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62347/500000),(397917/1000000)), ((125141/1000000),(275417/500000)), ((571291/1000000),(870943/1000000)), ((571291/1000000),(4141/5000)), ((571291/1000000),(4141/5000)), ((59463/100000),(867853/1000000)), ((652949/1000000),(220/251)), ((151907/500000),(43379/62500)), ((108721/500000),(450571/1000000)), ((465143/1000000),(89097/125000)), ((45903/62500),1), ((62279/500000),(475817/1000000)), ((125141/1000000),(398567/1000000)), ((804427/1000000),1)]
def cutGroup8 : List Cut := [⟨25,4,true,(571291/1000000)⟩, ⟨26,1,false,(275417/500000)⟩, ⟨27,2,true,(571291/1000000)⟩, ⟨28,0,true,(62347/500000)⟩, ⟨29,1,true,(125141/1000000)⟩, ⟨0,0,false,(397917/1000000)⟩, ⟨0,5,true,(59463/100000)⟩, ⟨31,12,true,(125141/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62347/500000),(397917/1000000)), ((125141/1000000),(275417/500000)), ((571291/1000000),(173561/200000)), ((579703/1000000),(4141/5000)), ((571291/1000000),(164013/200000)), ((59463/100000),(866173/1000000)), ((652949/1000000),(220/251)), ((151907/500000),(43379/62500)), ((108721/500000),(450571/1000000)), ((465143/1000000),(89097/125000)), ((74813/100000),1), ((124697/1000000),(475817/1000000)), ((125141/1000000),(392601/1000000)), ((411321/500000),1)]
def cutGroup9 : List Cut := [⟨32,11,true,(124697/1000000)⟩, ⟨2,12,false,(392601/1000000)⟩, ⟨2,13,true,(411321/500000)⟩, ⟨4,2,false,(173561/200000)⟩, ⟨4,10,true,(74813/100000)⟩, ⟨5,3,true,(579703/1000000)⟩, ⟨6,4,false,(164013/200000)⟩, ⟨8,5,false,(866173/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((62347/500000),(397917/1000000)), ((125141/1000000),(275417/500000)), ((571291/1000000),(173561/200000)), ((579703/1000000),(4141/5000)), ((571291/1000000),(164013/200000)), ((59463/100000),(866173/1000000)), ((652949/1000000),(173561/200000)), ((169421/500000),(676583/1000000)), ((108721/500000),(110003/250000)), ((117547/250000),(707751/1000000)), ((74813/100000),1), ((124697/1000000),(229203/500000)), ((125141/1000000),(392601/1000000)), ((411321/500000),1)]
def cutGroup10 : List Cut := [⟨37,6,false,(173561/200000)⟩, ⟨10,11,false,(229203/500000)⟩, ⟨12,7,false,(676583/1000000)⟩, ⟨13,9,false,(355751/500000)⟩, ⟨15,9,false,(707751/1000000)⟩, ⟨17,8,false,(110003/250000)⟩, ⟨17,9,true,(117547/250000)⟩, ⟨34,7,true,(169421/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((15653/125000),(397917/1000000)), ((62757/500000),(275417/500000)), ((571291/1000000),(433853/500000)), ((579703/1000000),(164013/200000)), ((571291/1000000),(164013/200000)), ((59463/100000),(866173/1000000)), ((664291/1000000),(173561/200000)), ((169421/500000),(676583/1000000)), ((218141/1000000),(110003/250000)), ((117547/250000),(707751/1000000)), ((74813/100000),1), ((15653/125000),(229203/500000)), ((62757/500000),(392601/1000000)), ((411321/500000),1)]
def cutGroup11 : List Cut := [⟨18,8,true,(218141/1000000)⟩, ⟨19,6,true,(664291/1000000)⟩, ⟨35,0,true,(15653/125000)⟩, ⟨36,11,true,(15653/125000)⟩, ⟨22,2,false,(433853/500000)⟩, ⟨23,12,true,(62757/500000)⟩, ⟨24,1,true,(62757/500000)⟩, ⟨25,3,false,(164013/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,4,true,(579703/1000000)⟩, ⟨26,1,false,(273189/500000)⟩, ⟨27,2,true,(579703/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-103510085819/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-12869772781/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-172736444709/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-76632010499/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-127625210733/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((27409647937/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-7455314619/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1352261817/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-139691/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((4242947159/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2104195303/40000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-6016685351/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-124878429777/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨458, false, (337359816227/1000000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨136, false, (128352673699/200000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨259, false, (694551/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨234, false, (7608071031/12500000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨12, false, (202419116361/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (198805963427/1000000000000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (12097066037/100000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (12794710019/50000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (103510085819/500000000000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨26, true, (27499306459/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (543267689419/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((543267689419/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (17661355549/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((17661355549/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (337359816227/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((337359816227/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (629789246799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((629789246799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (128352673699/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((128352673699/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (158552300457/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((158552300457/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (292039587777/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((292039587777/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (209861013519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((209861013519/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (420297/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((420297/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (694551/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((694551/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437243/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437243/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (107548225061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((107548225061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (611191274133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((611191274133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (7608071031/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((7608071031/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (75947068197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((75947068197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (121525268337/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((121525268337/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (408866261397/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((408866261397/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (740949/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((740949/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (225201834117/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((225201834117/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (95527169061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((95527169061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (215483429421/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((215483429421/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (202419116361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((202419116361/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (78571172493/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((78571172493/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (198805963427/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-198805963427/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (12097066037/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-12097066037/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (40138986481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-40138986481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (579703/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-579703/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (12794710019/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12794710019/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (103510085819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-103510085819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (579703/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-579703/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (27499306459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-27499306459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.quad (3,8,4,5) [6] true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,4,9)
def clause : Clause := [[(-1,[24]), (-1,[49]), (1,[29]), (1,[249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 2 5 6 9
def clause : Clause := [[(-1,[256, 179]), (-1,[569, 127]), (1,[269, 157]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,5,6,7⟩
def clause : Clause := [[(-1,[245, 467]), (-1,[246, 457]), (1,[247, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(-1,[12, 679]), (1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,0,2,6,7⟩
def clause : Clause := [[(1,[24, 467]), (-1,[46, 247]), (-1,[47, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 6 0 4 5 7
def clause : Clause := [[(1,[45, 267]), (-1,[457, 26]), (-1,[57, 246]), (-1,[47, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 7 0 2 4 6
def clause : Clause := [[(-1,[24, 167]), (-1,[246, 17]), (-1,[46, 127]), (1,[26, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [6] true (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 62, 51], ⟨24, true, (295997/1000000)⟩⟩, ⟨.polynomial 1, [67, 63, 46], ⟨34, true, (19651/50000)⟩⟩, ⟨.polynomial 2, [13, 53, 37], ⟨126, false, (337193/500000)⟩⟩, ⟨.polynomial 3, [13, 54, 34], ⟨269, false, (344243/500000)⟩⟩, ⟨.polynomial 4, [74, 56, 73, 59, 26], ⟨123, true, (2911/25000)⟩⟩, ⟨.polynomial 5, [4, 53, 74, 54, 16], ⟨29, true, (107009/1000000)⟩⟩, ⟨.polynomial 6, [76, 47, 73, 59, 24], ⟨235, true, (1389/10000)⟩⟩, ⟨.polynomial 7, [5, 49, 74, 52, 15], ⟨36, true, (53809/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (53809/250000)⟩, ⟨235, true, (1389/10000)⟩, ⟨29, true, (107009/1000000)⟩, ⟨123, true, (2911/25000)⟩, ⟨269, false, (344243/500000)⟩, ⟨126, false, (337193/500000)⟩, ⟨34, true, (19651/50000)⟩, ⟨24, true, (295997/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 52, 61, 54, 11], ⟨234, true, (29919/250000)⟩⟩, ⟨.polynomial 8, [4, 53, 62, 55, 22], ⟨138, true, (123833/1000000)⟩⟩, ⟨.polynomial 9, [56, 52, 55, 53, 18], ⟨136, true, (140917/500000)⟩⟩, ⟨.polynomial 10, [74, 62, 73, 63, 33], ⟨146, true, (3599/25000)⟩⟩, ⟨.polynomial 11, [3, 0, 63, 58, 23], ⟨346, true, (95039/1000000)⟩⟩, ⟨.polynomial 12, [80, 51, 77, 55, 21], ⟨56, true, (92447/500000)⟩⟩, ⟨.polynomial 13, [81, 43, 75, 57, 29], ⟨357, true, (44363/250000)⟩⟩, ⟨.polynomial 14, [84, 49, 73, 67, 32], ⟨129, true, (4939/50000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (4939/50000)⟩, ⟨357, true, (44363/250000)⟩, ⟨56, true, (92447/500000)⟩, ⟨346, true, (95039/1000000)⟩, ⟨146, true, (3599/25000)⟩, ⟨136, true, (140917/500000)⟩, ⟨138, true, (123833/1000000)⟩, ⟨234, true, (29919/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [59, 42, 56, 46, 20], ⟨157, true, (7051/62500)⟩⟩, ⟨.polynomial 16, [66, 45, 1, 53, 26], ⟨149, true, (13269/125000)⟩⟩, ⟨.polynomial 17, [7, 79, 44, 85, 58, 4, 33], ⟨367, true, (160161/1000000)⟩⟩, ⟨.polynomial 18, [83, 66, 56, 13, 80, 68, 28], ⟨47, true, (36457/250000)⟩⟩, ⟨.polynomial 19, [8, 67, 46, 69, 53, 4, 16], ⟨147, true, (126533/1000000)⟩⟩, ⟨.polynomial 20, [20, 63, 72, 88, 83, 14, 29], ⟨26, true, (112251/500000)⟩⟩, ⟨.polynomial 21, [74, 64, 10, 15, 73, 65, 30], ⟨126, true, (32941/100000)⟩⟩, ⟨.polynomial 22, [74, 8, 56, 16, 73, 65, 31], ⟨267, true, (65867/500000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (65867/500000)⟩, ⟨126, true, (32941/100000)⟩, ⟨26, true, (112251/500000)⟩, ⟨147, true, (126533/1000000)⟩, ⟨47, true, (36457/250000)⟩, ⟨367, true, (160161/1000000)⟩, ⟨149, true, (13269/125000)⟩, ⟨157, true, (7051/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [17, 12, 66, 76, 78, 63, 31], ⟨256, true, (59247/500000)⟩⟩, ⟨.polynomial 24, [24, 8, 77, 86, 94, 62, 42], ⟨257, true, (73679/500000)⟩⟩, ⟨.polynomial 25, [76, 51, 73, 14, 75, 52, 23], ⟨479, true, (9627/62500)⟩⟩, ⟨.polynomial 26, [9, 3, 11, 60, 76, 53, 38], ⟨679, true, (20389/200000)⟩⟩, ⟨.polynomial 27, [6, 90, 79], ⟨24, true, (205251/500000)⟩⟩, ⟨.polynomial 28, [9, 88, 8], ⟨14, true, (365361/1000000)⟩⟩, ⟨.polynomial 29, [10, 86, 3], ⟨49, true, (19643/50000)⟩⟩, ⟨.polynomial 30, [92, 90, 14], ⟨15, true, (4669/15625)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (4669/15625)⟩, ⟨49, true, (19643/50000)⟩, ⟨14, true, (365361/1000000)⟩, ⟨24, true, (205251/500000)⟩, ⟨679, true, (20389/200000)⟩, ⟨479, true, (9627/62500)⟩, ⟨257, true, (73679/500000)⟩, ⟨256, true, (59247/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [83, 7, 70], ⟨245, true, (152247/500000)⟩⟩, ⟨.polynomial 32, [7, 80, 60], ⟨259, true, (166679/500000)⟩⟩, ⟨.polynomial 33, [10, 81, 6], ⟨269, true, (326679/1000000)⟩⟩, ⟨.polynomial 34, [22, 77, 73], ⟨345, true, (281039/1000000)⟩⟩, ⟨.polynomial 35, [76, 17, 62], ⟨136, true, (346161/1000000)⟩⟩, ⟨.polynomial 36, [39], ⟨358, true, (2791/25000)⟩⟩, ⟨.polynomial 37, [29], ⟨123, true, (29919/250000)⟩⟩, ⟨.polynomial 38, [7], ⟨13, true, (4669/15625)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (4669/15625)⟩, ⟨123, true, (29919/250000)⟩, ⟨358, true, (2791/25000)⟩, ⟨136, true, (346161/1000000)⟩, ⟨345, true, (281039/1000000)⟩, ⟨269, true, (326679/1000000)⟩, ⟨259, true, (166679/500000)⟩, ⟨245, true, (152247/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (4669/15625)⟩, ⟨123, true, (29919/250000)⟩, ⟨358, true, (2791/25000)⟩, ⟨136, true, (346161/1000000)⟩, ⟨345, true, (281039/1000000)⟩, ⟨269, true, (326679/1000000)⟩, ⟨259, true, (166679/500000)⟩, ⟨245, true, (152247/500000)⟩, ⟨15, true, (4669/15625)⟩, ⟨49, true, (19643/50000)⟩, ⟨14, true, (365361/1000000)⟩, ⟨24, true, (205251/500000)⟩, ⟨679, true, (20389/200000)⟩, ⟨257, true, (73679/500000)⟩, ⟨256, true, (59247/500000)⟩, ⟨126, true, (32941/100000)⟩, ⟨26, true, (112251/500000)⟩, ⟨147, true, (126533/1000000)⟩, ⟨47, true, (36457/250000)⟩, ⟨367, true, (160161/1000000)⟩, ⟨149, true, (13269/125000)⟩, ⟨157, true, (7051/62500)⟩, ⟨129, true, (4939/50000)⟩, ⟨346, true, (95039/1000000)⟩, ⟨138, true, (123833/1000000)⟩, ⟨234, true, (29919/250000)⟩, ⟨36, true, (53809/250000)⟩, ⟨235, true, (1389/10000)⟩, ⟨29, true, (107009/1000000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨234, false, (7608071031/12500000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨12, false, (202419116361/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31, 32, 33, 34, 40, 41, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 72, 76, 78, 79, 80, 82, 83, 84, 86, 87, 89, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 105, 107, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [4], ⟨135, false, (718961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [49, 65, 74, 17, 78, 46], ⟨36, false, (262159/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [50, 66, 75, 18, 49, 45], ⟨16, false, (581593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [51, 67, 76, 19, 79, 40], ⟨126, false, (59203/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 68, 77, 20, 32, 40], ⟨269, false, (119977/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 69, 78, 21, 5, 6, 39], ⟨136, false, (529127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [54, 70, 79, 22, 16, 71], ⟨146, true, (156737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 71, 80, 23, 16, 70], ⟨469, true, (80403/500000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (80403/500000)⟩, ⟨146, true, (156737/1000000)⟩, ⟨136, false, (529127/1000000)⟩, ⟨269, false, (119977/200000)⟩, ⟨126, false, (59203/100000)⟩, ⟨16, false, (581593/1000000)⟩, ⟨36, false, (262159/500000)⟩, ⟨135, false, (718961/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 72, 81, 24, 79, 14, 62], ⟨569, true, (156081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 32, 82, 35, 17, 68, 65], ⟨156, true, (228757/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 27, 80, 28, 81, 64, 62], ⟨579, true, (124763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, false⟩, [52, 32, 81, 83, 86, 11], ⟨37, true, (134461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [53, 33, 82, 84, 89, 39, 13], ⟨237, true, (26027/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [53, 2, 80, 85, 24, 20, 76], ⟨247, true, (192941/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [54, 3, 81, 86, 30, 28, 19], ⟨267, true, (5379/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [55, 4, 82, 87, 88, 70, 7], ⟨467, true, (51689/500000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (51689/500000)⟩, ⟨267, true, (5379/31250)⟩, ⟨247, true, (192941/500000)⟩, ⟨237, true, (26027/250000)⟩, ⟨37, true, (134461/1000000)⟩, ⟨579, true, (124763/1000000)⟩, ⟨156, true, (228757/1000000)⟩, ⟨569, true, (156081/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [13, 67, 84, 86, 25, 36, 8], ⟨479, true, (160737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 10, 32, 81, 42, 78], ⟨346, true, (6051/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 11, 33, 82, 84, 78, 42], ⟨368, true, (24083/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 2, 81, 5, 95, 29, 88], ⟨17, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [56, 3, 82, 6, 85, 42], ⟨127, true, (58697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [57, 4, 83, 7, 57], ⟨479, false, (98901/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 73, 7, 1, 85, 42, 14], ⟨479, true, (52333/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 74, 8, 2, 29, 75, 14], ⟨579, true, (28653/200000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (28653/200000)⟩, ⟨479, true, (52333/250000)⟩, ⟨479, false, (98901/250000)⟩, ⟨127, true, (58697/500000)⟩, ⟨17, true, (24393/200000)⟩, ⟨368, true, (24083/250000)⟩, ⟨346, true, (6051/62500)⟩, ⟨479, true, (160737/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (28653/200000)⟩, ⟨479, true, (52333/250000)⟩, ⟨479, false, (98901/250000)⟩, ⟨17, true, (24393/200000)⟩, ⟨368, true, (24083/250000)⟩, ⟨346, true, (6051/62500)⟩, ⟨467, true, (51689/500000)⟩, ⟨247, true, (192941/500000)⟩, ⟨237, true, (26027/250000)⟩, ⟨37, true, (134461/1000000)⟩, ⟨156, true, (228757/1000000)⟩, ⟨146, true, (156737/1000000)⟩, ⟨136, false, (529127/1000000)⟩, ⟨269, false, (119977/200000)⟩, ⟨126, false, (59203/100000)⟩, ⟨36, false, (262159/500000)⟩, ⟨135, false, (718961/1000000)⟩, ⟨13, true, (4669/15625)⟩, ⟨358, true, (2791/25000)⟩, ⟨136, true, (346161/1000000)⟩, ⟨345, true, (281039/1000000)⟩, ⟨24, true, (205251/500000)⟩, ⟨679, true, (20389/200000)⟩, ⟨257, true, (73679/500000)⟩, ⟨47, true, (36457/250000)⟩, ⟨367, true, (160161/1000000)⟩, ⟨149, true, (13269/125000)⟩, ⟨234, true, (29919/250000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨234, false, (7608071031/12500000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 8, 10, 11, 12, 14, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 35, 36, 37, 42, 43, 44, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 93, 96, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [34, 53, 56, 5, 9, 24, 64], ⟨67, true, (113863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [35, 54, 57, 6, 9, 8, 24], ⟨267, true, (176419/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [14, 51, 27, 57, 22, 56, 55], ⟨457, true, (73249/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 52, 28, 58, 62, 14], ⟨147, true, (74763/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 53, 29, 59, 61, 14], ⟨157, true, (28419/200000)⟩⟩, ⟨.polynomial 40, [11, 54], ⟨124, true, (175807/250000)⟩⟩, ⟨.polynomial 41, [12, 28], ⟨249, true, (712173/1000000)⟩⟩, ⟨.polynomial 42, [13, 56], ⟨134, true, (175807/250000)⟩⟩]
def state8 : List Endpoint := [⟨134, true, (175807/250000)⟩, ⟨249, true, (712173/1000000)⟩, ⟨124, true, (175807/250000)⟩, ⟨157, true, (28419/200000)⟩, ⟨147, true, (74763/500000)⟩, ⟨457, true, (73249/500000)⟩, ⟨267, true, (176419/1000000)⟩, ⟨67, true, (113863/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [32, 11, 4], ⟨14, true, (417319/1000000)⟩⟩, ⟨.polynomial 44, [73, 12, 4], ⟨15, true, (17853/50000)⟩⟩, ⟨.polynomial 45, [13, 9, 59], ⟨16, true, (82207/250000)⟩⟩, ⟨.polynomial 46, [16, 67, 64], ⟨345, true, (4419/15625)⟩⟩, ⟨.polynomial 47, [81, 4, 29, 39, 56], ⟨123, true, (33093/250000)⟩⟩, ⟨.polynomial 6, [82, 31, 80, 75, 56], ⟨235, true, (142749/1000000)⟩⟩, ⟨.polynomial 8, [1, 72, 76, 6, 44], ⟨234, true, (123391/1000000)⟩⟩, ⟨.polynomial 8, [2, 73, 77, 7, 53], ⟨138, true, (63839/500000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (63839/500000)⟩, ⟨234, true, (123391/1000000)⟩, ⟨235, true, (142749/1000000)⟩, ⟨123, true, (33093/250000)⟩, ⟨345, true, (4419/15625)⟩, ⟨16, true, (82207/250000)⟩, ⟨15, true, (17853/50000)⟩, ⟨14, true, (417319/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [73, 20, 72, 0, 28], ⟨358, true, (6399/50000)⟩⟩, ⟨.polynomial 10, [8, 78, 82, 11, 63], ⟨146, true, (16579/100000)⟩⟩, ⟨.polynomial 11, [3, 0, 79, 10, 54], ⟨346, true, (99789/1000000)⟩⟩, ⟨.polynomial 49, [86, 73, 9, 7, 35], ⟨45, true, (269913/1000000)⟩⟩, ⟨.polynomial 50, [87, 30, 10, 76, 36], ⟨56, true, (46127/200000)⟩⟩, ⟨.polynomial 14, [89, 47, 84, 15, 63], ⟨129, true, (101589/1000000)⟩⟩, ⟨.polynomial 51, [39, 72, 85, 79, 62], ⟨139, true, (134461/1000000)⟩⟩, ⟨.polynomial 52, [15, 73, 0, 77, 39], ⟨149, true, (3781/31250)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (3781/31250)⟩, ⟨139, true, (134461/1000000)⟩, ⟨129, true, (101589/1000000)⟩, ⟨56, true, (46127/200000)⟩, ⟨45, true, (269913/1000000)⟩, ⟨346, true, (99789/1000000)⟩, ⟨146, true, (16579/100000)⟩, ⟨358, true, (6399/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [16, 73, 79, 6, 36], ⟨147, true, (152739/1000000)⟩⟩, ⟨.polynomial 54, [32, 73, 85, 0, 27], ⟨127, true, (6331/50000)⟩⟩, ⟨.polynomial 17, [45, 90, 75, 93, 81, 5, 66], ⟨367, true, (177007/1000000)⟩⟩, ⟨.polynomial 55, [44, 88, 46, 48, 16, 12, 63], ⟨36, true, (48923/200000)⟩⟩, ⟨.polynomial 19, [10, 88, 77, 21, 34, 6, 41], ⟨147, true, (153617/1000000)⟩⟩, ⟨.polynomial 20, [50, 85, 90, 96, 94, 15, 63], ⟨26, true, (250691/1000000)⟩⟩, ⟨.polynomial 56, [10, 85, 27, 47, 94, 22, 46], ⟨47, true, (93383/500000)⟩⟩, ⟨.polynomial 57, [16, 41, 25, 87, 18, 84, 64], ⟨256, true, (126199/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (126199/1000000)⟩, ⟨47, true, (93383/500000)⟩, ⟨26, true, (250691/1000000)⟩, ⟨147, true, (153617/1000000)⟩, ⟨36, true, (48923/200000)⟩, ⟨367, true, (177007/1000000)⟩, ⟨127, true, (6331/50000)⟩, ⟨147, true, (152739/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨256, true, (126199/1000000)⟩, ⟨47, true, (93383/500000)⟩, ⟨26, true, (250691/1000000)⟩, ⟨147, true, (153617/1000000)⟩, ⟨36, true, (48923/200000)⟩, ⟨367, true, (177007/1000000)⟩, ⟨127, true, (6331/50000)⟩, ⟨149, true, (3781/31250)⟩, ⟨129, true, (101589/1000000)⟩, ⟨346, true, (99789/1000000)⟩, ⟨358, true, (6399/50000)⟩, ⟨234, true, (123391/1000000)⟩, ⟨235, true, (142749/1000000)⟩, ⟨123, true, (33093/250000)⟩, ⟨15, true, (17853/50000)⟩, ⟨14, true, (417319/1000000)⟩, ⟨134, true, (175807/250000)⟩, ⟨249, true, (712173/1000000)⟩, ⟨124, true, (175807/250000)⟩, ⟨157, true, (28419/200000)⟩, ⟨457, true, (73249/500000)⟩, ⟨267, true, (176419/1000000)⟩, ⟨579, true, (28653/200000)⟩, ⟨479, true, (52333/250000)⟩, ⟨17, true, (24393/200000)⟩, ⟨467, true, (51689/500000)⟩, ⟨126, false, (59203/100000)⟩, ⟨36, false, (262159/500000)⟩, ⟨24, true, (205251/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 15, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 38, 46, 47, 53, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [28, 19, 18, 63, 67, 20, 42], ⟨257, true, (5793/31250)⟩⟩, ⟨.polynomial 26, [8, 22, 9, 26, 18, 50, 38], ⟨679, true, (56997/500000)⟩⟩, ⟨.polynomial 58, [30, 50, 17, 61, 69, 25, 39], ⟨79, true, (56053/500000)⟩⟩, ⟨.polynomial 27, [5, 67, 63], ⟨24, true, (436691/1000000)⟩⟩, ⟨.polynomial 28, [5, 28, 7], ⟨14, true, (115587/250000)⟩⟩, ⟨.polynomial 29, [6, 2, 28], ⟨49, true, (127051/250000)⟩⟩, ⟨.polynomial 59, [69, 3, 28], ⟨59, true, (348371/1000000)⟩⟩, ⟨.polynomial 31, [67, 7, 60], ⟨245, true, (312199/1000000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (312199/1000000)⟩, ⟨59, true, (348371/1000000)⟩, ⟨49, true, (127051/250000)⟩, ⟨14, true, (115587/250000)⟩, ⟨24, true, (436691/1000000)⟩, ⟨79, true, (56053/500000)⟩, ⟨679, true, (56997/500000)⟩, ⟨257, true, (5793/31250)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [7, 67, 30], ⟨259, true, (421641/1000000)⟩⟩, ⟨.polynomial 60, [15, 30, 58], ⟨126, true, (396039/1000000)⟩⟩, ⟨.polynomial 34, [19, 66, 63], ⟨345, true, (285789/1000000)⟩⟩, ⟨.polynomial 35, [66, 16, 60], ⟨136, true, (363007/1000000)⟩⟩, ⟨.polynomial 38, [26], ⟨13, true, (17853/50000)⟩⟩, ⟨.polynomial 39, [2], ⟨135, false, (714211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [60, 74, 78, 16, 1, 27, 48], ⟨136, false, (518631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [61, 75, 79, 17, 10, 33], ⟨146, true, (43113/250000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (43113/250000)⟩, ⟨136, false, (518631/1000000)⟩, ⟨135, false, (714211/1000000)⟩, ⟨13, true, (17853/50000)⟩, ⟨136, true, (363007/1000000)⟩, ⟨345, true, (285789/1000000)⟩, ⟨126, true, (396039/1000000)⟩, ⟨259, true, (421641/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 76, 80, 18, 10, 33], ⟨469, true, (2257/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 77, 81, 19, 10, 8, 69], ⟨569, true, (179407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 27, 82, 22, 32, 75, 72], ⟨156, true, (118611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 22, 43, 20, 12, 71, 69], ⟨579, true, (18243/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [60, 39, 44, 83, 88, 32, 33], ⟨237, true, (109011/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 40, 45, 84, 23, 21, 11], ⟨267, true, (49153/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [61, 2, 19, 85, 18, 14, 39], ⟨247, true, (16133/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [62, 3, 20, 86, 87, 76, 6], ⟨467, true, (53201/500000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (53201/500000)⟩, ⟨247, true, (16133/40000)⟩, ⟨267, true, (49153/250000)⟩, ⟨237, true, (109011/1000000)⟩, ⟨579, true, (18243/125000)⟩, ⟨156, true, (118611/500000)⟩, ⟨569, true, (179407/1000000)⟩, ⟨469, true, (2257/12500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 77, 24, 84, 85, 82, 34], ⟨368, true, (49161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [62, 9, 15, 85, 61, 33], ⟨269, false, (593703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [63, 10, 16, 86, 37, 42], ⟨346, true, (12593/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [63, 50, 86, 4, 94, 22, 89], ⟨17, true, (132279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [64, 51, 87, 5, 64], ⟨479, false, (378161/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [55, 78, 7, 35, 46, 36, 12], ⟨479, true, (113299/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [56, 79, 8, 36, 21, 80, 12], ⟨579, true, (32621/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 84, 87, 4, 18, 26, 45], ⟨16, true, (380357/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (380357/1000000)⟩, ⟨579, true, (32621/200000)⟩, ⟨479, true, (113299/500000)⟩, ⟨479, false, (378161/1000000)⟩, ⟨17, true, (132279/1000000)⟩, ⟨346, true, (12593/125000)⟩, ⟨269, false, (593703/1000000)⟩, ⟨368, true, (49161/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨16, true, (380357/1000000)⟩, ⟨579, true, (32621/200000)⟩, ⟨479, true, (113299/500000)⟩, ⟨479, false, (378161/1000000)⟩, ⟨17, true, (132279/1000000)⟩, ⟨346, true, (12593/125000)⟩, ⟨269, false, (593703/1000000)⟩, ⟨368, true, (49161/500000)⟩, ⟨467, true, (53201/500000)⟩, ⟨247, true, (16133/40000)⟩, ⟨267, true, (49153/250000)⟩, ⟨237, true, (109011/1000000)⟩, ⟨156, true, (118611/500000)⟩, ⟨146, true, (43113/250000)⟩, ⟨136, false, (518631/1000000)⟩, ⟨135, false, (714211/1000000)⟩, ⟨13, true, (17853/50000)⟩, ⟨136, true, (363007/1000000)⟩, ⟨345, true, (285789/1000000)⟩, ⟨24, true, (436691/1000000)⟩, ⟨79, true, (56053/500000)⟩, ⟨679, true, (56997/500000)⟩, ⟨47, true, (93383/500000)⟩, ⟨367, true, (177007/1000000)⟩, ⟨149, true, (3781/31250)⟩, ⟨358, true, (6399/50000)⟩, ⟨234, true, (123391/1000000)⟩, ⟨134, true, (175807/250000)⟩, ⟨36, false, (262159/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 28, 29, 30, 33, 37, 39, 42, 43, 48, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [14, 49, 23, 55, 18, 54, 53], ⟨457, true, (150627/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 50, 24, 56, 28, 14], ⟨147, true, (6281/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 51, 25, 57, 59, 14], ⟨157, true, (146489/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [32, 50, 54, 11, 29, 14, 64], ⟨236, true, (100943/1000000)⟩⟩, ⟨.polynomial 40, [12, 53], ⟨124, true, (176563/250000)⟩⟩, ⟨.polynomial 41, [13, 26], ⟨249, true, (363623/500000)⟩⟩, ⟨.polynomial 42, [14, 55], ⟨134, true, (176563/250000)⟩⟩, ⟨.polynomial 43, [29, 11, 5], ⟨14, true, (47607/100000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (47607/100000)⟩, ⟨134, true, (176563/250000)⟩, ⟨249, true, (363623/500000)⟩, ⟨124, true, (176563/250000)⟩, ⟨236, true, (100943/1000000)⟩, ⟨157, true, (146489/1000000)⟩, ⟨147, true, (6281/40000)⟩, ⟨457, true, (150627/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [30, 28, 10], ⟨49, true, (52547/100000)⟩⟩, ⟨.polynomial 44, [72, 13, 6], ⟨15, true, (46471/125000)⟩⟩, ⟨.polynomial 46, [15, 66, 63], ⟨345, true, (35843/125000)⟩⟩, ⟨.polynomial 47, [79, 4, 27, 37, 55], ⟨123, true, (143597/1000000)⟩⟩, ⟨.polynomial 6, [80, 37, 78, 73, 55], ⟨235, true, (146123/1000000)⟩⟩, ⟨.polynomial 62, [29, 20, 78, 30, 41], ⟨138, true, (8209/62500)⟩⟩, ⟨.polynomial 8, [2, 72, 75, 7, 45], ⟨234, true, (25099/200000)⟩⟩, ⟨.polynomial 48, [72, 22, 71, 1, 29], ⟨358, true, (33363/250000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (33363/250000)⟩, ⟨234, true, (25099/200000)⟩, ⟨138, true, (8209/62500)⟩, ⟨235, true, (146123/1000000)⟩, ⟨123, true, (143597/1000000)⟩, ⟨345, true, (35843/125000)⟩, ⟨15, true, (46471/125000)⟩, ⟨49, true, (52547/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [8, 76, 80, 11, 62], ⟨146, true, (17493/100000)⟩⟩, ⟨.polynomial 63, [81, 11, 8, 77, 63], ⟨469, true, (37069/200000)⟩⟩, ⟨.polynomial 11, [3, 1, 78, 11, 55], ⟨346, true, (50927/500000)⟩⟩, ⟨.polynomial 49, [85, 73, 9, 8, 34], ⟨45, true, (279577/1000000)⟩⟩, ⟨.polynomial 50, [86, 32, 10, 76, 35], ⟨56, true, (48191/200000)⟩⟩, ⟨.polynomial 14, [88, 45, 83, 16, 63], ⟨129, true, (103831/1000000)⟩⟩, ⟨.polynomial 64, [38, 46, 84, 15, 64], ⟨139, true, (2939/20000)⟩⟩, ⟨.polynomial 52, [16, 73, 0, 77, 38], ⟨149, true, (62499/500000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (62499/500000)⟩, ⟨139, true, (2939/20000)⟩, ⟨129, true, (103831/1000000)⟩, ⟨56, true, (48191/200000)⟩, ⟨45, true, (279577/1000000)⟩, ⟨346, true, (50927/500000)⟩, ⟨469, true, (37069/200000)⟩, ⟨146, true, (17493/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [17, 73, 79, 7, 38], ⟨147, true, (39503/250000)⟩⟩, ⟨.polynomial 54, [34, 73, 84, 0, 28], ⟨127, true, (138047/1000000)⟩⟩, ⟨.polynomial 17, [43, 89, 75, 92, 81, 5, 66], ⟨367, true, (36233/200000)⟩⟩, ⟨.polynomial 55, [43, 87, 44, 46, 27, 12, 64], ⟨36, true, (139159/500000)⟩⟩, ⟨.polynomial 19, [11, 87, 77, 22, 36, 6, 34], ⟨147, true, (19991/125000)⟩⟩, ⟨.polynomial 20, [48, 85, 89, 95, 93, 16, 64], ⟨26, true, (16077/62500)⟩⟩, ⟨.polynomial 56, [10, 85, 29, 46, 93, 23, 45], ⟨47, true, (25459/125000)⟩⟩, ⟨.polynomial 65, [18, 13, 87, 25, 27, 83, 63], ⟨256, true, (131319/1000000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (131319/1000000)⟩, ⟨47, true, (25459/125000)⟩, ⟨26, true, (16077/62500)⟩, ⟨147, true, (19991/125000)⟩, ⟨36, true, (139159/500000)⟩, ⟨367, true, (36233/200000)⟩, ⟨127, true, (138047/1000000)⟩, ⟨147, true, (39503/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨256, true, (131319/1000000)⟩, ⟨47, true, (25459/125000)⟩, ⟨26, true, (16077/62500)⟩, ⟨147, true, (19991/125000)⟩, ⟨36, true, (139159/500000)⟩, ⟨367, true, (36233/200000)⟩, ⟨127, true, (138047/1000000)⟩, ⟨149, true, (62499/500000)⟩, ⟨129, true, (103831/1000000)⟩, ⟨346, true, (50927/500000)⟩, ⟨358, true, (33363/250000)⟩, ⟨234, true, (25099/200000)⟩, ⟨123, true, (143597/1000000)⟩, ⟨15, true, (46471/125000)⟩, ⟨14, true, (47607/100000)⟩, ⟨134, true, (176563/250000)⟩, ⟨249, true, (363623/500000)⟩, ⟨124, true, (176563/250000)⟩, ⟨157, true, (146489/1000000)⟩, ⟨457, true, (150627/1000000)⟩, ⟨579, true, (32621/200000)⟩, ⟨479, true, (113299/500000)⟩, ⟨17, true, (132279/1000000)⟩, ⟨467, true, (53201/500000)⟩, ⟨267, true, (49153/250000)⟩, ⟨24, true, (436691/1000000)⟩, ⟨36, false, (262159/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 16, 17, 20, 22, 24, 25, 26, 27, 29, 31, 33, 34, 36, 40, 42, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [25, 18, 17, 61, 65, 19, 40], ⟨257, true, (96943/500000)⟩⟩, ⟨.polynomial 26, [8, 25, 9, 24, 17, 48, 36], ⟨679, true, (120013/1000000)⟩⟩, ⟨.polynomial 58, [27, 48, 16, 59, 67, 23, 37], ⟨79, true, (61577/500000)⟩⟩, ⟨.polynomial 27, [5, 65, 61], ⟨24, true, (13851/31250)⟩⟩, ⟨.polynomial 28, [5, 26, 7], ⟨14, true, (495879/1000000)⟩⟩, ⟨.polynomial 29, [6, 2, 26], ⟨49, true, (34589/62500)⟩⟩, ⟨.polynomial 59, [67, 3, 26], ⟨59, true, (379259/1000000)⟩⟩, ⟨.polynomial 31, [65, 7, 58], ⟨245, true, (317319/1000000)⟩⟩]
def state20 : List Endpoint := [⟨245, true, (317319/1000000)⟩, ⟨59, true, (379259/1000000)⟩, ⟨49, true, (34589/62500)⟩, ⟨14, true, (495879/1000000)⟩, ⟨24, true, (13851/31250)⟩, ⟨79, true, (61577/500000)⟩, ⟨679, true, (120013/1000000)⟩, ⟨257, true, (96943/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [7, 65, 28], ⟨259, true, (449991/1000000)⟩⟩, ⟨.polynomial 60, [15, 33, 56], ⟨126, true, (427659/1000000)⟩⟩, ⟨.polynomial 33, [34, 67, 8], ⟨269, true, (3277/8000)⟩⟩, ⟨.polynomial 34, [20, 65, 62], ⟨345, true, (143927/500000)⟩⟩, ⟨.polynomial 35, [65, 17, 59], ⟨136, true, (73433/200000)⟩⟩, ⟨.polynomial 38, [26], ⟨13, true, (46471/125000)⟩⟩, ⟨.polynomial 39, [2], ⟨135, false, (356073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [59, 73, 77, 17, 1, 27, 47], ⟨136, false, (257397/500000)⟩⟩]
def state21 : List Endpoint := [⟨136, false, (257397/500000)⟩, ⟨135, false, (356073/500000)⟩, ⟨13, true, (46471/125000)⟩, ⟨136, true, (73433/200000)⟩, ⟨345, true, (143927/500000)⟩, ⟨269, true, (3277/8000)⟩, ⟨126, true, (427659/1000000)⟩, ⟨259, true, (449991/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [60, 74, 78, 18, 11, 33], ⟨146, true, (177861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [61, 75, 79, 19, 11, 33], ⟨469, true, (189481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [62, 76, 80, 20, 11, 9, 68], ⟨569, true, (47043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 28, 81, 23, 32, 74, 71], ⟨156, true, (239713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [60, 23, 42, 21, 86, 31, 32], ⟨237, true, (112709/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [58, 41, 18, 82, 17, 13, 37], ⟨247, true, (206933/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [59, 42, 19, 83, 24, 22, 11], ⟨267, true, (5193/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [60, 43, 20, 84, 85, 74, 5], ⟨467, true, (13471/125000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (13471/125000)⟩, ⟨267, true, (5193/25000)⟩, ⟨247, true, (206933/500000)⟩, ⟨237, true, (112709/1000000)⟩, ⟨156, true, (239713/1000000)⟩, ⟨569, true, (47043/250000)⟩, ⟨469, true, (189481/1000000)⟩, ⟨146, true, (177861/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [60, 75, 24, 82, 83, 80, 34], ⟨368, true, (19831/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [60, 8, 15, 83, 60], ⟨126, false, (23581/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [61, 9, 16, 84, 60, 34], ⟨269, false, (587963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 10, 17, 85, 38, 42], ⟨346, true, (51141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [62, 49, 85, 6, 62], ⟨479, false, (18381/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 76, 6, 35, 21, 81, 80], ⟨457, true, (15219/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 77, 7, 36, 46, 37, 12], ⟨479, true, (7347/31250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 78, 8, 37, 22, 79, 12], ⟨579, true, (85801/500000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (85801/500000)⟩, ⟨479, true, (7347/31250)⟩, ⟨457, true, (15219/100000)⟩, ⟨479, false, (18381/50000)⟩, ⟨346, true, (51141/500000)⟩, ⟨269, false, (587963/1000000)⟩, ⟨126, false, (23581/40000)⟩, ⟨368, true, (19831/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [65, 83, 86, 4, 18, 27, 45], ⟨16, true, (39923/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [17, 80, 38, 86, 19, 0], ⟨17, true, (34821/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 81, 39, 87, 89, 14], ⟨157, true, (148031/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [62, 80, 84, 11, 46, 14, 94], ⟨236, true, (6371/62500)⟩⟩, ⟨.polynomial 42, [12, 83], ⟨134, true, (353809/500000)⟩⟩, ⟨.polynomial 43, [38, 3, 40], ⟨14, true, (125721/250000)⟩⟩, ⟨.polynomial 61, [39, 35, 7], ⟨49, true, (56193/100000)⟩⟩, ⟨.polynomial 44, [100, 5, 4], ⟨15, true, (76063/200000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (76063/200000)⟩, ⟨49, true, (56193/100000)⟩, ⟨14, true, (125721/250000)⟩, ⟨134, true, (353809/500000)⟩, ⟨236, true, (6371/62500)⟩, ⟨157, true, (148031/1000000)⟩, ⟨17, true, (34821/250000)⟩, ⟨16, true, (39923/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨15, true, (76063/200000)⟩, ⟨49, true, (56193/100000)⟩, ⟨14, true, (125721/250000)⟩, ⟨134, true, (353809/500000)⟩, ⟨236, true, (6371/62500)⟩, ⟨157, true, (148031/1000000)⟩, ⟨17, true, (34821/250000)⟩, ⟨16, true, (39923/100000)⟩, ⟨579, true, (85801/500000)⟩, ⟨479, true, (7347/31250)⟩, ⟨457, true, (15219/100000)⟩, ⟨479, false, (18381/50000)⟩, ⟨346, true, (51141/500000)⟩, ⟨269, false, (587963/1000000)⟩, ⟨126, false, (23581/40000)⟩, ⟨368, true, (19831/200000)⟩, ⟨467, true, (13471/125000)⟩, ⟨267, true, (5193/25000)⟩, ⟨247, true, (206933/500000)⟩, ⟨156, true, (239713/1000000)⟩, ⟨136, false, (257397/500000)⟩, ⟨135, false, (356073/500000)⟩, ⟨13, true, (46471/125000)⟩, ⟨136, true, (73433/200000)⟩, ⟨24, true, (13851/31250)⟩, ⟨147, true, (19991/125000)⟩, ⟨36, true, (139159/500000)⟩, ⟨127, true, (138047/1000000)⟩, ⟨149, true, (62499/500000)⟩, ⟨129, true, (103831/1000000)⟩, ⟨358, true, (33363/250000)⟩, ⟨234, true, (25099/200000)⟩, ⟨36, false, (262159/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 25, 26, 27, 36, 43, 44, 46, 47, 48, 50, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [18, 27, 25], ⟨124, true, (711841/1000000)⟩⟩, ⟨.polynomial 67, [19, 64, 10], ⟨249, true, (74197/100000)⟩⟩, ⟨.polynomial 46, [14, 62, 59], ⟨345, true, (144141/500000)⟩⟩, ⟨.polynomial 5, [27, 32, 74, 1, 44], ⟨29, true, (133689/1000000)⟩⟩, ⟨.polynomial 47, [76, 7, 26, 35, 52], ⟨123, true, (147161/1000000)⟩⟩, ⟨.polynomial 6, [77, 35, 75, 70, 52], ⟨235, true, (147253/1000000)⟩⟩, ⟨.polynomial 62, [28, 21, 75, 29, 38], ⟨138, true, (135431/1000000)⟩⟩, ⟨.polynomial 8, [2, 69, 72, 10, 42], ⟨234, true, (126223/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (126223/1000000)⟩, ⟨138, true, (135431/1000000)⟩, ⟨235, true, (147253/1000000)⟩, ⟨123, true, (147161/1000000)⟩, ⟨29, true, (133689/1000000)⟩, ⟨345, true, (144141/500000)⟩, ⟨249, true, (74197/100000)⟩, ⟨124, true, (711841/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 48, [69, 23, 68, 1, 28], ⟨358, true, (136123/1000000)⟩⟩, ⟨.polynomial 10, [11, 73, 77, 8, 59], ⟨146, true, (44931/250000)⟩⟩, ⟨.polynomial 63, [78, 8, 11, 74, 60], ⟨469, true, (96459/500000)⟩⟩, ⟨.polynomial 11, [3, 1, 75, 14, 52], ⟨346, true, (102853/1000000)⟩⟩, ⟨.polynomial 49, [82, 70, 12, 9, 33], ⟨45, true, (5693/20000)⟩⟩, ⟨.polynomial 50, [83, 32, 13, 73, 34], ⟨56, true, (244797/1000000)⟩⟩, ⟨.polynomial 64, [36, 42, 80, 17, 60], ⟨139, true, (151533/1000000)⟩⟩, ⟨.polynomial 52, [18, 69, 0, 73, 36], ⟨149, true, (31643/250000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (31643/250000)⟩, ⟨139, true, (151533/1000000)⟩, ⟨56, true, (244797/1000000)⟩, ⟨45, true, (5693/20000)⟩, ⟨346, true, (102853/1000000)⟩, ⟨469, true, (96459/500000)⟩, ⟨146, true, (44931/250000)⟩, ⟨358, true, (136123/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [19, 69, 75, 6, 36], ⟨147, true, (80151/500000)⟩⟩, ⟨.polynomial 54, [35, 69, 80, 0, 28], ⟨127, true, (36313/250000)⟩⟩, ⟨.polynomial 68, [14, 2, 84, 16, 63], ⟨129, true, (26269/250000)⟩⟩, ⟨.polynomial 17, [42, 86, 72, 89, 78, 5, 63], ⟨367, true, (182389/1000000)⟩⟩, ⟨.polynomial 69, [17, 27, 78, 46, 81, 88, 58], ⟨56, true, (254559/1000000)⟩⟩, ⟨.polynomial 55, [43, 85, 44, 45, 28, 13, 62], ⟨36, true, (2879/10000)⟩⟩, ⟨.polynomial 19, [12, 85, 75, 20, 38, 3, 35], ⟨147, true, (82523/500000)⟩⟩, ⟨.polynomial 20, [47, 83, 87, 93, 91, 17, 62], ⟨26, true, (258929/1000000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (258929/1000000)⟩, ⟨147, true, (82523/500000)⟩, ⟨36, true, (2879/10000)⟩, ⟨56, true, (254559/1000000)⟩, ⟨367, true, (182389/1000000)⟩, ⟨129, true, (26269/250000)⟩, ⟨127, true, (36313/250000)⟩, ⟨147, true, (80151/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [38, 63, 23, 84, 88, 85, 14], ⟨235, false, (710323/1000000)⟩⟩, ⟨.polynomial 56, [12, 84, 35, 47, 92, 28, 46], ⟨47, true, (20903/100000)⟩⟩, ⟨.polynomial 65, [20, 15, 86, 24, 30, 82, 62], ⟨256, true, (134833/1000000)⟩⟩, ⟨.polynomial 70, [51, 35, 25, 94, 23, 37, 72], ⟨257, true, (202277/1000000)⟩⟩, ⟨.polynomial 26, [12, 45, 9, 44, 26, 81, 69], ⟨679, true, (123919/1000000)⟩⟩, ⟨.polynomial 58, [53, 81, 31, 92, 100, 38, 70], ⟨79, true, (127679/1000000)⟩⟩, ⟨.polynomial 27, [6, 98, 94], ⟨24, true, (444929/1000000)⟩⟩, ⟨.polynomial 28, [5, 37, 8], ⟨14, true, (6417/12500)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (6417/12500)⟩, ⟨24, true, (444929/1000000)⟩, ⟨79, true, (127679/1000000)⟩, ⟨679, true, (123919/1000000)⟩, ⟨257, true, (202277/1000000)⟩, ⟨256, true, (134833/1000000)⟩, ⟨47, true, (20903/100000)⟩, ⟨235, false, (710323/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨14, true, (6417/12500)⟩, ⟨24, true, (444929/1000000)⟩, ⟨79, true, (127679/1000000)⟩, ⟨679, true, (123919/1000000)⟩, ⟨257, true, (202277/1000000)⟩, ⟨256, true, (134833/1000000)⟩, ⟨47, true, (20903/100000)⟩, ⟨235, false, (710323/1000000)⟩, ⟨26, true, (258929/1000000)⟩, ⟨147, true, (82523/500000)⟩, ⟨36, true, (2879/10000)⟩, ⟨56, true, (254559/1000000)⟩, ⟨367, true, (182389/1000000)⟩, ⟨129, true, (26269/250000)⟩, ⟨127, true, (36313/250000)⟩, ⟨149, true, (31643/250000)⟩, ⟨346, true, (102853/1000000)⟩, ⟨358, true, (136123/1000000)⟩, ⟨234, true, (126223/1000000)⟩, ⟨123, true, (147161/1000000)⟩, ⟨249, true, (74197/100000)⟩, ⟨15, true, (76063/200000)⟩, ⟨134, true, (353809/500000)⟩, ⟨157, true, (148031/1000000)⟩, ⟨17, true, (34821/250000)⟩, ⟨579, true, (85801/500000)⟩, ⟨479, true, (7347/31250)⟩, ⟨267, true, (5193/25000)⟩, ⟨247, true, (206933/500000)⟩, ⟨36, false, (262159/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 23, 24, 27, 30, 32, 35, 37, 38, 40, 41, 49, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [6, 2, 26], ⟨49, true, (571813/1000000)⟩⟩, ⟨.polynomial 59, [65, 3, 26], ⟨59, true, (392281/1000000)⟩⟩, ⟨.polynomial 31, [63, 7, 56], ⟨245, true, (320833/1000000)⟩⟩, ⟨.polynomial 71, [31, 17, 12], ⟨124, true, (181041/250000)⟩⟩, ⟨.polynomial 72, [8, 18, 27], ⟨125, true, (12389/25000)⟩⟩, ⟨.polynomial 32, [9, 65, 30], ⟨259, true, (466879/1000000)⟩⟩, ⟨.polynomial 60, [20, 33, 56], ⟨126, true, (111493/250000)⟩⟩, ⟨.polynomial 33, [34, 67, 10], ⟨269, true, (424639/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (424639/1000000)⟩, ⟨126, true, (111493/250000)⟩, ⟨259, true, (466879/1000000)⟩, ⟨125, true, (12389/25000)⟩, ⟨124, true, (181041/250000)⟩, ⟨245, true, (320833/1000000)⟩, ⟨59, true, (392281/1000000)⟩, ⟨49, true, (571813/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [24, 65, 62], ⟨345, true, (288853/1000000)⟩⟩, ⟨.polynomial 35, [65, 21, 59], ⟨136, true, (368389/1000000)⟩⟩, ⟨.polynomial 38, [31], ⟨13, true, (76063/200000)⟩⟩, ⟨.polynomial 39, [2], ⟨135, false, (711147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [59, 73, 77, 20, 1, 31, 47], ⟨136, false, (256501/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [60, 74, 78, 21, 13, 9], ⟨146, true, (183097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [61, 75, 79, 22, 13, 34], ⟨469, true, (9719/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [62, 76, 80, 23, 36, 10, 70], ⟨156, true, (48527/200000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (48527/200000)⟩, ⟨469, true, (9719/50000)⟩, ⟨146, true, (183097/1000000)⟩, ⟨136, false, (256501/500000)⟩, ⟨135, false, (711147/1000000)⟩, ⟨13, true, (76063/200000)⟩, ⟨136, true, (368389/1000000)⟩, ⟨345, true, (288853/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 77, 81, 24, 14, 10, 69], ⟨569, true, (192597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [60, 26, 41, 23, 85, 35, 36], ⟨237, true, (28631/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [59, 41, 42, 82, 28, 75, 8], ⟨367, true, (182631/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [59, 44, 21, 83, 20, 16, 39], ⟨247, true, (52543/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [60, 45, 22, 84, 28, 25, 12], ⟨267, true, (107121/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [61, 46, 23, 85, 86, 75, 6], ⟨467, true, (108517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [61, 76, 27, 83, 84, 81, 39], ⟨368, true, (99561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [61, 9, 16, 84, 61], ⟨126, false, (584289/1000000)⟩⟩]
def state31 : List Endpoint := [⟨126, false, (584289/1000000)⟩, ⟨368, true, (99561/1000000)⟩, ⟨467, true, (108517/1000000)⟩, ⟨267, true, (107121/500000)⟩, ⟨247, true, (52543/125000)⟩, ⟨367, true, (182631/1000000)⟩, ⟨237, true, (28631/250000)⟩, ⟨569, true, (192597/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [62, 10, 17, 85, 61, 37], ⟨269, false, (582507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [63, 11, 18, 86, 43, 47], ⟨346, true, (25837/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [63, 52, 86, 6, 63], ⟨479, false, (180571/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 77, 6, 41, 24, 82, 81], ⟨457, true, (77017/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 78, 7, 42, 48, 43, 13], ⟨479, true, (12069/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 79, 8, 43, 23, 80, 12], ⟨579, true, (44317/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 84, 87, 4, 19, 30, 51], ⟨16, true, (204877/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [18, 81, 12, 87, 20, 0], ⟨17, true, (35807/250000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (35807/250000)⟩, ⟨16, true, (204877/500000)⟩, ⟨579, true, (44317/250000)⟩, ⟨479, true, (12069/50000)⟩, ⟨457, true, (77017/500000)⟩, ⟨479, false, (180571/500000)⟩, ⟨346, true, (25837/250000)⟩, ⟨269, false, (582507/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 82, 13, 88, 90, 16], ⟨157, true, (74539/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [63, 81, 85, 11, 51, 15, 95], ⟨236, true, (102371/1000000)⟩⟩, ⟨.polynomial 42, [12, 84], ⟨134, true, (708367/1000000)⟩⟩, ⟨.polynomial 43, [41, 3, 44], ⟨14, true, (64663/125000)⟩⟩, ⟨.polynomial 61, [42, 38, 7], ⟨49, true, (578089/1000000)⟩⟩, ⟨.polynomial 44, [101, 5, 4], ⟨15, true, (192653/500000)⟩⟩, ⟨.polynomial 66, [18, 52, 47], ⟨124, true, (365321/500000)⟩⟩, ⟨.polynomial 67, [19, 99, 10], ⟨249, true, (188681/250000)⟩⟩]
def state33 : List Endpoint := [⟨249, true, (188681/250000)⟩, ⟨124, true, (365321/500000)⟩, ⟨15, true, (192653/500000)⟩, ⟨49, true, (578089/1000000)⟩, ⟨14, true, (64663/125000)⟩, ⟨134, true, (708367/1000000)⟩, ⟨236, true, (102371/1000000)⟩, ⟨157, true, (74539/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨249, true, (188681/250000)⟩, ⟨124, true, (365321/500000)⟩, ⟨15, true, (192653/500000)⟩, ⟨49, true, (578089/1000000)⟩, ⟨14, true, (64663/125000)⟩, ⟨134, true, (708367/1000000)⟩, ⟨236, true, (102371/1000000)⟩, ⟨157, true, (74539/500000)⟩, ⟨17, true, (35807/250000)⟩, ⟨16, true, (204877/500000)⟩, ⟨579, true, (44317/250000)⟩, ⟨479, true, (12069/50000)⟩, ⟨457, true, (77017/500000)⟩, ⟨479, false, (180571/500000)⟩, ⟨346, true, (25837/250000)⟩, ⟨269, false, (582507/1000000)⟩, ⟨126, false, (584289/1000000)⟩, ⟨368, true, (99561/1000000)⟩, ⟨467, true, (108517/1000000)⟩, ⟨267, true, (107121/500000)⟩, ⟨247, true, (52543/125000)⟩, ⟨367, true, (182631/1000000)⟩, ⟨136, false, (256501/500000)⟩, ⟨135, false, (711147/1000000)⟩, ⟨13, true, (76063/200000)⟩, ⟨24, true, (444929/1000000)⟩, ⟨235, false, (710323/1000000)⟩, ⟨147, true, (82523/500000)⟩, ⟨36, true, (2879/10000)⟩, ⟨56, true, (254559/1000000)⟩, ⟨129, true, (26269/250000)⟩, ⟨149, true, (31643/250000)⟩, ⟨358, true, (136123/1000000)⟩, ⟨234, true, (126223/1000000)⟩, ⟨36, false, (262159/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 28, 29, 41, 47, 49, 50, 51, 53, 55, 57, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [14, 62, 59], ⟨345, true, (72337/250000)⟩⟩, ⟨.polynomial 73, [62, 22, 56], ⟨136, true, (368631/1000000)⟩⟩, ⟨.polynomial 5, [27, 32, 74, 2, 45], ⟨29, true, (33979/250000)⟩⟩, ⟨.polynomial 47, [76, 8, 27, 36, 53], ⟨123, true, (74509/500000)⟩⟩, ⟨.polynomial 6, [77, 36, 75, 71, 30], ⟨38, true, (2343/25000)⟩⟩, ⟨.polynomial 6, [78, 37, 76, 72, 54], ⟨235, true, (36951/250000)⟩⟩, ⟨.polynomial 62, [30, 23, 1, 4, 40], ⟨138, true, (34527/250000)⟩⟩, ⟨.polynomial 8, [3, 71, 74, 12, 44], ⟨234, true, (7913/62500)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (7913/62500)⟩, ⟨138, true, (34527/250000)⟩, ⟨235, true, (36951/250000)⟩, ⟨38, true, (2343/25000)⟩, ⟨123, true, (74509/500000)⟩, ⟨29, true, (33979/250000)⟩, ⟨136, true, (368631/1000000)⟩, ⟨345, true, (72337/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [71, 25, 70, 1, 30], ⟨358, true, (137543/1000000)⟩⟩, ⟨.polynomial 10, [13, 75, 79, 10, 61], ⟨146, true, (184639/1000000)⟩⟩, ⟨.polynomial 63, [80, 10, 13, 76, 62], ⟨469, true, (49299/250000)⟩⟩, ⟨.polynomial 11, [3, 1, 77, 16, 54], ⟨346, true, (51869/500000)⟩⟩, ⟨.polynomial 49, [83, 72, 14, 11, 35], ⟨45, true, (287651/1000000)⟩⟩, ⟨.polynomial 14, [85, 44, 81, 14, 61], ⟨129, true, (13449/125000)⟩⟩, ⟨.polynomial 64, [38, 45, 82, 19, 62], ⟨139, true, (153877/1000000)⟩⟩, ⟨.polynomial 52, [20, 71, 0, 75, 38], ⟨149, true, (127377/1000000)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (127377/1000000)⟩, ⟨139, true, (153877/1000000)⟩, ⟨129, true, (13449/125000)⟩, ⟨45, true, (287651/1000000)⟩, ⟨346, true, (51869/500000)⟩, ⟨469, true, (49299/250000)⟩, ⟨146, true, (184639/1000000)⟩, ⟨358, true, (137543/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [36, 70, 81, 43, 29], ⟨127, true, (150747/1000000)⟩⟩, ⟨.polynomial 17, [15, 86, 72, 88, 78, 46, 63], ⟨367, true, (46027/250000)⟩⟩, ⟨.polynomial 69, [17, 27, 78, 46, 81, 88, 58], ⟨56, true, (260527/1000000)⟩⟩, ⟨.polynomial 55, [43, 85, 17, 44, 28, 11, 62], ⟨36, true, (146017/500000)⟩⟩, ⟨.polynomial 19, [10, 85, 75, 20, 38, 6, 35], ⟨147, true, (170017/1000000)⟩⟩, ⟨.polynomial 20, [46, 83, 87, 92, 91, 15, 62], ⟨26, true, (259427/1000000)⟩⟩, ⟨.polynomial 21, [38, 63, 23, 84, 88, 85, 12], ⟨235, false, (335013/500000)⟩⟩, ⟨.polynomial 56, [10, 84, 35, 47, 92, 28, 46], ⟨47, true, (212629/1000000)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (212629/1000000)⟩, ⟨235, false, (335013/500000)⟩, ⟨26, true, (259427/1000000)⟩, ⟨147, true, (170017/1000000)⟩, ⟨36, true, (146017/500000)⟩, ⟨56, true, (260527/1000000)⟩, ⟨367, true, (46027/250000)⟩, ⟨127, true, (150747/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 65, [18, 13, 86, 24, 30, 82, 62], ⟨256, true, (4291/31250)⟩⟩, ⟨.polynomial 70, [50, 35, 25, 94, 22, 37, 72], ⟨257, true, (207887/1000000)⟩⟩, ⟨.polynomial 26, [10, 45, 12, 44, 26, 81, 69], ⟨679, true, (63433/500000)⟩⟩, ⟨.polynomial 58, [52, 81, 31, 92, 99, 38, 70], ⟨79, true, (130099/1000000)⟩⟩, ⟨.polynomial 74, [53, 32, 71], ⟨12, true, (101847/1000000)⟩⟩, ⟨.polynomial 27, [7, 99, 95], ⟨24, true, (445427/1000000)⟩⟩, ⟨.polynomial 75, [0, 33, 72], ⟨29, true, (14903/100000)⟩⟩, ⟨.polynomial 28, [7, 39, 10], ⟨14, true, (262937/500000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (262937/500000)⟩, ⟨29, true, (14903/100000)⟩, ⟨24, true, (445427/1000000)⟩, ⟨12, true, (101847/1000000)⟩, ⟨79, true, (130099/1000000)⟩, ⟨679, true, (63433/500000)⟩, ⟨257, true, (207887/1000000)⟩, ⟨256, true, (4291/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨14, true, (262937/500000)⟩, ⟨29, true, (14903/100000)⟩, ⟨24, true, (445427/1000000)⟩, ⟨12, true, (101847/1000000)⟩, ⟨79, true, (130099/1000000)⟩, ⟨679, true, (63433/500000)⟩, ⟨257, true, (207887/1000000)⟩, ⟨256, true, (4291/31250)⟩, ⟨47, true, (212629/1000000)⟩, ⟨235, false, (335013/500000)⟩, ⟨26, true, (259427/1000000)⟩, ⟨147, true, (170017/1000000)⟩, ⟨36, true, (146017/500000)⟩, ⟨56, true, (260527/1000000)⟩, ⟨367, true, (46027/250000)⟩, ⟨127, true, (150747/1000000)⟩, ⟨149, true, (127377/1000000)⟩, ⟨129, true, (13449/125000)⟩, ⟨346, true, (51869/500000)⟩, ⟨358, true, (137543/1000000)⟩, ⟨234, true, (7913/62500)⟩, ⟨123, true, (74509/500000)⟩, ⟨249, true, (188681/250000)⟩, ⟨15, true, (192653/500000)⟩, ⟨134, true, (708367/1000000)⟩, ⟨157, true, (74539/500000)⟩, ⟨17, true, (35807/250000)⟩, ⟨16, true, (204877/500000)⟩, ⟨579, true, (44317/250000)⟩, ⟨479, true, (12069/50000)⟩, ⟨267, true, (107121/500000)⟩, ⟨247, true, (52543/125000)⟩, ⟨36, false, (262159/500000)⟩, ⟨478, false, (543267689419/1000000000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨245, false, (611191274133/1000000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 23, 24, 28, 32, 34, 37, 39, 40, 41, 42, 43, 51, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [8, 4, 29], ⟨49, true, (146027/250000)⟩⟩, ⟨.polynomial 59, [68, 5, 29], ⟨59, true, (400367/1000000)⟩⟩, ⟨.polynomial 31, [66, 9, 59], ⟨245, true, (20207/62500)⟩⟩, ⟨.polynomial 71, [34, 18, 14], ⟨124, true, (185277/250000)⟩⟩, ⟨.polynomial 72, [10, 19, 29], ⟨125, true, (7933/15625)⟩⟩, ⟨.polynomial 32, [11, 68, 33], ⟨259, true, (95631/200000)⟩⟩, ⟨.polynomial 60, [21, 36, 59], ⟨126, true, (457989/1000000)⟩⟩, ⟨.polynomial 33, [37, 70, 12], ⟨269, true, (108527/250000)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (108527/250000)⟩, ⟨126, true, (457989/1000000)⟩, ⟨259, true, (95631/200000)⟩, ⟨125, true, (7933/15625)⟩, ⟨124, true, (185277/250000)⟩, ⟨245, true, (20207/62500)⟩, ⟨59, true, (400367/1000000)⟩, ⟨49, true, (146027/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 34, [26, 68, 65], ⟨345, true, (144869/500000)⟩⟩, ⟨.polynomial 35, [68, 23, 62], ⟨136, true, (92527/250000)⟩⟩, ⟨.polynomial 38, [33], ⟨13, true, (192653/500000)⟩⟩, ⟨.polynomial 39, [2], ⟨135, false, (355131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 76, 80, 22, 1, 33, 50], ⟨136, false, (511989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [63, 77, 81, 23, 13, 9], ⟨146, true, (2929/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [64, 78, 82, 24, 13, 36], ⟨469, true, (99043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [65, 79, 83, 25, 38, 10, 73], ⟨156, true, (61293/250000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (61293/250000)⟩, ⟨469, true, (99043/500000)⟩, ⟨146, true, (2929/15625)⟩, ⟨136, false, (511989/1000000)⟩, ⟨135, false, (355131/500000)⟩, ⟨13, true, (192653/500000)⟩, ⟨136, true, (92527/250000)⟩, ⟨345, true, (144869/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 80, 84, 26, 14, 10, 72], ⟨569, true, (97731/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [63, 28, 43, 25, 87, 37, 38], ⟨237, true, (115571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [62, 43, 44, 85, 30, 78, 8], ⟨367, true, (46061/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [62, 47, 23, 86, 21, 16, 41], ⟨247, true, (16999/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [63, 48, 24, 87, 30, 27, 12], ⟨267, true, (21837/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [64, 49, 25, 88, 89, 78, 6], ⟨467, true, (21817/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 79, 29, 86, 87, 84, 41], ⟨368, true, (99777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [64, 9, 16, 87, 64], ⟨126, false, (57993/100000)⟩⟩]
def state40 : List Endpoint := [⟨126, false, (57993/100000)⟩, ⟨368, true, (99777/1000000)⟩, ⟨467, true, (21817/200000)⟩, ⟨267, true, (21837/100000)⟩, ⟨247, true, (16999/40000)⟩, ⟨367, true, (46061/250000)⟩, ⟨237, true, (115571/1000000)⟩, ⟨569, true, (97731/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [65, 10, 17, 88, 64, 41], ⟨269, false, (115561/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [66, 11, 18, 89, 45, 49], ⟨346, true, (13019/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [67, 12, 19, 90, 67], ⟨146, false, (309397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [67, 56, 90, 7, 67], ⟨479, false, (356511/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [4, 81, 7, 43, 25, 86, 85], ⟨457, true, (155371/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [5, 82, 8, 44, 51, 45, 14], ⟨479, true, (246361/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 83, 9, 45, 24, 84, 13], ⟨579, true, (181399/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 36, 94, 10, 34, 58, 97], ⟨17, true, (5837/40000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (5837/40000)⟩, ⟨579, true, (181399/1000000)⟩, ⟨479, true, (246361/1000000)⟩, ⟨457, true, (155371/1000000)⟩, ⟨479, false, (356511/1000000)⟩, ⟨146, false, (309397/1000000)⟩, ⟨346, true, (13019/125000)⟩, ⟨269, false, (115561/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [71, 89, 92, 6, 21, 32, 55], ⟨16, true, (416409/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 86, 14, 92, 94, 17], ⟨157, true, (74917/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [67, 85, 89, 12, 54, 16, 99], ⟨236, true, (102617/1000000)⟩⟩, ⟨.polynomial 42, [13, 88], ⟨134, true, (141787/200000)⟩⟩, ⟨.polynomial 43, [44, 4, 47], ⟨14, true, (528571/1000000)⟩⟩, ⟨.polynomial 61, [45, 41, 7], ⟨49, true, (589089/1000000)⟩⟩, ⟨.polynomial 44, [105, 6, 4], ⟨15, true, (388759/1000000)⟩⟩, ⟨.polynomial 66, [19, 54, 50], ⟨124, true, (745739/1000000)⟩⟩]
def state42 : List Endpoint := [⟨124, true, (745739/1000000)⟩, ⟨15, true, (388759/1000000)⟩, ⟨49, true, (589089/1000000)⟩, ⟨14, true, (528571/1000000)⟩, ⟨134, true, (141787/200000)⟩, ⟨236, true, (102617/1000000)⟩, ⟨157, true, (74917/500000)⟩, ⟨16, true, (416409/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨124, true, (745739/1000000)⟩, ⟨15, true, (388759/1000000)⟩, ⟨49, true, (589089/1000000)⟩, ⟨14, true, (528571/1000000)⟩, ⟨134, true, (141787/200000)⟩, ⟨236, true, (102617/1000000)⟩, ⟨16, true, (416409/1000000)⟩, ⟨17, true, (5837/40000)⟩, ⟨579, true, (181399/1000000)⟩, ⟨479, true, (246361/1000000)⟩, ⟨457, true, (155371/1000000)⟩, ⟨479, false, (356511/1000000)⟩, ⟨146, false, (309397/1000000)⟩, ⟨346, true, (13019/125000)⟩, ⟨269, false, (115561/200000)⟩, ⟨368, true, (99777/1000000)⟩, ⟨467, true, (21817/200000)⟩, ⟨267, true, (21837/100000)⟩, ⟨247, true, (16999/40000)⟩, ⟨367, true, (46061/250000)⟩, ⟨569, true, (97731/500000)⟩, ⟨136, false, (511989/1000000)⟩, ⟨135, false, (355131/500000)⟩, ⟨13, true, (192653/500000)⟩, ⟨29, true, (14903/100000)⟩, ⟨24, true, (445427/1000000)⟩, ⟨12, true, (101847/1000000)⟩, ⟨257, true, (207887/1000000)⟩, ⟨235, false, (335013/500000)⟩, ⟨147, true, (170017/1000000)⟩, ⟨56, true, (260527/1000000)⟩, ⟨127, true, (150747/1000000)⟩, ⟨149, true, (127377/1000000)⟩, ⟨358, true, (137543/1000000)⟩, ⟨234, true, (7913/62500)⟩, ⟨36, false, (262159/500000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨138, false, (629789246799/1000000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (579703/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 27, 28, 29, 41, 42, 43, 46, 49, 51, 53, 55, 56, 59, 60, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [18, 64, 9], ⟨249, true, (47771/62500)⟩⟩, ⟨.polynomial 76, [28, 65, 9], ⟨259, true, (241143/500000)⟩⟩, ⟨.polynomial 77, [33, 19, 56], ⟨126, true, (462117/1000000)⟩⟩, ⟨.polynomial 46, [16, 64, 61], ⟨345, true, (36269/125000)⟩⟩, ⟨.polynomial 73, [64, 23, 58], ⟨136, true, (92561/250000)⟩⟩, ⟨.polynomial 78, [21, 61, 57], ⟨478, true, (59017/200000)⟩⟩, ⟨.polynomial 47, [77, 10, 29, 40, 55], ⟨123, true, (75053/500000)⟩⟩, ⟨.polynomial 6, [78, 40, 77, 73, 35], ⟨38, true, (49777/500000)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (49777/500000)⟩, ⟨123, true, (75053/500000)⟩, ⟨478, true, (59017/200000)⟩, ⟨136, true, (92561/250000)⟩, ⟨345, true, (36269/125000)⟩, ⟨126, true, (462117/1000000)⟩, ⟨259, true, (241143/500000)⟩, ⟨249, true, (47771/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 6, [79, 41, 78, 74, 56], ⟨235, true, (148097/1000000)⟩⟩, ⟨.polynomial 62, [32, 24, 1, 4, 44], ⟨138, true, (71811/500000)⟩⟩, ⟨.polynomial 8, [3, 73, 76, 14, 47], ⟨234, true, (126853/1000000)⟩⟩, ⟨.polynomial 48, [73, 26, 72, 1, 32], ⟨358, true, (139061/1000000)⟩⟩, ⟨.polynomial 10, [15, 77, 81, 12, 63], ⟨146, true, (9427/50000)⟩⟩, ⟨.polynomial 63, [82, 12, 15, 78, 64], ⟨469, true, (100123/500000)⟩⟩, ⟨.polynomial 11, [3, 1, 79, 18, 57], ⟨346, true, (104427/1000000)⟩⟩, ⟨.polynomial 49, [85, 74, 16, 11, 37], ⟨45, true, (4529/15625)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (4529/15625)⟩, ⟨346, true, (104427/1000000)⟩, ⟨469, true, (100123/500000)⟩, ⟨146, true, (9427/50000)⟩, ⟨358, true, (139061/1000000)⟩, ⟨234, true, (126853/1000000)⟩, ⟨138, true, (71811/500000)⟩, ⟨235, true, (148097/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 14, [42, 48, 83, 16, 63], ⟨129, true, (111109/1000000)⟩⟩, ⟨.polynomial 64, [40, 49, 84, 21, 64], ⟨139, true, (155219/1000000)⟩⟩, ⟨.polynomial 52, [22, 73, 0, 77, 40], ⟨149, true, (127913/1000000)⟩⟩, ⟨.polynomial 79, [88, 16, 25, 84, 31], ⟨26, true, (264071/1000000)⟩⟩, ⟨.polynomial 54, [38, 73, 84, 49, 31], ⟨127, true, (15521/100000)⟩⟩, ⟨.polynomial 17, [16, 89, 75, 91, 81, 51, 66], ⟨367, true, (46317/250000)⟩⟩, ⟨.polynomial 55, [45, 87, 17, 47, 28, 11, 65], ⟨36, true, (294719/1000000)⟩⟩, ⟨.polynomial 19, [10, 87, 77, 22, 39, 6, 37], ⟨147, true, (34869/200000)⟩⟩]
def state45 : List Endpoint := [⟨147, true, (34869/200000)⟩, ⟨36, true, (294719/1000000)⟩, ⟨367, true, (46317/250000)⟩, ⟨127, true, (15521/100000)⟩, ⟨26, true, (264071/1000000)⟩, ⟨149, true, (127913/1000000)⟩, ⟨139, true, (155219/1000000)⟩, ⟨129, true, (111109/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [8, 84, 34, 47, 92, 28, 46], ⟨47, true, (43013/200000)⟩⟩, ⟨.polynomial 65, [16, 11, 86, 24, 30, 82, 63], ⟨256, true, (139111/1000000)⟩⟩, ⟨.polynomial 70, [51, 34, 25, 94, 50, 36, 72], ⟨257, true, (214053/1000000)⟩⟩, ⟨.polynomial 80, [1, 80, 47, 6, 25, 81, 41], ⟨157, true, (152521/1000000)⟩⟩, ⟨.polynomial 26, [9, 45, 11, 44, 27, 82, 71], ⟨679, true, (129169/1000000)⟩⟩, ⟨.polynomial 58, [54, 82, 32, 93, 55, 38, 72], ⟨79, true, (134443/1000000)⟩⟩, ⟨.polynomial 74, [55, 33, 73], ⟨12, true, (28403/250000)⟩⟩, ⟨.polynomial 27, [11, 100, 96], ⟨24, true, (450071/1000000)⟩⟩]
def state46 : List Endpoint := [⟨24, true, (450071/1000000)⟩, ⟨12, true, (28403/250000)⟩, ⟨79, true, (134443/1000000)⟩, ⟨679, true, (129169/1000000)⟩, ⟨157, true, (152521/1000000)⟩, ⟨257, true, (214053/1000000)⟩, ⟨256, true, (139111/1000000)⟩, ⟨47, true, (43013/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨24, true, (450071/1000000)⟩, ⟨12, true, (28403/250000)⟩, ⟨79, true, (134443/1000000)⟩, ⟨679, true, (129169/1000000)⟩, ⟨157, true, (152521/1000000)⟩, ⟨257, true, (214053/1000000)⟩, ⟨256, true, (139111/1000000)⟩, ⟨47, true, (43013/200000)⟩, ⟨147, true, (34869/200000)⟩, ⟨36, true, (294719/1000000)⟩, ⟨367, true, (46317/250000)⟩, ⟨127, true, (15521/100000)⟩, ⟨26, true, (264071/1000000)⟩, ⟨149, true, (127913/1000000)⟩, ⟨129, true, (111109/1000000)⟩, ⟨346, true, (104427/1000000)⟩, ⟨358, true, (139061/1000000)⟩, ⟨234, true, (126853/1000000)⟩, ⟨123, true, (75053/500000)⟩, ⟨478, true, (59017/200000)⟩, ⟨249, true, (47771/62500)⟩, ⟨49, true, (589089/1000000)⟩, ⟨134, true, (141787/200000)⟩, ⟨16, true, (416409/1000000)⟩, ⟨17, true, (5837/40000)⟩, ⟨579, true, (181399/1000000)⟩, ⟨479, true, (246361/1000000)⟩, ⟨457, true, (155371/1000000)⟩, ⟨267, true, (21837/100000)⟩, ⟨247, true, (16999/40000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 25, 26, 31, 34, 36, 38, 39, 40, 41, 42, 49, 50, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 75, [0, 21, 35], ⟨29, true, (82337/500000)⟩⟩, ⟨.polynomial 81, [10, 61, 16], ⟨34, true, (246073/500000)⟩⟩, ⟨.polynomial 28, [9, 26, 10], ⟨14, true, (107067/200000)⟩⟩, ⟨.polynomial 29, [10, 5, 29], ⟨49, true, (595869/1000000)⟩⟩, ⟨.polynomial 30, [63, 28, 8], ⟨15, true, (195723/500000)⟩⟩, ⟨.polynomial 59, [64, 7, 30], ⟨59, true, (204421/500000)⟩⟩, ⟨.polynomial 31, [62, 12, 57], ⟨245, true, (325111/1000000)⟩⟩, ⟨.polynomial 71, [36, 18, 15], ⟨124, true, (75453/100000)⟩⟩]
def state47 : List Endpoint := [⟨124, true, (75453/100000)⟩, ⟨245, true, (325111/1000000)⟩, ⟨59, true, (204421/500000)⟩, ⟨15, true, (195723/500000)⟩, ⟨49, true, (595869/1000000)⟩, ⟨14, true, (107067/200000)⟩, ⟨34, true, (246073/500000)⟩, ⟨29, true, (82337/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [44, 19, 16], ⟨247, false, (530831/1000000)⟩⟩, ⟨.polynomial 32, [14, 64, 34], ⟨259, true, (122113/250000)⟩⟩, ⟨.polynomial 60, [21, 38, 57], ⟨126, true, (23329/50000)⟩⟩, ⟨.polynomial 33, [39, 66, 14], ⟨269, true, (440539/1000000)⟩⟩, ⟨.polynomial 34, [27, 66, 63], ⟨345, true, (290427/1000000)⟩⟩, ⟨.polynomial 35, [66, 23, 60], ⟨136, true, (92817/250000)⟩⟩, ⟨.polynomial 82, [33, 5], ⟨248, true, (70983/500000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (195723/500000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (195723/500000)⟩, ⟨248, true, (70983/500000)⟩, ⟨136, true, (92817/250000)⟩, ⟨345, true, (290427/1000000)⟩, ⟨269, true, (440539/1000000)⟩, ⟨126, true, (23329/50000)⟩, ⟨259, true, (122113/250000)⟩, ⟨247, false, (530831/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 39, [3], ⟨135, false, (709573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [61, 73, 77, 29, 14, 9], ⟨146, true, (95421/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 74, 78, 30, 14, 38], ⟨469, true, (201249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 75, 79, 31, 13, 9, 69], ⟨569, true, (198239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [60, 28, 44, 27, 82, 37, 38], ⟨237, true, (58121/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [59, 25, 45, 80, 19, 8, 43], ⟨347, true, (81023/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [60, 26, 46, 81, 31, 76, 8], ⟨367, true, (186223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 48, 25, 82, 23, 16, 43], ⟨247, true, (8593/20000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (8593/20000)⟩, ⟨367, true, (186223/1000000)⟩, ⟨347, true, (81023/200000)⟩, ⟨237, true, (58121/500000)⟩, ⟨569, true, (198239/1000000)⟩, ⟨469, true, (201249/1000000)⟩, ⟨146, true, (95421/500000)⟩, ⟨135, false, (709573/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 49, 26, 83, 36, 30, 12], ⟨267, true, (222557/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [62, 50, 27, 84, 85, 76, 6], ⟨467, true, (109569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [62, 8, 15, 82, 62], ⟨126, false, (18017/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [63, 9, 16, 83, 62, 41], ⟨269, false, (573983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 10, 17, 84, 45, 50], ⟨346, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [65, 11, 18, 85, 65], ⟨146, false, (150403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,5, false⟩, [21, 4, 5, 86, 23, 57], ⟨456, true, (47163/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [66, 57, 86, 7, 66], ⟨479, false, (87959/250000)⟩⟩]
def state50 : List Endpoint := [⟨479, false, (87959/250000)⟩, ⟨456, true, (47163/500000)⟩, ⟨146, false, (150403/500000)⟩, ⟨346, true, (52383/500000)⟩, ⟨269, false, (573983/1000000)⟩, ⟨126, false, (18017/31250)⟩, ⟨467, true, (109569/1000000)⟩, ⟨267, true, (222557/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [5, 79, 7, 43, 25, 84, 1], ⟨457, true, (157119/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [6, 80, 8, 44, 53, 46, 14], ⟨479, true, (125157/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [7, 81, 9, 45, 24, 82, 14], ⟨579, true, (185119/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [7, 38, 90, 10, 36, 58, 93], ⟨17, true, (150039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [70, 5, 90, 7, 20, 33, 31], ⟨16, true, (105821/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [70, 45, 90, 15, 69, 67], ⟨478, false, (271059/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [0, 83, 87, 12, 55, 17, 95], ⟨236, true, (51397/500000)⟩⟩, ⟨.polynomial 42, [13, 86], ⟨134, true, (709419/1000000)⟩⟩]
def state51 : List Endpoint := [⟨134, true, (709419/1000000)⟩, ⟨236, true, (51397/500000)⟩, ⟨478, false, (271059/500000)⟩, ⟨16, true, (105821/250000)⟩, ⟨17, true, (150039/1000000)⟩, ⟨579, true, (185119/1000000)⟩, ⟨479, true, (125157/500000)⟩, ⟨457, true, (157119/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨134, true, (709419/1000000)⟩, ⟨236, true, (51397/500000)⟩, ⟨16, true, (105821/250000)⟩, ⟨17, true, (150039/1000000)⟩, ⟨579, true, (185119/1000000)⟩, ⟨479, true, (125157/500000)⟩, ⟨457, true, (157119/1000000)⟩, ⟨479, false, (87959/250000)⟩, ⟨456, true, (47163/500000)⟩, ⟨146, false, (150403/500000)⟩, ⟨346, true, (52383/500000)⟩, ⟨269, false, (573983/1000000)⟩, ⟨467, true, (109569/1000000)⟩, ⟨267, true, (222557/1000000)⟩, ⟨247, true, (8593/20000)⟩, ⟨367, true, (186223/1000000)⟩, ⟨569, true, (198239/1000000)⟩, ⟨135, false, (709573/1000000)⟩, ⟨13, true, (195723/500000)⟩, ⟨248, true, (70983/500000)⟩, ⟨247, false, (530831/1000000)⟩, ⟨29, true, (82337/500000)⟩, ⟨24, true, (450071/1000000)⟩, ⟨12, true, (28403/250000)⟩, ⟨79, true, (134443/1000000)⟩, ⟨157, true, (152521/1000000)⟩, ⟨257, true, (214053/1000000)⟩, ⟨256, true, (139111/1000000)⟩, ⟨47, true, (43013/200000)⟩, ⟨147, true, (34869/200000)⟩, ⟨127, true, (15521/100000)⟩, ⟨149, true, (127913/1000000)⟩, ⟨358, true, (139061/1000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨38, false, (225201834117/500000000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 23, 24, 25, 31, 39, 40, 41, 42, 44, 45, 46, 47, 48, 51, 53, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 43, [28, 3, 29], ⟨14, true, (539449/1000000)⟩⟩, ⟨.polynomial 61, [29, 25, 6], ⟨49, true, (299911/500000)⟩⟩, ⟨.polynomial 44, [63, 5, 27], ⟨15, true, (9889/25000)⟩⟩, ⟨.polynomial 83, [61, 30, 11], ⟨245, true, (326437/1000000)⟩⟩, ⟨.polynomial 66, [18, 34, 33], ⟨124, true, (151841/200000)⟩⟩, ⟨.polynomial 67, [19, 62, 10], ⟨249, true, (193241/250000)⟩⟩, ⟨.polynomial 76, [32, 63, 10], ⟨259, true, (123043/250000)⟩⟩, ⟨.polynomial 77, [37, 20, 57], ⟨126, true, (470767/1000000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (470767/1000000)⟩, ⟨259, true, (123043/250000)⟩, ⟨249, true, (193241/250000)⟩, ⟨124, true, (151841/200000)⟩, ⟨245, true, (326437/1000000)⟩, ⟨15, true, (9889/25000)⟩, ⟨49, true, (299911/500000)⟩, ⟨14, true, (539449/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [18, 64, 16], ⟨345, true, (73023/250000)⟩⟩, ⟨.polynomial 73, [64, 24, 59], ⟨136, true, (372223/1000000)⟩⟩, ⟨.polynomial 78, [22, 62, 58], ⟨478, true, (295569/1000000)⟩⟩, ⟨.polynomial 84, [75, 30, 33, 70, 57], ⟨234, true, (127757/1000000)⟩⟩, ⟨.polynomial 47, [76, 12, 30, 0, 57], ⟨123, true, (15177/100000)⟩⟩, ⟨.polynomial 6, [77, 45, 76, 72, 57], ⟨235, true, (148411/1000000)⟩⟩, ⟨.polynomial 10, [13, 72, 76, 9, 61], ⟨146, true, (96071/500000)⟩⟩, ⟨.polynomial 11, [3, 0, 73, 15, 54], ⟨346, true, (26303/250000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (26303/250000)⟩, ⟨146, true, (96071/500000)⟩, ⟨235, true, (148411/1000000)⟩, ⟨123, true, (15177/100000)⟩, ⟨234, true, (127757/1000000)⟩, ⟨478, true, (295569/1000000)⟩, ⟨136, true, (372223/1000000)⟩, ⟨345, true, (73023/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 85, [12, 28, 74, 22, 36], ⟨456, true, (47453/500000)⟩⟩, ⟨.polynomial 86, [75, 22, 11, 29, 37], ⟨469, true, (101701/500000)⟩⟩, ⟨.polynomial 49, [81, 72, 15, 9, 35], ⟨45, true, (147/500)⟩⟩, ⟨.polynomial 14, [42, 50, 79, 14, 62], ⟨129, true, (14363/125000)⟩⟩, ⟨.polynomial 64, [38, 51, 80, 20, 63], ⟨139, true, (156619/1000000)⟩⟩, ⟨.polynomial 52, [21, 72, 0, 75, 38], ⟨149, true, (64209/500000)⟩⟩, ⟨.polynomial 79, [84, 14, 24, 80, 31], ⟨26, true, (276413/1000000)⟩⟩, ⟨.polynomial 54, [37, 72, 80, 52, 30], ⟨127, true, (39913/250000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (39913/250000)⟩, ⟨26, true, (276413/1000000)⟩, ⟨149, true, (64209/500000)⟩, ⟨139, true, (156619/1000000)⟩, ⟨129, true, (14363/125000)⟩, ⟨45, true, (147/500)⟩, ⟨469, true, (101701/500000)⟩, ⟨456, true, (47453/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 55, [42, 82, 14, 46, 26, 12, 63], ⟨36, true, (2399/8000)⟩⟩, ⟨.polynomial 19, [10, 82, 75, 19, 37, 5, 36], ⟨147, true, (89153/500000)⟩⟩, ⟨.polynomial 56, [7, 81, 32, 44, 87, 26, 43], ⟨47, true, (218189/1000000)⟩⟩, ⟨.polynomial 65, [13, 9, 83, 21, 28, 80, 61], ⟨256, true, (70407/500000)⟩⟩, ⟨.polynomial 70, [50, 32, 22, 89, 49, 34, 70], ⟨257, true, (55359/250000)⟩⟩, ⟨.polynomial 80, [1, 78, 45, 5, 22, 79, 40], ⟨157, true, (157699/1000000)⟩⟩, ⟨.polynomial 26, [8, 43, 10, 42, 24, 80, 69], ⟨679, true, (131401/1000000)⟩⟩, ⟨.polynomial 58, [53, 80, 30, 88, 54, 36, 70], ⟨79, true, (140011/1000000)⟩⟩]
def state55 : List Endpoint := [⟨79, true, (140011/1000000)⟩, ⟨679, true, (131401/1000000)⟩, ⟨157, true, (157699/1000000)⟩, ⟨257, true, (55359/250000)⟩, ⟨256, true, (70407/500000)⟩, ⟨47, true, (218189/1000000)⟩, ⟨147, true, (89153/500000)⟩, ⟨36, true, (2399/8000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨79, true, (140011/1000000)⟩, ⟨679, true, (131401/1000000)⟩, ⟨157, true, (157699/1000000)⟩, ⟨257, true, (55359/250000)⟩, ⟨256, true, (70407/500000)⟩, ⟨47, true, (218189/1000000)⟩, ⟨147, true, (89153/500000)⟩, ⟨36, true, (2399/8000)⟩, ⟨127, true, (39913/250000)⟩, ⟨26, true, (276413/1000000)⟩, ⟨149, true, (64209/500000)⟩, ⟨129, true, (14363/125000)⟩, ⟨456, true, (47453/500000)⟩, ⟨346, true, (26303/250000)⟩, ⟨123, true, (15177/100000)⟩, ⟨234, true, (127757/1000000)⟩, ⟨478, true, (295569/1000000)⟩, ⟨136, true, (372223/1000000)⟩, ⟨249, true, (193241/250000)⟩, ⟨49, true, (299911/500000)⟩, ⟨14, true, (539449/1000000)⟩, ⟨134, true, (709419/1000000)⟩, ⟨16, true, (105821/250000)⟩, ⟨17, true, (150039/1000000)⟩, ⟨579, true, (185119/1000000)⟩, ⟨479, true, (125157/500000)⟩, ⟨457, true, (157119/1000000)⟩, ⟨267, true, (222557/1000000)⟩, ⟨247, true, (8593/20000)⟩, ⟨24, true, (450071/1000000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 19, 20, 21, 22, 26, 30, 31, 32, 34, 35, 36, 37, 38, 45, 46, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 74, [29, 20, 36], ⟨12, true, (64567/500000)⟩⟩, ⟨.polynomial 27, [10, 59, 55], ⟨24, true, (462413/1000000)⟩⟩, ⟨.polynomial 75, [0, 21, 37], ⟨29, true, (187749/1000000)⟩⟩, ⟨.polynomial 28, [8, 26, 9], ⟨14, true, (273267/500000)⟩⟩, ⟨.polynomial 29, [9, 4, 29], ⟨49, true, (304257/500000)⟩⟩, ⟨.polynomial 30, [62, 28, 7], ⟨15, true, (200369/500000)⟩⟩, ⟨.polynomial 59, [63, 6, 30], ⟨59, true, (41813/100000)⟩⟩, ⟨.polynomial 31, [61, 11, 19], ⟨245, true, (4109/12500)⟩⟩]
def state56 : List Endpoint := [⟨245, true, (4109/12500)⟩, ⟨59, true, (41813/100000)⟩, ⟨15, true, (200369/500000)⟩, ⟨49, true, (304257/500000)⟩, ⟨14, true, (273267/500000)⟩, ⟨29, true, (187749/1000000)⟩, ⟨24, true, (462413/1000000)⟩, ⟨12, true, (64567/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 71, [36, 16, 14], ⟨124, true, (95951/125000)⟩⟩, ⟨.polynomial 71, [45, 17, 15], ⟨247, false, (130607/250000)⟩⟩, ⟨.polynomial 72, [13, 18, 12], ⟨125, true, (538787/1000000)⟩⟩, ⟨.polynomial 32, [14, 64, 35], ⟨259, true, (99911/200000)⟩⟩, ⟨.polynomial 60, [20, 39, 58], ⟨126, true, (475209/1000000)⟩⟩, ⟨.polynomial 33, [40, 66, 14], ⟨269, true, (223479/500000)⟩⟩, ⟨.polynomial 34, [27, 66, 26], ⟨345, true, (146559/500000)⟩⟩, ⟨.polynomial 82, [31, 5], ⟨248, true, (144627/1000000)⟩⟩]
def state57 : List Endpoint := [⟨248, true, (144627/1000000)⟩, ⟨345, true, (146559/500000)⟩, ⟨269, true, (223479/500000)⟩, ⟨126, true, (475209/1000000)⟩, ⟨259, true, (99911/200000)⟩, ⟨125, true, (538787/1000000)⟩, ⟨247, false, (130607/250000)⟩, ⟨124, true, (95951/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 38, [10], ⟨13, true, (200369/500000)⟩⟩, ⟨.polynomial 39, [2], ⟨135, false, (353441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [61, 72, 76, 27, 14, 9], ⟨146, true, (194433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 73, 77, 28, 14, 37], ⟨469, true, (51099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [63, 74, 78, 29, 14, 9, 70], ⟨156, true, (252053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [64, 75, 79, 30, 14, 9, 70], ⟨569, true, (25157/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [60, 24, 45, 79, 29, 74, 39], ⟨367, true, (189427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 47, 23, 80, 21, 15, 41], ⟨247, true, (437453/1000000)⟩⟩]
def state58 : List Endpoint := [⟨247, true, (437453/1000000)⟩, ⟨367, true, (189427/1000000)⟩, ⟨569, true, (25157/125000)⟩, ⟨156, true, (252053/1000000)⟩, ⟨469, true, (51099/250000)⟩, ⟨146, true, (194433/1000000)⟩, ⟨135, false, (353441/500000)⟩, ⟨13, true, (200369/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 48, 24, 81, 33, 28, 10], ⟨267, true, (228989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [62, 49, 25, 82, 83, 37, 5], ⟨467, true, (11049/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 7, 13, 80, 41, 47], ⟨346, true, (6597/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [63, 8, 14, 81, 63], ⟨146, false, (292177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 34, 36, 4, 64], ⟨127, false, (244627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [65, 35, 37, 5, 64, 40], ⟨279, false, (38043/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [20, 4, 5, 84, 66, 1], ⟨126, false, (284403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [21, 5, 6, 85, 66, 1], ⟨269, false, (35483/62500)⟩⟩]
def state59 : List Endpoint := [⟨269, false, (35483/62500)⟩, ⟨126, false, (284403/500000)⟩, ⟨279, false, (38043/200000)⟩, ⟨127, false, (244627/1000000)⟩, ⟨146, false, (292177/1000000)⟩, ⟨346, true, (6597/62500)⟩, ⟨467, true, (11049/100000)⟩, ⟨267, true, (228989/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,5, false⟩, [22, 6, 7, 86, 24, 58], ⟨456, true, (97491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [23, 7, 8, 87, 51, 58], ⟨469, true, (52009/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [69, 59, 87, 10, 69], ⟨479, false, (344033/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 2,6, true⟩, [4, 81, 10, 43, 4], ⟨267, false, (158077/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [5, 82, 11, 44, 28, 86, 3], ⟨457, true, (32137/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [6, 83, 12, 45, 28, 18], ⟨147, true, (180077/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [7, 84, 13, 46, 56, 48, 4], ⟨479, true, (64037/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,1, false⟩, [8, 85, 14, 47, 28, 18], ⟨157, true, (158837/1000000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (158837/1000000)⟩, ⟨479, true, (64037/250000)⟩, ⟨147, true, (180077/1000000)⟩, ⟨457, true, (32137/200000)⟩, ⟨267, false, (158077/500000)⟩, ⟨479, false, (344033/1000000)⟩, ⟨469, true, (52009/250000)⟩, ⟨456, true, (97491/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨157, true, (158837/1000000)⟩, ⟨479, true, (64037/250000)⟩, ⟨147, true, (180077/1000000)⟩, ⟨457, true, (32137/200000)⟩, ⟨267, false, (158077/500000)⟩, ⟨479, false, (344033/1000000)⟩, ⟨456, true, (97491/1000000)⟩, ⟨269, false, (35483/62500)⟩, ⟨126, false, (284403/500000)⟩, ⟨146, false, (292177/1000000)⟩, ⟨346, true, (6597/62500)⟩, ⟨467, true, (11049/100000)⟩, ⟨267, true, (228989/1000000)⟩, ⟨247, true, (437453/1000000)⟩, ⟨367, true, (189427/1000000)⟩, ⟨569, true, (25157/125000)⟩, ⟨135, false, (353441/500000)⟩, ⟨13, true, (200369/500000)⟩, ⟨248, true, (144627/1000000)⟩, ⟨259, true, (99911/200000)⟩, ⟨15, true, (200369/500000)⟩, ⟨14, true, (273267/500000)⟩, ⟨29, true, (187749/1000000)⟩, ⟨24, true, (462413/1000000)⟩, ⟨12, true, (64567/500000)⟩, ⟨79, true, (140011/1000000)⟩, ⟨679, true, (131401/1000000)⟩, ⟨257, true, (55359/250000)⟩, ⟨256, true, (70407/500000)⟩, ⟨47, true, (218189/1000000)⟩, ⟨127, true, (39913/250000)⟩, ⟨149, true, (64209/500000)⟩, ⟨129, true, (14363/125000)⟩, ⟨123, true, (15177/100000)⟩, ⟨16, true, (105821/250000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨34, false, (95527169061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (579703/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 28, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 48, 50, 51, 54, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [8, 51, 12, 30, 19, 52, 15], ⟨579, true, (189857/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 27, 59, 13, 25, 35, 62], ⟨17, true, (155467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [41, 8, 59, 12, 19, 23, 22], ⟨16, true, (216499/500000)⟩⟩, ⟨.polynomial 42, [14, 54], ⟨134, true, (35517/50000)⟩⟩, ⟨.polynomial 43, [33, 2, 6], ⟨14, true, (553733/1000000)⟩⟩, ⟨.polynomial 61, [34, 30, 6], ⟨49, true, (153587/250000)⟩⟩, ⟨.polynomial 44, [68, 4, 6], ⟨15, true, (50913/125000)⟩⟩, ⟨.polynomial 83, [66, 35, 13], ⟨245, true, (66261/200000)⟩⟩]
def state61 : List Endpoint := [⟨245, true, (66261/200000)⟩, ⟨15, true, (50913/125000)⟩, ⟨49, true, (153587/250000)⟩, ⟨14, true, (553733/1000000)⟩, ⟨134, true, (35517/50000)⟩, ⟨16, true, (216499/500000)⟩, ⟨17, true, (155467/1000000)⟩, ⟨579, true, (189857/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [21, 38, 10], ⟨124, true, (388591/500000)⟩⟩, ⟨.polynomial 66, [50, 39, 11], ⟨247, false, (520657/1000000)⟩⟩, ⟨.polynomial 67, [23, 68, 11], ⟨249, true, (786601/1000000)⟩⟩, ⟨.polynomial 76, [38, 69, 10], ⟨259, true, (504293/1000000)⟩⟩, ⟨.polynomial 77, [42, 24, 63], ⟨126, true, (481641/1000000)⟩⟩, ⟨.polynomial 46, [23, 70, 19], ⟨345, true, (296043/1000000)⟩⟩, ⟨.polynomial 73, [70, 28, 65], ⟨136, true, (375427/1000000)⟩⟩, ⟨.polynomial 78, [26, 68, 64], ⟨478, true, (29649/100000)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (29649/100000)⟩, ⟨136, true, (375427/1000000)⟩, ⟨345, true, (296043/1000000)⟩, ⟨126, true, (481641/1000000)⟩, ⟨259, true, (504293/1000000)⟩, ⟨249, true, (786601/1000000)⟩, ⟨247, false, (520657/1000000)⟩, ⟨124, true, (388591/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 84, [81, 34, 39, 76, 63], ⟨234, true, (26199/200000)⟩⟩, ⟨.polynomial 87, [0, 49, 50, 6, 58], ⟨239, true, (19531/125000)⟩⟩, ⟨.polynomial 47, [83, 14, 35, 1, 64], ⟨123, true, (77567/500000)⟩⟩, ⟨.polynomial 10, [14, 78, 82, 10, 67], ⟨146, true, (39383/200000)⟩⟩, ⟨.polynomial 11, [3, 0, 79, 16, 61], ⟨346, true, (106761/1000000)⟩⟩, ⟨.polynomial 85, [13, 32, 80, 24, 11], ⟨456, true, (1547/15625)⟩⟩, ⟨.polynomial 88, [13, 33, 81, 24, 12], ⟨146, true, (197093/1000000)⟩⟩, ⟨.polynomial 86, [82, 24, 12, 34, 13], ⟨469, true, (212679/1000000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (212679/1000000)⟩, ⟨146, true, (197093/1000000)⟩, ⟨456, true, (1547/15625)⟩, ⟨346, true, (106761/1000000)⟩, ⟨146, true, (39383/200000)⟩, ⟨123, true, (77567/500000)⟩, ⟨239, true, (19531/125000)⟩, ⟨234, true, (26199/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [88, 79, 17, 10, 40], ⟨45, true, (37781/125000)⟩⟩, ⟨.polynomial 14, [49, 56, 86, 16, 70], ⟨129, true, (14991/125000)⟩⟩, ⟨.polynomial 64, [43, 57, 87, 22, 71], ⟨139, true, (39653/250000)⟩⟩, ⟨.polynomial 52, [23, 79, 0, 82, 43], ⟨149, true, (3237/25000)⟩⟩, ⟨.polynomial 79, [91, 15, 25, 87, 37], ⟨26, true, (291129/1000000)⟩⟩, ⟨.polynomial 89, [42, 80, 59, 40, 33], ⟨147, true, (46119/250000)⟩⟩, ⟨.polynomial 54, [43, 80, 88, 0, 35], ⟨127, true, (168121/1000000)⟩⟩, ⟨.polynomial 55, [48, 90, 16, 54, 28, 14, 72], ⟨36, true, (311013/1000000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (311013/1000000)⟩, ⟨127, true, (168121/1000000)⟩, ⟨147, true, (46119/250000)⟩, ⟨26, true, (291129/1000000)⟩, ⟨149, true, (3237/25000)⟩, ⟨139, true, (39653/250000)⟩, ⟨129, true, (14991/125000)⟩, ⟨45, true, (37781/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨36, true, (311013/1000000)⟩, ⟨127, true, (168121/1000000)⟩, ⟨26, true, (291129/1000000)⟩, ⟨149, true, (3237/25000)⟩, ⟨129, true, (14991/125000)⟩, ⟨45, true, (37781/125000)⟩, ⟨469, true, (212679/1000000)⟩, ⟨146, true, (197093/1000000)⟩, ⟨456, true, (1547/15625)⟩, ⟨346, true, (106761/1000000)⟩, ⟨123, true, (77567/500000)⟩, ⟨239, true, (19531/125000)⟩, ⟨234, true, (26199/200000)⟩, ⟨478, true, (29649/100000)⟩, ⟨259, true, (504293/1000000)⟩, ⟨249, true, (786601/1000000)⟩, ⟨49, true, (153587/250000)⟩, ⟨14, true, (553733/1000000)⟩, ⟨134, true, (35517/50000)⟩, ⟨16, true, (216499/500000)⟩, ⟨17, true, (155467/1000000)⟩, ⟨579, true, (189857/1000000)⟩, ⟨479, true, (64037/250000)⟩, ⟨457, true, (32137/200000)⟩, ⟨269, false, (35483/62500)⟩, ⟨126, false, (284403/500000)⟩, ⟨467, true, (11049/100000)⟩, ⟨267, true, (228989/1000000)⟩, ⟨247, true, (437453/1000000)⟩, ⟨569, true, (25157/125000)⟩, ⟨135, false, (353441/500000)⟩, ⟨13, true, (200369/500000)⟩, ⟨29, true, (187749/1000000)⟩, ⟨24, true, (462413/1000000)⟩, ⟨12, true, (64567/500000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨59, false, (75947068197/125000000000)⟩, ⟨15, false, (121525268337/200000000000)⟩, ⟨49, false, (408866261397/500000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 26, 27, 28, 29, 30, 31, 33, 35, 39, 40, 43, 44, 45, 47, 48, 49, 54, 55, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 90, [31, 28, 55, 33, 20, 12, 41], ⟨37, true, (277403/1000000)⟩⟩, ⟨.polynomial 19, [8, 58, 51, 16, 27, 5, 25], ⟨147, true, (184479/1000000)⟩⟩, ⟨.polynomial 56, [7, 57, 25, 33, 63, 20, 32], ⟨47, true, (224313/1000000)⟩⟩, ⟨.polynomial 91, [15, 32, 18, 59, 14, 11, 39], ⟨256, true, (72523/500000)⟩⟩, ⟨.polynomial 70, [37, 25, 19, 65, 36, 27, 48], ⟨257, true, (14607/62500)⟩⟩, ⟨.polynomial 80, [1, 54, 34, 6, 19, 55, 29], ⟨157, true, (82983/500000)⟩⟩, ⟨.polynomial 26, [9, 33, 10, 32, 21, 56, 47], ⟨679, true, (67443/500000)⟩⟩, ⟨.polynomial 92, [41, 0, 26, 64, 9, 56, 32], ⟨79, true, (149017/1000000)⟩⟩]
def state65 : List Endpoint := [⟨79, true, (149017/1000000)⟩, ⟨679, true, (67443/500000)⟩, ⟨157, true, (82983/500000)⟩, ⟨257, true, (14607/62500)⟩, ⟨256, true, (72523/500000)⟩, ⟨47, true, (224313/1000000)⟩, ⟨147, true, (184479/1000000)⟩, ⟨37, true, (277403/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [41, 25, 49], ⟨12, true, (1947/12500)⟩⟩, ⟨.polynomial 27, [11, 71, 67], ⟨24, true, (477129/1000000)⟩⟩, ⟨.polynomial 75, [0, 26, 50], ⟨29, true, (216991/1000000)⟩⟩, ⟨.polynomial 81, [11, 73, 20], ⟨34, true, (255387/500000)⟩⟩, ⟨.polynomial 28, [9, 32, 10], ⟨14, true, (564259/1000000)⟩⟩, ⟨.polynomial 30, [74, 33, 7], ⟨15, true, (414433/1000000)⟩⟩, ⟨.polynomial 59, [75, 6, 35], ⟨59, true, (215937/500000)⟩⟩, ⟨.polynomial 31, [73, 11, 23], ⟨245, true, (168527/500000)⟩⟩]
def state66 : List Endpoint := [⟨245, true, (168527/500000)⟩, ⟨59, true, (215937/500000)⟩, ⟨15, true, (414433/1000000)⟩, ⟨14, true, (564259/1000000)⟩, ⟨34, true, (255387/500000)⟩, ⟨29, true, (216991/1000000)⟩, ⟨24, true, (477129/1000000)⟩, ⟨12, true, (1947/12500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 71, [44, 17, 14], ⟨124, true, (790053/1000000)⟩⟩, ⟨.polynomial 71, [58, 18, 15], ⟨247, false, (253893/500000)⟩⟩, ⟨.polynomial 72, [13, 19, 12], ⟨125, true, (567799/1000000)⟩⟩, ⟨.polynomial 32, [14, 76, 40], ⟨259, true, (516569/1000000)⟩⟩, ⟨.polynomial 60, [21, 47, 70], ⟨126, true, (49011/100000)⟩⟩, ⟨.polynomial 33, [48, 78, 14], ⟨269, true, (731/1600)⟩⟩, ⟨.polynomial 34, [31, 78, 30], ⟨345, true, (298769/1000000)⟩⟩, ⟨.polynomial 82, [36, 5], ⟨248, true, (149321/1000000)⟩⟩]
def state67 : List Endpoint := [⟨248, true, (149321/1000000)⟩, ⟨345, true, (298769/1000000)⟩, ⟨269, true, (731/1600)⟩, ⟨126, true, (49011/100000)⟩, ⟨259, true, (516569/1000000)⟩, ⟨125, true, (567799/1000000)⟩, ⟨247, false, (253893/500000)⟩, ⟨124, true, (790053/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 38, [10], ⟨13, true, (414433/1000000)⟩⟩, ⟨.polynomial 39, [2], ⟨135, false, (701231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [73, 84, 88, 28, 13, 9], ⟨146, true, (200377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [74, 85, 89, 29, 13, 8, 81], ⟨156, true, (258371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 86, 90, 30, 13, 8, 81], ⟨569, true, (205807/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [74, 27, 49, 26, 92, 41, 39], ⟨237, true, (59891/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 24, 50, 91, 18, 7, 48], ⟨347, true, (104917/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 52, 23, 92, 21, 15, 46], ⟨247, true, (89927/200000)⟩⟩]
def state68 : List Endpoint := [⟨247, true, (89927/200000)⟩, ⟨347, true, (104917/250000)⟩, ⟨237, true, (59891/500000)⟩, ⟨569, true, (205807/1000000)⟩, ⟨156, true, (258371/1000000)⟩, ⟨146, true, (200377/1000000)⟩, ⟨135, false, (701231/1000000)⟩, ⟨13, true, (414433/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [74, 53, 24, 93, 34, 28, 10], ⟨267, true, (9537/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [75, 54, 25, 94, 95, 41, 39], ⟨467, true, (14099/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 7, 13, 92, 46, 52], ⟨346, true, (107289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [76, 8, 14, 93, 76], ⟨146, false, (69319/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 34, 37, 4, 77], ⟨127, false, (7071/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [78, 35, 38, 5, 77, 41], ⟨279, false, (83653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [79, 36, 39, 6, 48, 76], ⟨137, false, (93751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [80, 37, 40, 7, 80], ⟨147, false, (24263/100000)⟩⟩]
def state69 : List Endpoint := [⟨147, false, (24263/100000)⟩, ⟨137, false, (93751/500000)⟩, ⟨279, false, (83653/500000)⟩, ⟨127, false, (7071/31250)⟩, ⟨146, false, (69319/250000)⟩, ⟨346, true, (107289/1000000)⟩, ⟨467, true, (14099/125000)⟩, ⟨267, true, (9537/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨147, false, (24263/100000)⟩, ⟨137, false, (93751/500000)⟩, ⟨279, false, (83653/500000)⟩, ⟨127, false, (7071/31250)⟩, ⟨146, false, (69319/250000)⟩, ⟨346, true, (107289/1000000)⟩, ⟨467, true, (14099/125000)⟩, ⟨267, true, (9537/40000)⟩, ⟨247, true, (89927/200000)⟩, ⟨347, true, (104917/250000)⟩, ⟨237, true, (59891/500000)⟩, ⟨569, true, (205807/1000000)⟩, ⟨156, true, (258371/1000000)⟩, ⟨135, false, (701231/1000000)⟩, ⟨13, true, (414433/1000000)⟩, ⟨248, true, (149321/1000000)⟩, ⟨259, true, (516569/1000000)⟩, ⟨247, false, (253893/500000)⟩, ⟨124, true, (790053/1000000)⟩, ⟨245, true, (168527/500000)⟩, ⟨15, true, (414433/1000000)⟩, ⟨14, true, (564259/1000000)⟩, ⟨29, true, (216991/1000000)⟩, ⟨24, true, (477129/1000000)⟩, ⟨12, true, (1947/12500)⟩, ⟨679, true, (67443/500000)⟩, ⟨257, true, (14607/62500)⟩, ⟨256, true, (72523/500000)⟩, ⟨47, true, (224313/1000000)⟩, ⟨147, true, (184479/1000000)⟩, ⟨37, true, (277403/1000000)⟩, ⟨127, true, (168121/1000000)⟩, ⟨149, true, (3237/25000)⟩, ⟨123, true, (77567/500000)⟩, ⟨234, true, (26199/200000)⟩, ⟨249, true, (786601/1000000)⟩, ⟨16, true, (216499/500000)⟩, ⟨479, true, (64037/250000)⟩, ⟨457, true, (32137/200000)⟩, ⟨148, false, (17661355549/25000000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨348, false, (292039587777/1000000000000)⟩, ⟨134, false, (209861013519/250000000000)⟩, ⟨345, false, (420297/1000000)⟩, ⟨249, false, (437243/500000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨14, false, (740949/1000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 22, 23, 24, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 39, 41, 43, 50, 52, 55, 59, 62, 63, 75, 76, 77, 78, 79, 80, 81, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [17, 6, 7, 58, 45, 3], ⟨126, false, (34571/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [18, 7, 8, 59, 45, 3], ⟨269, false, (550723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [19, 8, 9, 60, 35, 44, 3], ⟨136, false, (249561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,5, false⟩, [20, 9, 10, 61, 22, 41], ⟨456, true, (104297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [21, 10, 11, 62, 22, 33], ⟨146, true, (209277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [22, 11, 12, 63, 40, 42], ⟨469, true, (55409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [50, 43, 63, 14, 50], ⟨479, false, (331851/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,4, true⟩, [6, 58, 14, 38, 30, 53, 69], ⟨47, false, (7067/25000)⟩⟩]
def state70 : List Endpoint := [⟨47, false, (7067/25000)⟩, ⟨479, false, (331851/1000000)⟩, ⟨469, true, (55409/250000)⟩, ⟨146, true, (209277/1000000)⟩, ⟨456, true, (104297/1000000)⟩, ⟨136, false, (249561/500000)⟩, ⟨269, false, (550723/1000000)⟩, ⟨126, false, (34571/62500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [7, 59, 15, 39, 27, 62, 4], ⟨457, true, (524/3125)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [8, 60, 16, 40, 27, 4], ⟨147, true, (196441/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,6, false⟩, [9, 61, 17, 41, 68, 14], ⟨467, false, (26149/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [10, 62, 18, 42, 46, 43, 5], ⟨479, true, (267973/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [11, 63, 19, 43, 28, 64, 23], ⟨579, true, (99251/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 38, 70, 20, 37, 49, 73], ⟨17, true, (82893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 10, 70, 19, 28, 35, 34], ⟨16, true, (89517/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [57, 5, 70, 24, 56, 54], ⟨478, false, (53121/100000)⟩⟩]
def state71 : List Endpoint := [⟨478, false, (53121/100000)⟩, ⟨16, true, (89517/200000)⟩, ⟨17, true, (82893/500000)⟩, ⟨579, true, (99251/500000)⟩, ⟨479, true, (267973/1000000)⟩, ⟨467, false, (26149/200000)⟩, ⟨147, true, (196441/1000000)⟩, ⟨457, true, (524/3125)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [0, 65, 69, 22, 50, 26, 75], ⟨236, true, (5217/50000)⟩⟩, ⟨.polynomial 42, [23, 68], ⟨134, true, (356321/500000)⟩⟩, ⟨.polynomial 83, [76, 45, 14], ⟨245, true, (342343/1000000)⟩⟩, ⟨.polynomial 66, [64, 50, 9], ⟨247, false, (30989/62500)⟩⟩, ⟨.polynomial 93, [0, 78, 26], ⟨267, false, (18127/62500)⟩⟩, ⟨.polynomial 67, [29, 78, 9], ⟨249, true, (50663/62500)⟩⟩, ⟨.polynomial 76, [48, 79, 9], ⟨259, true, (262607/500000)⟩⟩, ⟨.polynomial 77, [54, 30, 74], ⟨126, true, (249773/500000)⟩⟩]
def state72 : List Endpoint := [⟨126, true, (249773/500000)⟩, ⟨259, true, (262607/500000)⟩, ⟨249, true, (50663/62500)⟩, ⟨267, false, (18127/62500)⟩, ⟨247, false, (30989/62500)⟩, ⟨245, true, (342343/1000000)⟩, ⟨134, true, (356321/500000)⟩, ⟨236, true, (5217/50000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨126, true, (249773/500000)⟩, ⟨259, true, (262607/500000)⟩, ⟨249, true, (50663/62500)⟩, ⟨267, false, (18127/62500)⟩, ⟨247, false, (30989/62500)⟩, ⟨245, true, (342343/1000000)⟩, ⟨134, true, (356321/500000)⟩, ⟨236, true, (5217/50000)⟩, ⟨16, true, (89517/200000)⟩, ⟨17, true, (82893/500000)⟩, ⟨467, false, (26149/200000)⟩, ⟨457, true, (524/3125)⟩, ⟨47, false, (7067/25000)⟩, ⟨479, false, (331851/1000000)⟩, ⟨456, true, (104297/1000000)⟩, ⟨136, false, (249561/500000)⟩, ⟨269, false, (550723/1000000)⟩, ⟨147, false, (24263/100000)⟩, ⟨146, false, (69319/250000)⟩, ⟨346, true, (107289/1000000)⟩, ⟨467, true, (14099/125000)⟩, ⟨247, true, (89927/200000)⟩, ⟨569, true, (205807/1000000)⟩, ⟨156, true, (258371/1000000)⟩, ⟨135, false, (701231/1000000)⟩, ⟨248, true, (149321/1000000)⟩, ⟨29, true, (216991/1000000)⟩, ⟨24, true, (477129/1000000)⟩, ⟨47, true, (224313/1000000)⟩, ⟨37, true, (277403/1000000)⟩, ⟨127, true, (168121/1000000)⟩, ⟨349, false, (158552300457/200000000000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨28, false, (215483429421/500000000000)⟩, ⟨24, false, (78571172493/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨145, true, (40138986481/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 16, 17, 20, 21, 22, 24, 28, 29, 30, 32, 35, 36, 37, 39, 46, 47, 52, 54, 55, 64, 69, 71, 72, 74, 75, 78, 79, 80, 81, 82, 83, 85, 86, 87] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 46, [19, 39, 14], ⟨345, true, (152293/500000)⟩⟩, ⟨.polynomial 84, [46, 26, 28, 43, 34], ⟨234, true, (8449/62500)⟩⟩, ⟨.polynomial 94, [47, 4, 28, 0, 36], ⟨239, true, (833/5000)⟩⟩, ⟨.polynomial 95, [47, 24, 31, 44, 13], ⟨24, true, (59923/125000)⟩⟩, ⟨.polynomial 85, [9, 24, 45, 15, 8], ⟨456, true, (6833/62500)⟩⟩, ⟨.polynomial 79, [49, 5, 13, 46, 23], ⟨26, true, (317673/1000000)⟩⟩, ⟨.polynomial 96, [13, 29, 6, 45, 21], ⟨256, true, (14709/100000)⟩⟩, ⟨.polynomial 89, [28, 43, 37, 27, 10], ⟨147, true, (104779/500000)⟩⟩]
def state73 : List Endpoint := [⟨147, true, (104779/500000)⟩, ⟨256, true, (14709/100000)⟩, ⟨26, true, (317673/1000000)⟩, ⟨456, true, (6833/62500)⟩, ⟨24, true, (59923/125000)⟩, ⟨239, true, (833/5000)⟩, ⟨234, true, (8449/62500)⟩, ⟨345, true, (152293/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 54, [29, 43, 48, 0, 21], ⟨127, true, (5773/31250)⟩⟩, ⟨.polynomial 97, [8, 18, 46, 38, 15, 52, 33], ⟨47, true, (230039/1000000)⟩⟩, ⟨.polynomial 98, [21, 4, 53, 51, 0, 3, 13], ⟨45, true, (66029/200000)⟩⟩, ⟨.polynomial 56, [23, 35, 0, 49, 54, 17, 22], ⟨13, false, (301899/500000)⟩⟩, ⟨.polynomial 91, [10, 34, 14, 51, 9, 7, 43], ⟨256, true, (153163/1000000)⟩⟩, ⟨.polynomial 99, [9, 49, 54, 22, 57, 4, 30], ⟨26, true, (159051/500000)⟩⟩, ⟨.polynomial 80, [1, 49, 36, 5, 15, 50, 30], ⟨157, true, (183593/1000000)⟩⟩, ⟨.polynomial 27, [1, 59, 56], ⟨24, true, (252051/500000)⟩⟩]
def state74 : List Endpoint := [⟨24, true, (252051/500000)⟩, ⟨157, true, (183593/1000000)⟩, ⟨26, true, (159051/500000)⟩, ⟨256, true, (153163/1000000)⟩, ⟨13, false, (301899/500000)⟩, ⟨45, true, (66029/200000)⟩, ⟨47, true, (230039/1000000)⟩, ⟨127, true, (5773/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨24, true, (252051/500000)⟩, ⟨157, true, (183593/1000000)⟩, ⟨256, true, (153163/1000000)⟩, ⟨13, false, (301899/500000)⟩, ⟨127, true, (5773/31250)⟩, ⟨147, true, (104779/500000)⟩, ⟨456, true, (6833/62500)⟩, ⟨17, true, (82893/500000)⟩, ⟨247, true, (89927/200000)⟩, ⟨124, false, (107548225061/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 3, 4, 7, 8, 11, 25, 37, 48, 57, 59] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 31, [10, 2, 6], ⟨245, true, (355491/1000000)⟩⟩, ⟨.polynomial 71, [9, 5, 6], ⟨124, true, (843929/1000000)⟩⟩, ⟨.polynomial 71, [11, 6, 7], ⟨247, false, (116523/250000)⟩⟩, ⟨.polynomial 38, [6], ⟨15, false, (301899/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [0, 5, 11, 15, 4, 3, 2], ⟨247, true, (475909/1000000)⟩⟩]
def state75 : List Endpoint := [⟨247, true, (475909/1000000)⟩, ⟨15, false, (301899/500000)⟩, ⟨247, false, (116523/250000)⟩, ⟨124, true, (843929/1000000)⟩, ⟨245, true, (355491/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  exact false_of_endpoints (index := areaIndex (2,4,7))
    (l := 0) (u := 2) (low := (475909/1000000)) (high := (116523/250000))
    hstate75 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmpm
