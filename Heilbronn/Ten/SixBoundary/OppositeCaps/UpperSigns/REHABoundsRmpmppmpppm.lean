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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmppmppp

/-! The scalar contradiction of the RE/HA route BoundsRmpmppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmpppm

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

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8507494890663/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21123502451/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-15187443877/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-278079571/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2774630559589/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((211410357327/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2719882466341/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-15771323867/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6894864718377/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-190099/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((671466825329/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-106655949577/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((952170162999/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14808610999/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨158, false, (51389514667/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨136, false, (17605265992961/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (340997/1000000)⟩, ⟨357, false, (33131449/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (10445387669/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (7430310343/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨25, false, (4212447953709/6275000000000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (113768585029129/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (2257717879/12600200000)⟩, ⟨36, true, (8507494890663/50200000000000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11947702343/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51389514667/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51389514667/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (17605265992961/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((17605265992961/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (340997/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((340997/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (10445387669/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((10445387669/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (7430310343/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((7430310343/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10342482121/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10342482121/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (4212447953709/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4212447953709/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (4139983128709/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((4139983128709/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (16091649/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((16091649/50200000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 3 4 5 false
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
    floor_seed hs (2,5,1) true (113768585029129/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-113768585029129/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,4,5) true (2257717879/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2257717879/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (8507494890663/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8507494890663/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (659003/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-659003/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11947702343/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmppp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11947702343/63001000000))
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
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 2 3 4 5 1
def clause : Clause := [[(-1,[345, 12]), (1,[145, 23]), (-1,[135, 24]), (1,[134, 25])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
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
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    signed_clause hs C57.terms (by
      have h := p.upper_area.1
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    signed_clause hs C69.terms (by
      have h := p.upper_area.2
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 46, 44], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [82, 72, 79, 77, 23], ⟨13, true, (129947/1000000)⟩⟩, ⟨.polynomial 2, [78, 74, 77, 76, 23], ⟨56, true, (111661/1000000)⟩⟩, ⟨.polynomial 3, [83, 56, 81, 60, 14], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [64, 55, 62, 57, 14], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [81, 49, 3, 51, 11], ⟨36, true, (223557/1000000)⟩⟩, ⟨.polynomial 6, [56, 50, 55, 52, 12], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [80, 66, 79, 67, 30], ⟨146, true, (68577/500000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (68577/500000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (223557/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨56, true, (111661/1000000)⟩, ⟨13, true, (129947/1000000)⟩, ⟨156, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 42, 74, 68, 25], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [56, 1, 53, 48, 16], ⟨156, true, (14791/100000)⟩⟩, ⟨.polynomial 10, [59, 41, 52, 49, 16], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [60, 39, 54, 3, 13], ⟨147, true, (68877/500000)⟩⟩, ⟨.polynomial 12, [59, 40, 55, 2, 14], ⟨157, true, (139537/1000000)⟩⟩, ⟨.polynomial 13, [68, 57, 67, 59, 12], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [6, 95, 58, 94, 7, 92, 21], ⟨26, true, (57673/500000)⟩⟩, ⟨.polynomial 15, [55, 94, 66, 91, 77, 85, 29], ⟨237, true, (79449/500000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (79449/500000)⟩, ⟨26, true, (57673/500000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (139537/1000000)⟩, ⟨147, true, (68877/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (14791/100000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 86, 44, 92, 59, 13, 32], ⟨367, true, (147909/1000000)⟩⟩, ⟨.polynomial 17, [78, 85, 56, 2, 73, 89, 28], ⟨56, true, (30631/200000)⟩⟩, ⟨.polynomial 18, [79, 82, 53, 95, 75, 88, 27], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 19, [95, 70, 64, 15, 89, 81, 28], ⟨37, true, (154103/1000000)⟩⟩, ⟨.polynomial 20, [93, 66, 88, 70, 92, 67, 40], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 21, [101, 8, 81, 91, 99, 58, 38], ⟨257, true, (74451/500000)⟩⟩, ⟨.polynomial 22, [80, 49, 73, 1, 79, 50, 30], ⟨479, true, (31287/200000)⟩⟩, ⟨.polynomial 23, [99, 51, 69, 90, 5, 66, 41], ⟨157, true, (571/4000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (571/4000)⟩, ⟨479, true, (31287/200000)⟩, ⟨257, true, (74451/500000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (154103/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30631/200000)⟩, ⟨367, true, (147909/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 76, 15, 57, 81, 52, 35], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 25, [75, 53, 64, 8, 72, 58, 32], ⟨567, true, (53791/500000)⟩⟩, ⟨.polynomial 26, [102, 51, 96, 67, 6, 56, 31], ⟨68, true, (399/3125)⟩⟩, ⟨.polynomial 27, [12, 99, 86], ⟨24, true, (150673/500000)⟩⟩, ⟨.polynomial 28, [9, 95, 16], ⟨14, true, (362413/1000000)⟩⟩, ⟨.polynomial 29, [10, 93, 6], ⟨49, true, (190547/500000)⟩⟩, ⟨.polynomial 30, [100, 97, 6], ⟨15, true, (263/800)⟩⟩, ⟨.polynomial 31, [17, 86, 77], ⟨235, true, (288863/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (288863/1000000)⟩, ⟨15, true, (263/800)⟩, ⟨49, true, (190547/500000)⟩, ⟨14, true, (362413/1000000)⟩, ⟨24, true, (150673/500000)⟩, ⟨68, true, (399/3125)⟩, ⟨567, true, (53791/500000)⟩, ⟨679, true, (47967/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 83, 72], ⟨239, true, (172449/500000)⟩⟩, ⟨.polynomial 33, [11, 84, 62], ⟨259, true, (167451/500000)⟩⟩, ⟨.polynomial 34, [29, 86, 62], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 35, [28, 18, 68], ⟨347, true, (353859/1000000)⟩⟩, ⟨.polynomial 36, [82, 19, 10], ⟨357, true, (348491/1000000)⟩⟩, ⟨.polynomial 37, [80, 20, 65], ⟨136, true, (333909/1000000)⟩⟩, ⟨.polynomial 38, [7], ⟨13, true, (263/800)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [62, 98, 111, 24, 117, 50], ⟨126, false, (616283/1000000)⟩⟩]
def state4 : List Endpoint := [⟨126, false, (616283/1000000)⟩, ⟨13, true, (263/800)⟩, ⟨136, true, (333909/1000000)⟩, ⟨357, true, (348491/1000000)⟩, ⟨347, true, (353859/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (167451/500000)⟩, ⟨239, true, (172449/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨126, false, (616283/1000000)⟩, ⟨13, true, (263/800)⟩, ⟨136, true, (333909/1000000)⟩, ⟨357, true, (348491/1000000)⟩, ⟨347, true, (353859/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (167451/500000)⟩, ⟨239, true, (172449/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (263/800)⟩, ⟨49, true, (190547/500000)⟩, ⟨14, true, (362413/1000000)⟩, ⟨24, true, (150673/500000)⟩, ⟨68, true, (399/3125)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (571/4000)⟩, ⟨37, true, (154103/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30631/200000)⟩, ⟨367, true, (147909/1000000)⟩, ⟨237, true, (79449/500000)⟩, ⟨26, true, (57673/500000)⟩, ⟨147, true, (68877/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (223557/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨158, false, (51389514667/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨136, false, (17605265992961/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (340997/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (113768585029129/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2257717879/12600200000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 21, 22, 23, 24, 25, 28, 29, 31, 33, 34, 36, 40, 41, 42, 43, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 112, 114, 116, 117, 118, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [46, 71, 81, 21, 27, 35], ⟨269, false, (614839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [47, 72, 82, 22, 12, 73], ⟨146, true, (9307/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [48, 73, 83, 23, 12, 72], ⟨469, true, (75773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [49, 74, 84, 24, 82, 9, 57], ⟨569, true, (153317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 29, 85, 30, 13, 67, 62], ⟨156, true, (108193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 30, 86, 31, 85, 8, 61], ⟨567, true, (121947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [50, 68, 24, 32, 49, 47], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 29, 85, 24, 86, 61, 59], ⟨579, true, (127027/1000000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (127027/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (121947/1000000)⟩, ⟨156, true, (108193/500000)⟩, ⟨569, true, (153317/1000000)⟩, ⟨469, true, (75773/500000)⟩, ⟨146, true, (9307/62500)⟩, ⟨269, false, (614839/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 23, 86, 88, 20, 81, 80], ⟨247, true, (342311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 24, 87, 89, 30, 77, 14], ⟨267, true, (25097/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 61, 23, 28, 96, 18, 84], ⟨236, true, (121531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 3, 86, 91, 92, 68, 8], ⟨467, true, (101249/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [5, 62, 88, 90, 22, 35, 9], ⟨479, true, (161303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 75, 81, 2, 97, 29, 93], ⟨67, true, (50273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [51, 73, 81, 34, 99, 15, 91], ⟨17, true, (30529/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [50, 2, 82, 6, 87, 39], ⟨127, true, (111597/1000000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (111597/1000000)⟩, ⟨17, true, (30529/250000)⟩, ⟨67, true, (50273/500000)⟩, ⟨479, true, (161303/1000000)⟩, ⟨467, true, (101249/1000000)⟩, ⟨236, true, (121531/1000000)⟩, ⟨267, true, (25097/200000)⟩, ⟨247, true, (342311/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 66, 6, 0, 89, 74, 73], ⟨457, true, (127279/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 67, 7, 1, 87, 40, 14], ⟨479, true, (103811/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 68, 8, 2, 24, 70, 14], ⟨579, true, (70213/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [53, 17, 21, 44, 105, 31, 104], ⟨26, true, (172371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [54, 42, 81, 24, 86, 53], ⟨357, false, (158159/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [55, 43, 82, 25, 53, 76, 49], ⟨578, false, (10073/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 17, 24, 84, 105, 23], ⟨36, true, (57187/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 17, 42, 85, 87, 78, 76], ⟨468, true, (60171/500000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (60171/500000)⟩, ⟨36, true, (57187/200000)⟩, ⟨578, false, (10073/15625)⟩, ⟨357, false, (158159/250000)⟩, ⟨26, true, (172371/1000000)⟩, ⟨579, true, (70213/500000)⟩, ⟨479, true, (103811/500000)⟩, ⟨457, true, (127279/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨468, true, (60171/500000)⟩, ⟨36, true, (57187/200000)⟩, ⟨578, false, (10073/15625)⟩, ⟨26, true, (172371/1000000)⟩, ⟨579, true, (70213/500000)⟩, ⟨479, true, (103811/500000)⟩, ⟨457, true, (127279/1000000)⟩, ⟨17, true, (30529/250000)⟩, ⟨67, true, (50273/500000)⟩, ⟨467, true, (101249/1000000)⟩, ⟨267, true, (25097/200000)⟩, ⟨247, true, (342311/1000000)⟩, ⟨567, true, (121947/1000000)⟩, ⟨156, true, (108193/500000)⟩, ⟨146, true, (9307/62500)⟩, ⟨269, false, (614839/1000000)⟩, ⟨126, false, (616283/1000000)⟩, ⟨13, true, (263/800)⟩, ⟨136, true, (333909/1000000)⟩, ⟨239, true, (172449/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30631/200000)⟩, ⟨367, true, (147909/1000000)⟩, ⟨237, true, (79449/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨148, false, (189/251)⟩, ⟨136, false, (17605265992961/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (113768585029129/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2257717879/12600200000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 14, 15, 18, 19, 22, 23, 24, 25, 26, 31, 32, 38, 41, 42, 43, 44, 47, 48, 53, 54, 55, 57, 58, 59, 60, 61, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 97, 98, 101, 104, 105, 106, 107, 109, 110] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [29, 45, 24, 54, 57, 14], ⟨147, true, (139703/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 44, 47, 13, 21, 26, 65], ⟨236, true, (130761/1000000)⟩⟩, ⟨.polynomial 39, [11, 47], ⟨124, true, (701099/1000000)⟩⟩, ⟨.polynomial 40, [12, 24], ⟨249, true, (704033/1000000)⟩⟩, ⟨.polynomial 41, [13, 49], ⟨134, true, (701099/1000000)⟩⟩, ⟨.polynomial 42, [17, 50], ⟨135, true, (721797/1000000)⟩⟩, ⟨.polynomial 43, [9, 73, 68], ⟨24, true, (358371/1000000)⟩⟩, ⟨.polynomial 44, [29, 14, 6], ⟨14, true, (196739/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (196739/500000)⟩, ⟨24, true, (358371/1000000)⟩, ⟨135, true, (721797/1000000)⟩, ⟨134, true, (701099/1000000)⟩, ⟨249, true, (704033/1000000)⟩, ⟨124, true, (701099/1000000)⟩, ⟨236, true, (130761/1000000)⟩, ⟨147, true, (139703/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [15, 16, 53], ⟨16, true, (157831/500000)⟩⟩, ⟨.polynomial 46, [7, 69, 64], ⟨235, true, (316761/1000000)⟩⟩, ⟨.polynomial 47, [19, 10, 53], ⟨478, true, (314591/1000000)⟩⟩, ⟨.polynomial 48, [4, 72, 81, 74, 45], ⟨25, true, (214927/1000000)⟩⟩, ⟨.polynomial 4, [9, 71, 23, 39, 45], ⟨127, true, (2247/20000)⟩⟩, ⟨.polynomial 49, [84, 7, 30, 3, 52], ⟨123, true, (97697/500000)⟩⟩, ⟨.polynomial 50, [4, 32, 0, 69, 45], ⟨236, true, (28281/200000)⟩⟩, ⟨.polynomial 6, [73, 33, 10, 70, 46], ⟨346, true, (759/6250)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (759/6250)⟩, ⟨236, true, (28281/200000)⟩, ⟨123, true, (97697/500000)⟩, ⟨127, true, (2247/20000)⟩, ⟨25, true, (214927/1000000)⟩, ⟨478, true, (314591/1000000)⟩, ⟨235, true, (316761/1000000)⟩, ⟨16, true, (157831/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [8, 78, 83, 13, 57], ⟨146, true, (38573/250000)⟩⟩, ⟨.polynomial 8, [87, 43, 82, 14, 55], ⟨129, true, (100541/1000000)⟩⟩, ⟨.polynomial 10, [13, 65, 71, 69, 49], ⟨149, true, (113703/1000000)⟩⟩, ⟨.polynomial 12, [13, 64, 73, 32, 48], ⟨157, true, (155493/1000000)⟩⟩, ⟨.polynomial 15, [72, 8, 79, 89, 39, 86, 56], ⟨237, true, (85873/500000)⟩⟩, ⟨.polynomial 16, [39, 87, 66, 90, 75, 44, 58], ⟨367, true, (161493/1000000)⟩⟩, ⟨.polynomial 51, [5, 81, 67, 18, 31, 4, 37], ⟨147, true, (73193/500000)⟩⟩, ⟨.polynomial 20, [15, 78, 14, 81, 90, 17, 62], ⟨146, true, (32563/200000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (32563/200000)⟩, ⟨147, true, (73193/500000)⟩, ⟨367, true, (161493/1000000)⟩, ⟨237, true, (85873/500000)⟩, ⟨157, true, (155493/1000000)⟩, ⟨149, true, (113703/1000000)⟩, ⟨129, true, (100541/1000000)⟩, ⟨146, true, (38573/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [17, 42, 86, 41, 91, 10, 56], ⟨26, true, (192139/1000000)⟩⟩, ⟨.polynomial 53, [93, 43, 75, 42, 92, 19, 57], ⟨56, true, (11233/62500)⟩⟩, ⟨.polynomial 54, [94, 80, 32, 43, 92, 21, 57], ⟨47, true, (7057/50000)⟩⟩, ⟨.polynomial 21, [20, 7, 24, 93, 97, 33, 65], ⟨257, true, (35263/200000)⟩⟩, ⟨.polynomial 24, [9, 38, 10, 37, 24, 73, 62], ⟨679, true, (102593/1000000)⟩⟩, ⟨.polynomial 55, [22, 73, 21, 88, 99, 34, 63], ⟨79, true, (25451/250000)⟩⟩, ⟨.polynomial 27, [5, 97, 92], ⟨24, true, (378139/1000000)⟩⟩, ⟨.polynomial 29, [4, 1, 36], ⟨49, true, (225283/500000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (225283/500000)⟩, ⟨24, true, (378139/1000000)⟩, ⟨79, true, (25451/250000)⟩, ⟨679, true, (102593/1000000)⟩, ⟨257, true, (35263/200000)⟩, ⟨47, true, (7057/50000)⟩, ⟨56, true, (11233/62500)⟩, ⟨26, true, (192139/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨49, true, (225283/500000)⟩, ⟨24, true, (378139/1000000)⟩, ⟨79, true, (25451/250000)⟩, ⟨679, true, (102593/1000000)⟩, ⟨257, true, (35263/200000)⟩, ⟨47, true, (7057/50000)⟩, ⟨56, true, (11233/62500)⟩, ⟨26, true, (192139/1000000)⟩, ⟨146, true, (32563/200000)⟩, ⟨147, true, (73193/500000)⟩, ⟨367, true, (161493/1000000)⟩, ⟨237, true, (85873/500000)⟩, ⟨157, true, (155493/1000000)⟩, ⟨149, true, (113703/1000000)⟩, ⟨129, true, (100541/1000000)⟩, ⟨346, true, (759/6250)⟩, ⟨236, true, (28281/200000)⟩, ⟨123, true, (97697/500000)⟩, ⟨127, true, (2247/20000)⟩, ⟨478, true, (314591/1000000)⟩, ⟨135, true, (721797/1000000)⟩, ⟨134, true, (701099/1000000)⟩, ⟨249, true, (704033/1000000)⟩, ⟨124, true, (701099/1000000)⟩, ⟨36, true, (57187/200000)⟩, ⟨579, true, (70213/500000)⟩, ⟨479, true, (103811/500000)⟩, ⟨457, true, (127279/1000000)⟩, ⟨17, true, (30529/250000)⟩, ⟨467, true, (101249/1000000)⟩, ⟨267, true, (25097/200000)⟩, ⟨567, true, (121947/1000000)⟩, ⟨126, false, (616283/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 26, 27, 28, 29, 33, 36, 37, 38, 39, 41, 42, 44, 48, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 97, 98, 99, 101, 102, 103] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [66, 28, 12], ⟨15, true, (370609/1000000)⟩⟩, ⟨.polynomial 56, [67, 3, 26], ⟨59, true, (33523/100000)⟩⟩, ⟨.polynomial 31, [18, 64, 60], ⟨235, true, (65481/200000)⟩⟩, ⟨.polynomial 32, [14, 64, 58], ⟨239, true, (178873/500000)⟩⟩, ⟨.polynomial 33, [8, 65, 29], ⟨259, true, (409741/1000000)⟩⟩, ⟨.polynomial 34, [23, 35, 54], ⟨126, true, (66167/200000)⟩⟩, ⟨.polynomial 35, [21, 16, 35], ⟨347, true, (192091/500000)⟩⟩, ⟨.polynomial 36, [65, 17, 38], ⟨357, true, (9411/25000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (9411/25000)⟩, ⟨347, true, (192091/500000)⟩, ⟨126, true, (66167/200000)⟩, ⟨259, true, (409741/1000000)⟩, ⟨239, true, (178873/500000)⟩, ⟨235, true, (65481/200000)⟩, ⟨59, true, (33523/100000)⟩, ⟨15, true, (370609/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [65, 18, 57], ⟨136, true, (347493/1000000)⟩⟩, ⟨.polynomial 38, [8], ⟨13, true, (370609/1000000)⟩⟩, ⟨.polynomial 57, [31], ⟨145, false, (298901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 74, 78, 18, 1, 28, 47], ⟨136, false, (68701/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [57, 75, 79, 19, 12, 34], ⟨469, true, (162753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [58, 76, 80, 20, 11, 8, 64], ⟨569, true, (10737/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [58, 29, 81, 38, 13, 34, 68], ⟨156, true, (56963/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 30, 82, 39, 81, 7, 42], ⟨567, true, (27411/200000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (27411/200000)⟩, ⟨156, true, (56963/250000)⟩, ⟨569, true, (10737/62500)⟩, ⟨469, true, (162753/1000000)⟩, ⟨136, false, (68701/125000)⟩, ⟨145, false, (298901/1000000)⟩, ⟨13, true, (370609/1000000)⟩, ⟨136, true, (347493/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 28, 44, 82, 17, 80, 39], ⟨247, true, (72367/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 29, 45, 83, 24, 79, 11], ⟨267, true, (14987/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 30, 46, 84, 85, 71, 26], ⟨467, true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [58, 74, 80, 30, 88, 9, 84], ⟨17, true, (63643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [58, 28, 14, 83, 57, 34], ⟨269, false, (152503/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [58, 47, 82, 4, 44, 35], ⟨127, true, (23179/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 71, 4, 0, 86, 76, 75], ⟨457, true, (64243/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [55, 72, 5, 1, 45, 36, 10], ⟨479, true, (21201/100000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (21201/100000)⟩, ⟨457, true, (64243/500000)⟩, ⟨127, true, (23179/200000)⟩, ⟨269, false, (152503/250000)⟩, ⟨17, true, (63643/500000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨267, true, (14987/100000)⟩, ⟨247, true, (72367/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [56, 73, 6, 2, 19, 74, 10], ⟨579, true, (77807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 33, 16, 40, 95, 26, 94], ⟨26, true, (41209/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [62, 35, 83, 19, 86, 61], ⟨357, false, (156001/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 12, 18, 85, 95, 17], ⟨36, true, (30059/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [63, 13, 19, 86, 25, 45], ⟨236, true, (75267/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 13, 39, 87, 88, 81, 48], ⟨468, true, (5041/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 79, 40, 87, 50, 15], ⟨157, true, (160691/1000000)⟩⟩, ⟨.polynomial 39, [12, 80], ⟨124, true, (702687/1000000)⟩⟩]
def state15 : List Endpoint := [⟨124, true, (702687/1000000)⟩, ⟨157, true, (160691/1000000)⟩, ⟨468, true, (5041/40000)⟩, ⟨236, true, (75267/500000)⟩, ⟨36, true, (30059/100000)⟩, ⟨357, false, (156001/250000)⟩, ⟨26, true, (41209/200000)⟩, ⟨579, true, (77807/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨124, true, (702687/1000000)⟩, ⟨157, true, (160691/1000000)⟩, ⟨468, true, (5041/40000)⟩, ⟨236, true, (75267/500000)⟩, ⟨36, true, (30059/100000)⟩, ⟨26, true, (41209/200000)⟩, ⟨579, true, (77807/500000)⟩, ⟨479, true, (21201/100000)⟩, ⟨457, true, (64243/500000)⟩, ⟨269, false, (152503/250000)⟩, ⟨17, true, (63643/500000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨267, true, (14987/100000)⟩, ⟨247, true, (72367/200000)⟩, ⟨567, true, (27411/200000)⟩, ⟨156, true, (56963/250000)⟩, ⟨136, false, (68701/125000)⟩, ⟨145, false, (298901/1000000)⟩, ⟨13, true, (370609/1000000)⟩, ⟨136, true, (347493/1000000)⟩, ⟨239, true, (178873/500000)⟩, ⟨679, true, (102593/1000000)⟩, ⟨47, true, (7057/50000)⟩, ⟨56, true, (11233/62500)⟩, ⟨146, true, (32563/200000)⟩, ⟨147, true, (73193/500000)⟩, ⟨149, true, (113703/1000000)⟩, ⟨129, true, (100541/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 28, 35, 37, 38, 40, 41, 45, 46, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [11, 21], ⟨249, true, (17807/25000)⟩⟩, ⟨.polynomial 41, [12, 44], ⟨134, true, (702687/1000000)⟩⟩, ⟨.polynomial 42, [16, 45], ⟨135, true, (147381/200000)⟩⟩, ⟨.polynomial 43, [8, 64, 60], ⟨24, true, (78409/200000)⟩⟩, ⟨.polynomial 44, [26, 14, 29], ⟨14, true, (103703/250000)⟩⟩, ⟨.polynomial 58, [65, 15, 6], ⟨15, true, (380977/1000000)⟩⟩, ⟨.polynomial 46, [9, 62, 58], ⟨235, true, (168267/500000)⟩⟩, ⟨.polynomial 47, [18, 9, 48], ⟨478, true, (160931/500000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (160931/500000)⟩, ⟨235, true, (168267/500000)⟩, ⟨15, true, (380977/1000000)⟩, ⟨14, true, (103703/250000)⟩, ⟨24, true, (78409/200000)⟩, ⟨135, true, (147381/200000)⟩, ⟨134, true, (702687/1000000)⟩, ⟨249, true, (17807/25000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [8, 63, 21, 35, 40], ⟨127, true, (116063/1000000)⟩⟩, ⟨.polynomial 49, [73, 6, 27, 2, 46], ⟨123, true, (110243/500000)⟩⟩, ⟨.polynomial 50, [3, 29, 0, 62, 40], ⟨236, true, (9801/62500)⟩⟩, ⟨.polynomial 6, [65, 30, 9, 63, 41], ⟨346, true, (123523/1000000)⟩⟩, ⟨.polynomial 59, [8, 60, 7, 70, 45], ⟨45, true, (187283/1000000)⟩⟩, ⟨.polynomial 8, [76, 39, 72, 13, 49], ⟨129, true, (10083/100000)⟩⟩, ⟨.polynomial 10, [12, 58, 64, 62, 44], ⟨149, true, (113871/1000000)⟩⟩, ⟨.polynomial 12, [12, 58, 66, 30, 31], ⟨157, true, (163247/1000000)⟩⟩]
def state17 : List Endpoint := [⟨157, true, (163247/1000000)⟩, ⟨149, true, (113871/1000000)⟩, ⟨129, true, (10083/100000)⟩, ⟨45, true, (187283/1000000)⟩, ⟨346, true, (123523/1000000)⟩, ⟨236, true, (9801/62500)⟩, ⟨123, true, (110243/500000)⟩, ⟨127, true, (116063/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 60, [70, 79, 13, 12, 33, 56, 47], ⟨25, true, (233399/1000000)⟩⟩, ⟨.polynomial 15, [66, 0, 72, 79, 37, 77, 51], ⟨237, true, (1101/6250)⟩⟩, ⟨.polynomial 16, [37, 78, 61, 80, 69, 41, 53], ⟨367, true, (10447/62500)⟩⟩, ⟨.polynomial 51, [43, 74, 62, 18, 30, 5, 28], ⟨147, true, (150411/1000000)⟩⟩, ⟨.polynomial 52, [16, 39, 77, 38, 81, 10, 51], ⟨26, true, (218147/1000000)⟩⟩, ⟨.polynomial 53, [8, 40, 68, 39, 82, 18, 52], ⟨56, true, (95881/500000)⟩⟩, ⟨.polynomial 54, [9, 73, 30, 40, 82, 20, 52], ⟨47, true, (148757/1000000)⟩⟩, ⟨.polynomial 61, [1, 74, 37, 41, 83, 42, 53], ⟨67, true, (3599/31250)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (3599/31250)⟩, ⟨47, true, (148757/1000000)⟩, ⟨56, true, (95881/500000)⟩, ⟨26, true, (218147/1000000)⟩, ⟨147, true, (150411/1000000)⟩, ⟨367, true, (10447/62500)⟩, ⟨237, true, (1101/6250)⟩, ⟨25, true, (233399/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 62, [21, 85, 18, 12, 42, 71, 61], ⟨146, true, (85601/500000)⟩⟩, ⟨.polynomial 21, [21, 9, 25, 85, 88, 33, 61], ⟨257, true, (187651/1000000)⟩⟩, ⟨.polynomial 24, [11, 38, 12, 37, 25, 69, 59], ⟨679, true, (26719/250000)⟩⟩, ⟨.polynomial 55, [23, 69, 22, 82, 90, 34, 60], ⟨79, true, (54053/500000)⟩⟩, ⟨.polynomial 27, [7, 89, 85], ⟨24, true, (404147/1000000)⟩⟩, ⟨.polynomial 30, [89, 39, 13], ⟨15, true, (383533/1000000)⟩⟩, ⟨.polynomial 56, [90, 2, 36], ⟨59, true, (4459/12500)⟩⟩, ⟨.polynomial 63, [41, 7, 74], ⟨16, true, (167727/500000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (167727/500000)⟩, ⟨59, true, (4459/12500)⟩, ⟨15, true, (383533/1000000)⟩, ⟨24, true, (404147/1000000)⟩, ⟨79, true, (54053/500000)⟩, ⟨679, true, (26719/250000)⟩, ⟨257, true, (187651/1000000)⟩, ⟨146, true, (85601/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [21, 88, 84], ⟨235, true, (10713/31250)⟩⟩, ⟨.polynomial 32, [15, 88, 82], ⟨239, true, (4527/12500)⟩⟩, ⟨.polynomial 64, [67, 91, 9], ⟨126, false, (612293/1000000)⟩⟩, ⟨.polynomial 33, [9, 90, 41], ⟨259, true, (87253/200000)⟩⟩, ⟨.polynomial 34, [27, 48, 79], ⟨126, true, (358933/1000000)⟩⟩, ⟨.polynomial 35, [25, 18, 48], ⟨347, true, (49189/125000)⟩⟩, ⟨.polynomial 36, [90, 19, 52], ⟨357, true, (397207/1000000)⟩⟩, ⟨.polynomial 37, [90, 20, 82], ⟨136, true, (5518/15625)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (5518/15625)⟩, ⟨357, true, (397207/1000000)⟩, ⟨347, true, (49189/125000)⟩, ⟨126, true, (358933/1000000)⟩, ⟨259, true, (87253/200000)⟩, ⟨126, false, (612293/1000000)⟩, ⟨239, true, (4527/12500)⟩, ⟨235, true, (10713/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨136, true, (5518/15625)⟩, ⟨357, true, (397207/1000000)⟩, ⟨347, true, (49189/125000)⟩, ⟨126, true, (358933/1000000)⟩, ⟨259, true, (87253/200000)⟩, ⟨126, false, (612293/1000000)⟩, ⟨239, true, (4527/12500)⟩, ⟨235, true, (10713/31250)⟩, ⟨16, true, (167727/500000)⟩, ⟨59, true, (4459/12500)⟩, ⟨15, true, (383533/1000000)⟩, ⟨24, true, (404147/1000000)⟩, ⟨679, true, (26719/250000)⟩, ⟨257, true, (187651/1000000)⟩, ⟨146, true, (85601/500000)⟩, ⟨47, true, (148757/1000000)⟩, ⟨56, true, (95881/500000)⟩, ⟨26, true, (218147/1000000)⟩, ⟨147, true, (150411/1000000)⟩, ⟨367, true, (10447/62500)⟩, ⟨157, true, (163247/1000000)⟩, ⟨149, true, (113871/1000000)⟩, ⟨129, true, (10083/100000)⟩, ⟨346, true, (123523/1000000)⟩, ⟨123, true, (110243/500000)⟩, ⟨478, true, (160931/500000)⟩, ⟨135, true, (147381/200000)⟩, ⟨124, true, (702687/1000000)⟩, ⟨36, true, (30059/100000)⟩, ⟨479, true, (21201/100000)⟩, ⟨457, true, (64243/500000)⟩, ⟨17, true, (63643/500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 28, 30, 32, 37, 40, 44, 47, 48, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [10], ⟨13, true, (383533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [44, 62, 66, 18, 0, 25, 36], ⟨136, false, (544249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [45, 63, 67, 19, 11, 6, 51], ⟨569, true, (178561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [45, 26, 68, 31, 13, 29, 55], ⟨156, true, (46427/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 27, 69, 32, 68, 5, 34], ⟨567, true, (70231/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [44, 25, 36, 69, 16, 67, 32], ⟨247, true, (369657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 26, 37, 70, 23, 66, 9], ⟨267, true, (161427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 27, 38, 71, 72, 58, 21], ⟨467, true, (104019/1000000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (104019/1000000)⟩, ⟨267, true, (161427/1000000)⟩, ⟨247, true, (369657/1000000)⟩, ⟨567, true, (70231/500000)⟩, ⟨156, true, (46427/200000)⟩, ⟨569, true, (178561/1000000)⟩, ⟨136, false, (544249/1000000)⟩, ⟨13, true, (383533/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [45, 22, 11, 69, 44, 30], ⟨269, false, (300797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [45, 38, 68, 3, 36, 31], ⟨127, true, (58541/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 57, 3, 0, 72, 62, 61], ⟨457, true, (129293/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 58, 4, 1, 15, 59, 8], ⟨579, true, (80749/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 24, 71, 5, 79, 20, 75], ⟨17, true, (1631/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [48, 27, 13, 36, 81, 24, 80], ⟨26, true, (43673/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [49, 32, 69, 16, 72, 48], ⟨357, false, (619979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [49, 11, 15, 71, 81, 14], ⟨36, true, (38277/125000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (38277/125000)⟩, ⟨357, false, (619979/1000000)⟩, ⟨26, true, (43673/200000)⟩, ⟨17, true, (1631/12500)⟩, ⟨579, true, (80749/500000)⟩, ⟨457, true, (129293/1000000)⟩, ⟨127, true, (58541/500000)⟩, ⟨269, false, (300797/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [50, 12, 16, 72, 23, 40], ⟨236, true, (2019/12500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 12, 36, 73, 74, 67, 42], ⟨468, true, (12733/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 13, 37, 74, 72, 66, 64], ⟨169, true, (6757/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 66, 38, 74, 45, 15], ⟨157, true, (165587/1000000)⟩⟩, ⟨.polynomial 39, [12, 67], ⟨124, true, (703869/1000000)⟩⟩, ⟨.polynomial 40, [13, 33], ⟨249, true, (143549/200000)⟩⟩, ⟨.polynomial 41, [14, 69], ⟨134, true, (703869/1000000)⟩⟩, ⟨.polynomial 42, [18, 70], ⟨135, true, (92539/125000)⟩⟩]
def state23 : List Endpoint := [⟨135, true, (92539/125000)⟩, ⟨134, true, (703869/1000000)⟩, ⟨249, true, (143549/200000)⟩, ⟨124, true, (703869/1000000)⟩, ⟨157, true, (165587/1000000)⟩, ⟨169, true, (6757/50000)⟩, ⟨468, true, (12733/100000)⟩, ⟨236, true, (2019/12500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [10, 89, 85], ⟨24, true, (80873/200000)⟩⟩, ⟨.polynomial 44, [40, 12, 43], ⟨14, true, (26853/62500)⟩⟩, ⟨.polynomial 58, [90, 13, 6], ⟨15, true, (389067/1000000)⟩⟩, ⟨.polynomial 46, [10, 87, 83], ⟨235, true, (1086/3125)⟩⟩, ⟨.polynomial 65, [41, 18, 8], ⟨125, true, (5879/12500)⟩⟩, ⟨.polynomial 47, [21, 11, 74], ⟨478, true, (324349/1000000)⟩⟩, ⟨.polynomial 48, [5, 1, 97, 92, 67], ⟨25, true, (123291/500000)⟩⟩, ⟨.polynomial 4, [10, 90, 25, 53, 67], ⟨127, true, (14651/125000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (14651/125000)⟩, ⟨25, true, (123291/500000)⟩, ⟨478, true, (324349/1000000)⟩, ⟨125, true, (5879/12500)⟩, ⟨235, true, (1086/3125)⟩, ⟨15, true, (389067/1000000)⟩, ⟨14, true, (26853/62500)⟩, ⟨24, true, (80873/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨127, true, (14651/125000)⟩, ⟨25, true, (123291/500000)⟩, ⟨478, true, (324349/1000000)⟩, ⟨235, true, (1086/3125)⟩, ⟨15, true, (389067/1000000)⟩, ⟨14, true, (26853/62500)⟩, ⟨24, true, (80873/200000)⟩, ⟨135, true, (92539/125000)⟩, ⟨134, true, (703869/1000000)⟩, ⟨249, true, (143549/200000)⟩, ⟨124, true, (703869/1000000)⟩, ⟨169, true, (6757/50000)⟩, ⟨36, true, (38277/125000)⟩, ⟨17, true, (1631/12500)⟩, ⟨579, true, (80749/500000)⟩, ⟨457, true, (129293/1000000)⟩, ⟨269, false, (300797/500000)⟩, ⟨467, true, (104019/1000000)⟩, ⟨267, true, (161427/1000000)⟩, ⟨247, true, (369657/1000000)⟩, ⟨567, true, (70231/500000)⟩, ⟨156, true, (46427/200000)⟩, ⟨136, false, (544249/1000000)⟩, ⟨13, true, (383533/1000000)⟩, ⟨136, true, (5518/15625)⟩, ⟨126, false, (612293/1000000)⟩, ⟨239, true, (4527/12500)⟩, ⟨146, true, (85601/500000)⟩, ⟨56, true, (95881/500000)⟩, ⟨149, true, (113871/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 37, 38, 46, 48, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [66, 7, 23, 3, 39], ⟨123, true, (28827/125000)⟩⟩, ⟨.polynomial 50, [4, 25, 0, 55, 33], ⟨236, true, (16449/100000)⟩⟩, ⟨.polynomial 6, [58, 26, 10, 56, 34], ⟨346, true, (62223/500000)⟩⟩, ⟨.polynomial 59, [9, 53, 8, 63, 38], ⟨45, true, (193741/1000000)⟩⟩, ⟨.polynomial 8, [69, 33, 65, 14, 42], ⟨129, true, (100997/1000000)⟩⟩, ⟨.polynomial 10, [13, 51, 57, 55, 37], ⟨149, true, (113997/1000000)⟩⟩, ⟨.polynomial 12, [13, 51, 59, 27, 28], ⟨157, true, (166169/1000000)⟩⟩, ⟨.polynomial 15, [58, 8, 64, 71, 33, 69, 43], ⟨237, true, (178639/1000000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (178639/1000000)⟩, ⟨157, true, (166169/1000000)⟩, ⟨149, true, (113997/1000000)⟩, ⟨129, true, (100997/1000000)⟩, ⟨45, true, (193741/1000000)⟩, ⟨346, true, (62223/500000)⟩, ⟨236, true, (16449/100000)⟩, ⟨123, true, (28827/125000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 16, [32, 70, 53, 72, 61, 36, 45], ⟨367, true, (33929/200000)⟩⟩, ⟨.polynomial 51, [36, 66, 54, 18, 26, 4, 25], ⟨147, true, (38721/250000)⟩⟩, ⟨.polynomial 52, [16, 34, 69, 33, 73, 9, 43], ⟨26, true, (28511/125000)⟩⟩, ⟨.polynomial 53, [7, 35, 60, 34, 74, 18, 44], ⟨56, true, (98653/500000)⟩⟩, ⟨.polynomial 54, [8, 65, 27, 35, 74, 20, 44], ⟨47, true, (18977/125000)⟩⟩, ⟨.polynomial 61, [1, 66, 33, 36, 75, 37, 45], ⟨67, true, (29967/250000)⟩⟩, ⟨.polynomial 62, [21, 77, 18, 11, 37, 63, 53], ⟨146, true, (34897/200000)⟩⟩, ⟨.polynomial 21, [21, 8, 25, 77, 80, 30, 53], ⟨257, true, (192137/1000000)⟩⟩]
def state26 : List Endpoint := [⟨257, true, (192137/1000000)⟩, ⟨146, true, (34897/200000)⟩, ⟨67, true, (29967/250000)⟩, ⟨47, true, (18977/125000)⟩, ⟨56, true, (98653/500000)⟩, ⟨26, true, (28511/125000)⟩, ⟨147, true, (38721/250000)⟩, ⟨367, true, (33929/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 22, [35, 27, 73, 1, 25, 61, 41], ⟨479, true, (108553/500000)⟩⟩, ⟨.polynomial 24, [11, 35, 12, 34, 26, 62, 52], ⟨679, true, (109137/1000000)⟩⟩, ⟨.polynomial 55, [24, 62, 23, 75, 83, 1, 53], ⟨79, true, (13941/125000)⟩⟩, ⟨.polynomial 27, [8, 82, 78], ⟨24, true, (51761/125000)⟩⟩, ⟨.polynomial 30, [82, 33, 13], ⟨15, true, (389649/1000000)⟩⟩, ⟨.polynomial 56, [83, 2, 35], ⟨59, true, (183013/500000)⟩⟩, ⟨.polynomial 63, [35, 8, 67], ⟨16, true, (85837/250000)⟩⟩, ⟨.polynomial 31, [21, 81, 77], ⟨235, true, (35049/100000)⟩⟩]
def state27 : List Endpoint := [⟨235, true, (35049/100000)⟩, ⟨16, true, (85837/250000)⟩, ⟨59, true, (183013/500000)⟩, ⟨15, true, (389649/1000000)⟩, ⟨24, true, (51761/125000)⟩, ⟨79, true, (13941/125000)⟩, ⟨679, true, (109137/1000000)⟩, ⟨479, true, (108553/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [16, 81, 75], ⟨239, true, (364639/1000000)⟩⟩, ⟨.polynomial 64, [60, 84, 10], ⟨126, false, (60901/100000)⟩⟩, ⟨.polynomial 33, [10, 83, 40], ⟨259, true, (89327/200000)⟩⟩, ⟨.polynomial 34, [27, 45, 72], ⟨126, true, (74327/200000)⟩⟩, ⟨.polynomial 66, [61, 81, 18], ⟨347, false, (628611/1000000)⟩⟩, ⟨.polynomial 35, [26, 20, 46], ⟨347, true, (39811/100000)⟩⟩, ⟨.polynomial 36, [84, 21, 50], ⟨357, true, (403107/1000000)⟩⟩, ⟨.polynomial 37, [84, 22, 76], ⟨136, true, (71129/200000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (71129/200000)⟩, ⟨357, true, (403107/1000000)⟩, ⟨347, true, (39811/100000)⟩, ⟨347, false, (628611/1000000)⟩, ⟨126, true, (74327/200000)⟩, ⟨259, true, (89327/200000)⟩, ⟨126, false, (60901/100000)⟩, ⟨239, true, (364639/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [11], ⟨13, true, (389649/1000000)⟩⟩, ⟨.polynomial 57, [41], ⟨145, false, (296131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [75, 93, 97, 23, 1, 33, 67], ⟨136, false, (541959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 94, 98, 24, 13, 8, 82], ⟨569, true, (90667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 33, 99, 48, 98, 5, 51], ⟨567, true, (5667/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 30, 50, 99, 26, 95, 9], ⟨267, true, (83137/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 31, 51, 100, 101, 87, 23], ⟨467, true, (52241/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 53, 20, 101, 19, 99, 48], ⟨247, true, (373879/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (373879/1000000)⟩, ⟨467, true, (52241/500000)⟩, ⟨267, true, (83137/500000)⟩, ⟨567, true, (5667/40000)⟩, ⟨569, true, (90667/500000)⟩, ⟨136, false, (541959/1000000)⟩, ⟨145, false, (296131/1000000)⟩, ⟨13, true, (389649/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨247, true, (373879/1000000)⟩, ⟨467, true, (52241/500000)⟩, ⟨267, true, (83137/500000)⟩, ⟨567, true, (5667/40000)⟩, ⟨569, true, (90667/500000)⟩, ⟨136, false, (541959/1000000)⟩, ⟨145, false, (296131/1000000)⟩, ⟨13, true, (389649/1000000)⟩, ⟨136, true, (71129/200000)⟩, ⟨347, true, (39811/100000)⟩, ⟨347, false, (628611/1000000)⟩, ⟨126, true, (74327/200000)⟩, ⟨259, true, (89327/200000)⟩, ⟨126, false, (60901/100000)⟩, ⟨239, true, (364639/1000000)⟩, ⟨235, true, (35049/100000)⟩, ⟨16, true, (85837/250000)⟩, ⟨24, true, (51761/125000)⟩, ⟨679, true, (109137/1000000)⟩, ⟨479, true, (108553/500000)⟩, ⟨146, true, (34897/200000)⟩, ⟨47, true, (18977/125000)⟩, ⟨56, true, (98653/500000)⟩, ⟨147, true, (38721/250000)⟩, ⟨367, true, (33929/200000)⟩, ⟨157, true, (166169/1000000)⟩, ⟨149, true, (113997/1000000)⟩, ⟨129, true, (100997/1000000)⟩, ⟨346, true, (62223/500000)⟩, ⟨123, true, (28827/125000)⟩, ⟨478, true, (324349/1000000)⟩, ⟨135, true, (92539/125000)⟩, ⟨124, true, (703869/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨23, false, (16091649/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 25, 27, 28, 30, 31, 33, 34, 35, 37, 39, 42, 47, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [38, 20, 11, 62, 37, 27], ⟨269, false, (598293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [38, 20, 61, 1, 33, 28], ⟨127, true, (23553/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [39, 21, 62, 2, 39], ⟨479, false, (25601/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 51, 5, 1, 66, 56, 55], ⟨457, true, (32433/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 52, 6, 2, 16, 53, 8], ⟨579, true, (164083/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 23, 65, 7, 73, 21, 69], ⟨17, true, (65957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [42, 29, 62, 15, 65, 41], ⟨357, false, (307753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 8, 31, 35, 38, 60, 32], ⟨156, true, (234471/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (234471/1000000)⟩, ⟨357, false, (307753/500000)⟩, ⟨17, true, (65957/500000)⟩, ⟨579, true, (164083/1000000)⟩, ⟨457, true, (32433/250000)⟩, ⟨479, false, (25601/62500)⟩, ⟨127, true, (23553/200000)⟩, ⟨269, false, (598293/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 0, 16, 65, 75, 15], ⟨36, true, (308739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [44, 1, 17, 66, 24, 38], ⟨236, true, (166683/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 34, 67, 68, 61, 40], ⟨468, true, (25591/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 14, 35, 68, 66, 60, 58], ⟨169, true, (33953/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 60, 36, 68, 43, 4], ⟨157, true, (20909/125000)⟩⟩, ⟨.polynomial 39, [14, 61], ⟨124, true, (176083/250000)⟩⟩, ⟨.polynomial 40, [15, 32], ⟨249, true, (720469/1000000)⟩⟩, ⟨.polynomial 41, [16, 63], ⟨134, true, (176083/250000)⟩⟩]
def state31 : List Endpoint := [⟨134, true, (176083/250000)⟩, ⟨249, true, (720469/1000000)⟩, ⟨124, true, (176083/250000)⟩, ⟨157, true, (20909/125000)⟩, ⟨169, true, (33953/250000)⟩, ⟨468, true, (25591/200000)⟩, ⟨236, true, (166683/1000000)⟩, ⟨36, true, (308739/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [19, 64], ⟨135, true, (29661/40000)⟩⟩, ⟨.polynomial 44, [38, 11, 40], ⟨14, true, (219307/500000)⟩⟩, ⟨.polynomial 58, [83, 12, 5], ⟨15, true, (196093/500000)⟩⟩, ⟨.polynomial 46, [9, 80, 76], ⟨235, true, (352683/1000000)⟩⟩, ⟨.polynomial 47, [21, 9, 66], ⟨478, true, (325437/1000000)⟩⟩, ⟨.polynomial 49, [90, 4, 28, 1, 63], ⟨123, true, (47093/200000)⟩⟩, ⟨.polynomial 50, [2, 30, 0, 79, 57], ⟨236, true, (21011/125000)⟩⟩, ⟨.polynomial 6, [82, 31, 7, 80, 58], ⟨346, true, (62423/500000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (62423/500000)⟩, ⟨236, true, (21011/125000)⟩, ⟨123, true, (47093/200000)⟩, ⟨478, true, (325437/1000000)⟩, ⟨235, true, (352683/1000000)⟩, ⟨15, true, (196093/500000)⟩, ⟨14, true, (219307/500000)⟩, ⟨135, true, (29661/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 59, [41, 77, 6, 87, 62], ⟨45, true, (39593/200000)⟩⟩, ⟨.polynomial 8, [93, 51, 89, 11, 66], ⟨129, true, (10107/100000)⟩⟩, ⟨.polynomial 10, [10, 75, 81, 79, 61], ⟨149, true, (57023/500000)⟩⟩, ⟨.polynomial 12, [10, 75, 83, 19, 32], ⟨157, true, (4187/25000)⟩⟩, ⟨.polynomial 67, [28, 75, 88, 51, 25], ⟨127, true, (120051/1000000)⟩⟩, ⟨.polynomial 60, [88, 97, 12, 46, 35, 74, 65], ⟨25, true, (255127/1000000)⟩⟩, ⟨.polynomial 15, [84, 0, 90, 97, 44, 95, 69], ⟨237, true, (180193/1000000)⟩⟩, ⟨.polynomial 16, [39, 96, 79, 98, 87, 53, 71], ⟨367, true, (85389/500000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (85389/500000)⟩, ⟨237, true, (180193/1000000)⟩, ⟨25, true, (255127/1000000)⟩, ⟨127, true, (120051/1000000)⟩, ⟨157, true, (4187/25000)⟩, ⟨149, true, (57023/500000)⟩, ⟨129, true, (10107/100000)⟩, ⟨45, true, (39593/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨367, true, (85389/500000)⟩, ⟨237, true, (180193/1000000)⟩, ⟨127, true, (120051/1000000)⟩, ⟨157, true, (4187/25000)⟩, ⟨149, true, (57023/500000)⟩, ⟨129, true, (10107/100000)⟩, ⟨45, true, (39593/200000)⟩, ⟨346, true, (62423/500000)⟩, ⟨236, true, (21011/125000)⟩, ⟨123, true, (47093/200000)⟩, ⟨478, true, (325437/1000000)⟩, ⟨15, true, (196093/500000)⟩, ⟨14, true, (219307/500000)⟩, ⟨135, true, (29661/40000)⟩, ⟨134, true, (176083/250000)⟩, ⟨249, true, (720469/1000000)⟩, ⟨124, true, (176083/250000)⟩, ⟨169, true, (33953/250000)⟩, ⟨36, true, (308739/1000000)⟩, ⟨17, true, (65957/500000)⟩, ⟨579, true, (164083/1000000)⟩, ⟨457, true, (32433/250000)⟩, ⟨269, false, (598293/1000000)⟩, ⟨247, true, (373879/1000000)⟩, ⟨467, true, (52241/500000)⟩, ⟨267, true, (83137/500000)⟩, ⟨567, true, (5667/40000)⟩, ⟨13, true, (389649/1000000)⟩, ⟨136, true, (71129/200000)⟩, ⟨126, false, (60901/100000)⟩, ⟨24, true, (51761/125000)⟩, ⟨146, true, (34897/200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 23, 26, 27, 28, 31, 32, 33, 34, 35, 39, 40, 45, 49, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 51, [31, 58, 46, 15, 24, 5, 22], ⟨147, true, (156763/1000000)⟩⟩, ⟨.polynomial 52, [31, 29, 61, 28, 65, 10, 36], ⟨26, true, (234347/1000000)⟩⟩, ⟨.polynomial 53, [8, 30, 52, 29, 66, 15, 37], ⟨56, true, (50087/250000)⟩⟩, ⟨.polynomial 54, [9, 57, 24, 30, 66, 17, 37], ⟨47, true, (15341/100000)⟩⟩, ⟨.polynomial 61, [1, 58, 30, 31, 67, 32, 38], ⟨67, true, (4879/40000)⟩⟩, ⟨.polynomial 62, [18, 69, 16, 12, 32, 55, 46], ⟨146, true, (43971/250000)⟩⟩, ⟨.polynomial 21, [36, 9, 22, 69, 72, 27, 46], ⟨257, true, (39023/200000)⟩⟩, ⟨.polynomial 22, [30, 24, 65, 1, 22, 53, 36], ⟨479, true, (44051/200000)⟩⟩]
def state34 : List Endpoint := [⟨479, true, (44051/200000)⟩, ⟨257, true, (39023/200000)⟩, ⟨146, true, (43971/250000)⟩, ⟨67, true, (4879/40000)⟩, ⟨47, true, (15341/100000)⟩, ⟨56, true, (50087/250000)⟩, ⟨26, true, (234347/1000000)⟩, ⟨147, true, (156763/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [12, 33, 13, 32, 23, 54, 45], ⟨679, true, (110127/1000000)⟩⟩, ⟨.polynomial 55, [39, 54, 21, 67, 75, 1, 46], ⟨79, true, (22769/200000)⟩⟩, ⟨.polynomial 27, [8, 74, 70], ⟨24, true, (420347/1000000)⟩⟩, ⟨.polynomial 30, [74, 30, 14], ⟨15, true, (196197/500000)⟩⟩, ⟨.polynomial 56, [75, 2, 32], ⟨59, true, (23183/62500)⟩⟩, ⟨.polynomial 63, [32, 8, 59], ⟨16, true, (346889/1000000)⟩⟩, ⟨.polynomial 31, [22, 73, 69], ⟨235, true, (44261/125000)⟩⟩, ⟨.polynomial 32, [16, 73, 67], ⟨239, true, (366193/1000000)⟩⟩]
def state35 : List Endpoint := [⟨239, true, (366193/1000000)⟩, ⟨235, true, (44261/125000)⟩, ⟨16, true, (346889/1000000)⟩, ⟨59, true, (23183/62500)⟩, ⟨15, true, (196197/500000)⟩, ⟨24, true, (420347/1000000)⟩, ⟨79, true, (22769/200000)⟩, ⟨679, true, (110127/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [53, 76, 10], ⟨126, false, (607611/1000000)⟩⟩, ⟨.polynomial 33, [10, 75, 37], ⟨259, true, (226099/500000)⟩⟩, ⟨.polynomial 34, [20, 43, 64], ⟨126, true, (15173/40000)⟩⟩, ⟨.polynomial 66, [54, 73, 18], ⟨347, false, (156683/250000)⟩⟩, ⟨.polynomial 35, [27, 20, 44], ⟨347, true, (200053/500000)⟩⟩, ⟨.polynomial 36, [76, 21, 47], ⟨357, true, (405453/1000000)⟩⟩, ⟨.polynomial 37, [76, 22, 68], ⟨136, true, (178389/500000)⟩⟩, ⟨.polynomial 38, [11], ⟨13, true, (196197/500000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (196197/500000)⟩, ⟨136, true, (178389/500000)⟩, ⟨357, true, (405453/1000000)⟩, ⟨347, true, (200053/500000)⟩, ⟨347, false, (156683/250000)⟩, ⟨126, true, (15173/40000)⟩, ⟨259, true, (226099/500000)⟩, ⟨126, false, (607611/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [67, 84, 88, 22, 0, 33, 59], ⟨136, false, (540889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [68, 85, 89, 23, 12, 7, 73], ⟨569, true, (182809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 33, 90, 44, 89, 4, 47], ⟨567, true, (142217/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 30, 46, 90, 25, 86, 8], ⟨267, true, (84607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 31, 47, 91, 92, 78, 22], ⟨467, true, (104679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 49, 19, 92, 18, 90, 44], ⟨247, true, (94087/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [67, 24, 11, 90, 66, 35], ⟨269, false, (596887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [67, 23, 89, 1, 67], ⟨479, false, (407147/1000000)⟩⟩]
def state37 : List Endpoint := [⟨479, false, (407147/1000000)⟩, ⟨269, false, (596887/1000000)⟩, ⟨247, true, (94087/250000)⟩, ⟨467, true, (104679/1000000)⟩, ⟨267, true, (84607/500000)⟩, ⟨567, true, (142217/1000000)⟩, ⟨569, true, (182809/1000000)⟩, ⟨136, false, (540889/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨479, false, (407147/1000000)⟩, ⟨269, false, (596887/1000000)⟩, ⟨247, true, (94087/250000)⟩, ⟨467, true, (104679/1000000)⟩, ⟨267, true, (84607/500000)⟩, ⟨567, true, (142217/1000000)⟩, ⟨569, true, (182809/1000000)⟩, ⟨136, false, (540889/1000000)⟩, ⟨13, true, (196197/500000)⟩, ⟨136, true, (178389/500000)⟩, ⟨347, true, (200053/500000)⟩, ⟨347, false, (156683/250000)⟩, ⟨259, true, (226099/500000)⟩, ⟨126, false, (607611/1000000)⟩, ⟨239, true, (366193/1000000)⟩, ⟨235, true, (44261/125000)⟩, ⟨16, true, (346889/1000000)⟩, ⟨24, true, (420347/1000000)⟩, ⟨679, true, (110127/1000000)⟩, ⟨257, true, (39023/200000)⟩, ⟨146, true, (43971/250000)⟩, ⟨47, true, (15341/100000)⟩, ⟨56, true, (50087/250000)⟩, ⟨147, true, (156763/1000000)⟩, ⟨367, true, (85389/500000)⟩, ⟨127, true, (120051/1000000)⟩, ⟨157, true, (4187/25000)⟩, ⟨149, true, (57023/500000)⟩, ⟨346, true, (62423/500000)⟩, ⟨123, true, (47093/200000)⟩, ⟨478, true, (325437/1000000)⟩, ⟨135, true, (29661/40000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 21, 23, 25, 26, 28, 29, 31, 32, 34, 35, 36, 39, 41, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [13, 46, 4, 25, 61, 51, 50], ⟨457, true, (32491/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [14, 47, 5, 26, 13, 48, 7], ⟨579, true, (82861/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 20, 60, 6, 68, 18, 64], ⟨17, true, (66279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [38, 26, 57, 13, 60, 37], ⟨357, false, (613627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [15, 7, 28, 32, 35, 55, 30], ⟨156, true, (235489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [39, 0, 14, 60, 70, 13], ⟨36, true, (154941/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [40, 1, 15, 61, 21, 35], ⟨236, true, (33823/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 31, 62, 63, 56, 37], ⟨468, true, (128227/1000000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (128227/1000000)⟩, ⟨236, true, (33823/200000)⟩, ⟨36, true, (154941/500000)⟩, ⟨156, true, (235489/1000000)⟩, ⟨357, false, (613627/1000000)⟩, ⟨17, true, (66279/500000)⟩, ⟨579, true, (82861/500000)⟩, ⟨457, true, (32491/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 13, 32, 63, 61, 55, 53], ⟨169, true, (34027/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 55, 33, 63, 40, 4], ⟨157, true, (83993/500000)⟩⟩, ⟨.polynomial 39, [13, 56], ⟨124, true, (704529/1000000)⟩⟩, ⟨.polynomial 40, [14, 29], ⟨249, true, (90207/125000)⟩⟩, ⟨.polynomial 41, [15, 58], ⟨134, true, (704529/1000000)⟩⟩, ⟨.polynomial 42, [18, 59], ⟨135, true, (742067/1000000)⟩⟩, ⟨.polynomial 44, [35, 11, 37], ⟨14, true, (442731/1000000)⟩⟩, ⟨.polynomial 58, [78, 12, 5], ⟨15, true, (49193/125000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (49193/125000)⟩, ⟨14, true, (442731/1000000)⟩, ⟨135, true, (742067/1000000)⟩, ⟨134, true, (704529/1000000)⟩, ⟨249, true, (90207/125000)⟩, ⟨124, true, (704529/1000000)⟩, ⟨157, true, (83993/500000)⟩, ⟨169, true, (34027/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 46, [9, 75, 71], ⟨235, true, (71023/200000)⟩⟩, ⟨.polynomial 65, [36, 42, 7], ⟨125, true, (30197/62500)⟩⟩, ⟨.polynomial 47, [21, 10, 62], ⟨478, true, (162953/500000)⟩⟩, ⟨.polynomial 48, [36, 1, 85, 80, 56], ⟨25, true, (4083/15625)⟩⟩, ⟨.polynomial 49, [87, 6, 28, 3, 61], ⟨123, true, (59429/250000)⟩⟩, ⟨.polynomial 50, [4, 30, 0, 76, 55], ⟨236, true, (42443/250000)⟩⟩, ⟨.polynomial 6, [79, 31, 9, 77, 56], ⟨346, true, (62513/500000)⟩⟩, ⟨.polynomial 59, [40, 74, 8, 84, 60], ⟨45, true, (100079/500000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (100079/500000)⟩, ⟨346, true, (62513/500000)⟩, ⟨236, true, (42443/250000)⟩, ⟨123, true, (59429/250000)⟩, ⟨25, true, (4083/15625)⟩, ⟨478, true, (162953/500000)⟩, ⟨125, true, (30197/62500)⟩, ⟨235, true, (71023/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 8, [90, 51, 86, 13, 64], ⟨129, true, (1011/10000)⟩⟩, ⟨.polynomial 10, [12, 72, 78, 76, 59], ⟨149, true, (114067/1000000)⟩⟩, ⟨.polynomial 12, [12, 72, 80, 21, 33], ⟨157, true, (2101/12500)⟩⟩, ⟨.polynomial 67, [29, 72, 85, 50, 27], ⟨127, true, (30443/250000)⟩⟩, ⟨.polynomial 15, [80, 8, 86, 93, 42, 91, 66], ⟨237, true, (181283/1000000)⟩⟩, ⟨.polynomial 16, [38, 92, 75, 94, 83, 51, 68], ⟨367, true, (85683/500000)⟩⟩, ⟨.polynomial 51, [50, 88, 76, 18, 33, 5, 31], ⟨147, true, (78787/500000)⟩⟩, ⟨.polynomial 52, [48, 40, 91, 39, 95, 10, 66], ⟨26, true, (5949/25000)⟩⟩]
def state41 : List Endpoint := [⟨26, true, (5949/25000)⟩, ⟨147, true, (78787/500000)⟩, ⟨367, true, (85683/500000)⟩, ⟨237, true, (181283/1000000)⟩, ⟨127, true, (30443/250000)⟩, ⟨157, true, (2101/12500)⟩, ⟨149, true, (114067/1000000)⟩, ⟨129, true, (1011/10000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨26, true, (5949/25000)⟩, ⟨147, true, (78787/500000)⟩, ⟨367, true, (85683/500000)⟩, ⟨237, true, (181283/1000000)⟩, ⟨127, true, (30443/250000)⟩, ⟨157, true, (2101/12500)⟩, ⟨149, true, (114067/1000000)⟩, ⟨129, true, (1011/10000)⟩, ⟨45, true, (100079/500000)⟩, ⟨346, true, (62513/500000)⟩, ⟨236, true, (42443/250000)⟩, ⟨123, true, (59429/250000)⟩, ⟨478, true, (162953/500000)⟩, ⟨15, true, (49193/125000)⟩, ⟨14, true, (442731/1000000)⟩, ⟨135, true, (742067/1000000)⟩, ⟨134, true, (704529/1000000)⟩, ⟨249, true, (90207/125000)⟩, ⟨124, true, (704529/1000000)⟩, ⟨169, true, (34027/250000)⟩, ⟨36, true, (154941/500000)⟩, ⟨17, true, (66279/500000)⟩, ⟨579, true, (82861/500000)⟩, ⟨457, true, (32491/250000)⟩, ⟨247, true, (94087/250000)⟩, ⟨467, true, (104679/1000000)⟩, ⟨267, true, (84607/500000)⟩, ⟨567, true, (142217/1000000)⟩, ⟨13, true, (196197/500000)⟩, ⟨136, true, (178389/500000)⟩, ⟨126, false, (607611/1000000)⟩, ⟨24, true, (420347/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 23, 26, 29, 30, 31, 34, 35, 36, 37, 40, 41, 45, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [8, 29, 50, 28, 64, 15, 35], ⟨56, true, (100923/500000)⟩⟩, ⟨.polynomial 54, [9, 55, 24, 29, 64, 17, 35], ⟨47, true, (77087/500000)⟩⟩, ⟨.polynomial 61, [1, 56, 29, 30, 65, 31, 36], ⟨67, true, (122941/1000000)⟩⟩, ⟨.polynomial 62, [18, 67, 16, 12, 31, 53, 44], ⟨146, true, (176507/1000000)⟩⟩, ⟨.polynomial 21, [35, 9, 22, 67, 70, 27, 44], ⟨257, true, (39379/200000)⟩⟩, ⟨.polynomial 22, [29, 24, 63, 1, 22, 51, 35], ⟨479, true, (8871/40000)⟩⟩, ⟨.polynomial 24, [12, 32, 13, 31, 23, 52, 43], ⟨679, true, (55333/500000)⟩⟩, ⟨.polynomial 55, [38, 52, 21, 65, 73, 1, 44], ⟨79, true, (115107/1000000)⟩⟩]
def state42 : List Endpoint := [⟨79, true, (115107/1000000)⟩, ⟨679, true, (55333/500000)⟩, ⟨479, true, (8871/40000)⟩, ⟨257, true, (39379/200000)⟩, ⟨146, true, (176507/1000000)⟩, ⟨67, true, (122941/1000000)⟩, ⟨47, true, (77087/500000)⟩, ⟨56, true, (100923/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 27, [8, 72, 68], ⟨24, true, (10599/25000)⟩⟩, ⟨.polynomial 29, [7, 1, 3], ⟨49, true, (30691/62500)⟩⟩, ⟨.polynomial 30, [73, 31, 15], ⟨15, true, (196819/500000)⟩⟩, ⟨.polynomial 56, [74, 3, 33], ⟨59, true, (373829/1000000)⟩⟩, ⟨.polynomial 63, [33, 9, 58], ⟨16, true, (348499/1000000)⟩⟩, ⟨.polynomial 31, [23, 72, 68], ⟨235, true, (88943/250000)⟩⟩, ⟨.polynomial 32, [17, 72, 66], ⟨239, true, (367283/1000000)⟩⟩, ⟨.polynomial 64, [52, 75, 11], ⟨126, false, (151747/250000)⟩⟩]
def state43 : List Endpoint := [⟨126, false, (151747/250000)⟩, ⟨239, true, (367283/1000000)⟩, ⟨235, true, (88943/250000)⟩, ⟨16, true, (348499/1000000)⟩, ⟨59, true, (373829/1000000)⟩, ⟨15, true, (196819/500000)⟩, ⟨49, true, (30691/62500)⟩, ⟨24, true, (10599/25000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [11, 74, 38], ⟨259, true, (455617/1000000)⟩⟩, ⟨.polynomial 34, [21, 43, 63], ⟨126, true, (191993/500000)⟩⟩, ⟨.polynomial 66, [53, 72, 19], ⟨347, false, (625921/1000000)⟩⟩, ⟨.polynomial 35, [28, 21, 44], ⟨347, true, (401071/1000000)⟩⟩, ⟨.polynomial 36, [75, 22, 47], ⟨357, true, (406583/1000000)⟩⟩, ⟨.polynomial 37, [75, 23, 67], ⟨136, true, (178683/500000)⟩⟩, ⟨.polynomial 38, [11], ⟨13, true, (196819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 83, 87, 23, 11, 6, 71], ⟨569, true, (1837/10000)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (1837/10000)⟩, ⟨13, true, (196819/500000)⟩, ⟨136, true, (178683/500000)⟩, ⟨357, true, (406583/1000000)⟩, ⟨347, true, (401071/1000000)⟩, ⟨347, false, (625921/1000000)⟩, ⟨126, true, (191993/500000)⟩, ⟨259, true, (455617/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 33, 88, 44, 87, 3, 47], ⟨567, true, (35621/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 80, 24, 45, 2, 59], ⟨136, false, (269941/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 31, 47, 89, 26, 85, 8], ⟨267, true, (4273/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 32, 48, 90, 91, 77, 23], ⟨467, true, (104767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [66, 50, 20, 91, 19, 89, 45], ⟨247, true, (188887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [66, 25, 11, 89, 65, 36], ⟨269, false, (29813/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [66, 24, 88, 1, 66], ⟨479, false, (405721/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 77, 4, 35, 92, 82, 81], ⟨457, true, (16261/125000)⟩⟩]
def state45 : List Endpoint := [⟨457, true, (16261/125000)⟩, ⟨479, false, (405721/1000000)⟩, ⟨269, false, (29813/50000)⟩, ⟨247, true, (188887/500000)⟩, ⟨467, true, (104767/1000000)⟩, ⟨267, true, (4273/25000)⟩, ⟨136, false, (269941/500000)⟩, ⟨567, true, (35621/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 78, 5, 36, 15, 79, 8], ⟨579, true, (83377/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 26, 91, 6, 99, 20, 95], ⟨17, true, (2657/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [69, 35, 88, 14, 91, 68], ⟨357, false, (38301/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 37, 44, 50, 86, 40], ⟨156, true, (29493/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [70, 0, 14, 91, 101, 13], ⟨36, true, (38807/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [71, 1, 15, 92, 23, 48], ⟨236, true, (85139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 40, 93, 94, 87, 50], ⟨468, true, (25669/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 14, 41, 94, 92, 86, 84], ⟨169, true, (68123/500000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (68123/500000)⟩, ⟨468, true, (25669/200000)⟩, ⟨236, true, (85139/500000)⟩, ⟨36, true, (38807/125000)⟩, ⟨156, true, (29493/125000)⟩, ⟨357, false, (38301/62500)⟩, ⟨17, true, (2657/20000)⟩, ⟨579, true, (83377/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨169, true, (68123/500000)⟩, ⟨468, true, (25669/200000)⟩, ⟨236, true, (85139/500000)⟩, ⟨36, true, (38807/125000)⟩, ⟨156, true, (29493/125000)⟩, ⟨17, true, (2657/20000)⟩, ⟨579, true, (83377/500000)⟩, ⟨457, true, (16261/125000)⟩, ⟨479, false, (405721/1000000)⟩, ⟨269, false, (29813/50000)⟩, ⟨247, true, (188887/500000)⟩, ⟨467, true, (104767/1000000)⟩, ⟨267, true, (4273/25000)⟩, ⟨136, false, (269941/500000)⟩, ⟨567, true, (35621/250000)⟩, ⟨13, true, (196819/500000)⟩, ⟨136, true, (178683/500000)⟩, ⟨126, false, (151747/250000)⟩, ⟨239, true, (367283/1000000)⟩, ⟨49, true, (30691/62500)⟩, ⟨24, true, (10599/25000)⟩, ⟨679, true, (55333/500000)⟩, ⟨257, true, (39379/200000)⟩, ⟨146, true, (176507/1000000)⟩, ⟨47, true, (77087/500000)⟩, ⟨56, true, (100923/500000)⟩, ⟨147, true, (78787/500000)⟩, ⟨367, true, (85683/500000)⟩, ⟨127, true, (30443/250000)⟩, ⟨149, true, (114067/1000000)⟩, ⟨135, true, (742067/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 24, 25, 30, 31, 33, 35, 36, 38, 39, 41, 42, 44, 46, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 45, 27, 53, 30, 4], ⟨157, true, (21059/125000)⟩⟩, ⟨.polynomial 39, [12, 46], ⟨124, true, (704617/1000000)⟩⟩, ⟨.polynomial 40, [13, 23], ⟨249, true, (722283/1000000)⟩⟩, ⟨.polynomial 41, [14, 48], ⟨134, true, (704617/1000000)⟩⟩, ⟨.polynomial 42, [18, 49], ⟨135, true, (371167/500000)⟩⟩, ⟨.polynomial 44, [29, 10, 31], ⟨14, true, (222299/500000)⟩⟩, ⟨.polynomial 58, [68, 11, 5], ⟨15, true, (197161/500000)⟩⟩, ⟨.polynomial 46, [9, 65, 61], ⟨235, true, (178139/500000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (178139/500000)⟩, ⟨15, true, (197161/500000)⟩, ⟨14, true, (222299/500000)⟩, ⟨135, true, (371167/500000)⟩, ⟨134, true, (704617/1000000)⟩, ⟨249, true, (722283/1000000)⟩, ⟨124, true, (704617/1000000)⟩, ⟨157, true, (21059/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [30, 36, 7], ⟨125, true, (487139/1000000)⟩⟩, ⟨.polynomial 47, [20, 10, 52], ⟨478, true, (10191/31250)⟩⟩, ⟨.polynomial 48, [30, 1, 75, 70, 46], ⟨25, true, (16577/62500)⟩⟩, ⟨.polynomial 49, [77, 6, 26, 3, 51], ⟨123, true, (238771/1000000)⟩⟩, ⟨.polynomial 50, [4, 28, 0, 66, 45], ⟨236, true, (170597/1000000)⟩⟩, ⟨.polynomial 6, [69, 29, 9, 67, 46], ⟨346, true, (125119/1000000)⟩⟩, ⟨.polynomial 68, [34, 61, 33, 74, 49], ⟨45, true, (201293/1000000)⟩⟩, ⟨.polynomial 8, [80, 44, 76, 13, 54], ⟨129, true, (101113/1000000)⟩⟩]
def state48 : List Endpoint := [⟨129, true, (101113/1000000)⟩, ⟨45, true, (201293/1000000)⟩, ⟨346, true, (125119/1000000)⟩, ⟨236, true, (170597/1000000)⟩, ⟨123, true, (238771/1000000)⟩, ⟨25, true, (16577/62500)⟩, ⟨478, true, (10191/31250)⟩, ⟨125, true, (487139/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 10, [12, 62, 68, 66, 49], ⟨149, true, (28519/250000)⟩⟩, ⟨.polynomial 12, [12, 62, 70, 21, 30], ⟨157, true, (84259/500000)⟩⟩, ⟨.polynomial 67, [28, 62, 75, 44, 26], ⟨127, true, (122713/1000000)⟩⟩, ⟨.polynomial 15, [70, 8, 76, 83, 37, 81, 56], ⟨237, true, (181989/1000000)⟩⟩, ⟨.polynomial 16, [36, 82, 65, 84, 73, 45, 58], ⟨367, true, (8583/50000)⟩⟩, ⟨.polynomial 51, [44, 78, 66, 18, 32, 5, 30], ⟨147, true, (2468/15625)⟩⟩, ⟨.polynomial 52, [42, 38, 81, 37, 85, 10, 56], ⟨26, true, (239959/1000000)⟩⟩, ⟨.polynomial 53, [8, 39, 72, 38, 86, 18, 57], ⟨56, true, (202603/1000000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (202603/1000000)⟩, ⟨26, true, (239959/1000000)⟩, ⟨147, true, (2468/15625)⟩, ⟨367, true, (8583/50000)⟩, ⟨237, true, (181989/1000000)⟩, ⟨127, true, (122713/1000000)⟩, ⟨157, true, (84259/500000)⟩, ⟨149, true, (28519/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [9, 77, 31, 39, 86, 20, 57], ⟨47, true, (9659/62500)⟩⟩, ⟨.polynomial 61, [1, 78, 39, 40, 87, 41, 58], ⟨67, true, (24681/200000)⟩⟩, ⟨.polynomial 62, [21, 89, 19, 12, 41, 75, 66], ⟨146, true, (176821/1000000)⟩⟩, ⟨.polynomial 21, [47, 9, 25, 89, 92, 34, 66], ⟨257, true, (98987/500000)⟩⟩, ⟨.polynomial 22, [38, 28, 85, 1, 25, 73, 45], ⟨479, true, (27819/125000)⟩⟩, ⟨.polynomial 24, [12, 41, 13, 40, 26, 74, 65], ⟨679, true, (13871/125000)⟩⟩, ⟨.polynomial 55, [50, 74, 24, 87, 95, 1, 66], ⟨79, true, (115771/1000000)⟩⟩, ⟨.polynomial 27, [8, 94, 90], ⟨24, true, (425959/1000000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (425959/1000000)⟩, ⟨79, true, (115771/1000000)⟩, ⟨679, true, (13871/125000)⟩, ⟨479, true, (27819/125000)⟩, ⟨257, true, (98987/500000)⟩, ⟨146, true, (176821/1000000)⟩, ⟨67, true, (24681/200000)⟩, ⟨47, true, (9659/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨24, true, (425959/1000000)⟩, ⟨79, true, (115771/1000000)⟩, ⟨679, true, (13871/125000)⟩, ⟨479, true, (27819/125000)⟩, ⟨257, true, (98987/500000)⟩, ⟨146, true, (176821/1000000)⟩, ⟨67, true, (24681/200000)⟩, ⟨47, true, (9659/62500)⟩, ⟨56, true, (202603/1000000)⟩, ⟨26, true, (239959/1000000)⟩, ⟨147, true, (2468/15625)⟩, ⟨367, true, (8583/50000)⟩, ⟨237, true, (181989/1000000)⟩, ⟨127, true, (122713/1000000)⟩, ⟨157, true, (84259/500000)⟩, ⟨149, true, (28519/250000)⟩, ⟨129, true, (101113/1000000)⟩, ⟨346, true, (125119/1000000)⟩, ⟨236, true, (170597/1000000)⟩, ⟨123, true, (238771/1000000)⟩, ⟨478, true, (10191/31250)⟩, ⟨135, true, (371167/500000)⟩, ⟨249, true, (722283/1000000)⟩, ⟨36, true, (38807/125000)⟩, ⟨17, true, (2657/20000)⟩, ⟨579, true, (83377/500000)⟩, ⟨457, true, (16261/125000)⟩, ⟨467, true, (104767/1000000)⟩, ⟨267, true, (4273/25000)⟩, ⟨567, true, (35621/250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨24, false, (4139983128709/6275000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 27, 29, 35, 37, 38, 39, 43, 44, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [7, 1, 3], ⟨49, true, (492867/1000000)⟩⟩, ⟨.polynomial 30, [62, 25, 15], ⟨15, true, (6162/15625)⟩⟩, ⟨.polynomial 56, [63, 3, 27], ⟨59, true, (15021/40000)⟩⟩, ⟨.polynomial 63, [27, 9, 47], ⟨16, true, (69851/200000)⟩⟩, ⟨.polynomial 31, [22, 61, 57], ⟨235, true, (356597/1000000)⟩⟩, ⟨.polynomial 32, [17, 61, 55], ⟨239, true, (367989/1000000)⟩⟩, ⟨.polynomial 64, [41, 64, 11], ⟨126, false, (303337/500000)⟩⟩, ⟨.polynomial 33, [11, 63, 32], ⟨259, true, (7152/15625)⟩⟩]
def state51 : List Endpoint := [⟨259, true, (7152/15625)⟩, ⟨126, false, (303337/500000)⟩, ⟨239, true, (367989/1000000)⟩, ⟨235, true, (356597/1000000)⟩, ⟨16, true, (69851/200000)⟩, ⟨59, true, (15021/40000)⟩, ⟨15, true, (6162/15625)⟩, ⟨49, true, (492867/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 34, [21, 36, 52], ⟨126, true, (386633/1000000)⟩⟩, ⟨.polynomial 66, [42, 61, 19], ⟨347, false, (625543/1000000)⟩⟩, ⟨.polynomial 35, [27, 21, 37], ⟨347, true, (200773/500000)⟩⟩, ⟨.polynomial 36, [64, 22, 40], ⟨357, true, (50893/125000)⟩⟩, ⟨.polynomial 37, [64, 23, 56], ⟨136, true, (17883/50000)⟩⟩, ⟨.polynomial 38, [11], ⟨13, true, (6162/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [55, 72, 76, 23, 11, 6, 60], ⟨569, true, (184237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [55, 32, 77, 38, 76, 3, 41], ⟨567, true, (7131/50000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (7131/50000)⟩, ⟨569, true, (184237/1000000)⟩, ⟨13, true, (6162/15625)⟩, ⟨136, true, (17883/50000)⟩, ⟨357, true, (50893/125000)⟩, ⟨347, true, (200773/500000)⟩, ⟨347, false, (625543/1000000)⟩, ⟨126, true, (386633/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [55, 69, 24, 39, 2, 48], ⟨136, false, (539047/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 31, 41, 78, 26, 74, 8], ⟨267, true, (171899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 32, 42, 79, 80, 66, 23], ⟨467, true, (104811/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 44, 20, 80, 19, 78, 41], ⟨247, true, (189297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [55, 25, 11, 78, 54, 36], ⟨269, false, (119189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [55, 24, 77, 1, 55], ⟨479, false, (404901/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 66, 4, 35, 81, 71, 70], ⟨457, true, (32539/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 67, 5, 36, 15, 68, 8], ⟨579, true, (33473/200000)⟩⟩]
def state53 : List Endpoint := [⟨579, true, (33473/200000)⟩, ⟨457, true, (32539/250000)⟩, ⟨479, false, (404901/1000000)⟩, ⟨269, false, (119189/200000)⟩, ⟨247, true, (189297/500000)⟩, ⟨467, true, (104811/1000000)⟩, ⟨267, true, (171899/1000000)⟩, ⟨136, false, (539047/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 26, 80, 6, 88, 20, 84], ⟨17, true, (132989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [58, 35, 77, 14, 80, 57], ⟨357, false, (306219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 37, 43, 47, 75, 40], ⟨156, true, (47239/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 0, 14, 80, 90, 13], ⟨36, true, (62151/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [60, 1, 15, 81, 23, 47], ⟨236, true, (85423/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 40, 82, 83, 76, 49], ⟨468, true, (64199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 14, 41, 83, 81, 75, 73], ⟨169, true, (68157/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 75, 42, 83, 52, 4], ⟨157, true, (84411/500000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (84411/500000)⟩, ⟨169, true, (68157/500000)⟩, ⟨468, true, (64199/500000)⟩, ⟨236, true, (85423/500000)⟩, ⟨36, true, (62151/200000)⟩, ⟨156, true, (47239/200000)⟩, ⟨357, false, (306219/500000)⟩, ⟨17, true, (132989/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨157, true, (84411/500000)⟩, ⟨169, true, (68157/500000)⟩, ⟨468, true, (64199/500000)⟩, ⟨236, true, (85423/500000)⟩, ⟨36, true, (62151/200000)⟩, ⟨156, true, (47239/200000)⟩, ⟨17, true, (132989/1000000)⟩, ⟨579, true, (33473/200000)⟩, ⟨457, true, (32539/250000)⟩, ⟨479, false, (404901/1000000)⟩, ⟨269, false, (119189/200000)⟩, ⟨247, true, (189297/500000)⟩, ⟨467, true, (104811/1000000)⟩, ⟨267, true, (171899/1000000)⟩, ⟨136, false, (539047/1000000)⟩, ⟨567, true, (7131/50000)⟩, ⟨13, true, (6162/15625)⟩, ⟨136, true, (17883/50000)⟩, ⟨126, false, (303337/500000)⟩, ⟨239, true, (367989/1000000)⟩, ⟨49, true, (492867/1000000)⟩, ⟨24, true, (425959/1000000)⟩, ⟨679, true, (13871/125000)⟩, ⟨257, true, (98987/500000)⟩, ⟨146, true, (176821/1000000)⟩, ⟨47, true, (9659/62500)⟩, ⟨56, true, (202603/1000000)⟩, ⟨147, true, (2468/15625)⟩, ⟨127, true, (122713/1000000)⟩, ⟨149, true, (28519/250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 25, 26, 31, 32, 34, 36, 37, 39, 40, 42, 45, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 39, [12, 43], ⟨124, true, (704661/1000000)⟩⟩, ⟨.polynomial 40, [13, 23], ⟨249, true, (722629/1000000)⟩⟩, ⟨.polynomial 41, [14, 45], ⟨134, true, (704661/1000000)⟩⟩, ⟨.polynomial 42, [18, 46], ⟨135, true, (74247/100000)⟩⟩, ⟨.polynomial 44, [29, 10, 31], ⟨14, true, (89097/200000)⟩⟩, ⟨.polynomial 58, [65, 11, 5], ⟨15, true, (394811/1000000)⟩⟩, ⟨.polynomial 46, [9, 62, 58], ⟨235, true, (178423/500000)⟩⟩, ⟨.polynomial 65, [30, 35, 7], ⟨125, true, (489509/1000000)⟩⟩]
def state55 : List Endpoint := [⟨125, true, (489509/1000000)⟩, ⟨235, true, (178423/500000)⟩, ⟨15, true, (394811/1000000)⟩, ⟨14, true, (89097/200000)⟩, ⟨135, true, (74247/100000)⟩, ⟨134, true, (704661/1000000)⟩, ⟨249, true, (722629/1000000)⟩, ⟨124, true, (704661/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 47, [20, 10, 49], ⟨478, true, (326209/1000000)⟩⟩, ⟨.polynomial 48, [30, 1, 72, 67, 44], ⟨25, true, (133747/500000)⟩⟩, ⟨.polynomial 49, [74, 6, 26, 3, 49], ⟨123, true, (119669/500000)⟩⟩, ⟨.polynomial 50, [4, 28, 0, 63, 43], ⟨236, true, (2672/15625)⟩⟩, ⟨.polynomial 6, [66, 29, 9, 64, 44], ⟨346, true, (25033/200000)⟩⟩, ⟨.polynomial 68, [34, 58, 33, 71, 47], ⟨45, true, (101041/500000)⟩⟩, ⟨.polynomial 8, [77, 43, 73, 13, 52], ⟨129, true, (316/3125)⟩⟩, ⟨.polynomial 10, [12, 59, 65, 63, 47], ⟨149, true, (114081/1000000)⟩⟩]
def state56 : List Endpoint := [⟨149, true, (114081/1000000)⟩, ⟨129, true, (316/3125)⟩, ⟨45, true, (101041/500000)⟩, ⟨346, true, (25033/200000)⟩, ⟨236, true, (2672/15625)⟩, ⟨123, true, (119669/500000)⟩, ⟨25, true, (133747/500000)⟩, ⟨478, true, (326209/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 12, [12, 59, 67, 21, 30], ⟨157, true, (33769/200000)⟩⟩, ⟨.polynomial 67, [28, 59, 72, 44, 26], ⟨127, true, (30809/250000)⟩⟩, ⟨.polynomial 15, [67, 8, 73, 80, 37, 78, 54], ⟨237, true, (182407/1000000)⟩⟩, ⟨.polynomial 16, [36, 79, 62, 81, 70, 45, 56], ⟨367, true, (5369/31250)⟩⟩, ⟨.polynomial 51, [44, 75, 63, 18, 32, 5, 30], ⟨147, true, (158147/1000000)⟩⟩, ⟨.polynomial 52, [42, 38, 78, 37, 82, 10, 54], ⟨26, true, (120527/500000)⟩⟩, ⟨.polynomial 53, [8, 39, 69, 38, 83, 18, 55], ⟨56, true, (50771/250000)⟩⟩, ⟨.polynomial 54, [9, 74, 31, 39, 83, 20, 55], ⟨47, true, (154771/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (154771/1000000)⟩, ⟨56, true, (50771/250000)⟩, ⟨26, true, (120527/500000)⟩, ⟨147, true, (158147/1000000)⟩, ⟨367, true, (5369/31250)⟩, ⟨237, true, (182407/1000000)⟩, ⟨127, true, (30809/250000)⟩, ⟨157, true, (33769/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [1, 75, 39, 40, 84, 41, 56], ⟨67, true, (123667/1000000)⟩⟩, ⟨.polynomial 62, [21, 86, 19, 12, 41, 72, 64], ⟨146, true, (177003/1000000)⟩⟩, ⟨.polynomial 21, [47, 9, 25, 86, 89, 34, 64], ⟨257, true, (9931/50000)⟩⟩, ⟨.polynomial 22, [38, 28, 82, 1, 25, 70, 45], ⟨479, true, (8919/40000)⟩⟩, ⟨.polynomial 24, [12, 41, 13, 40, 26, 71, 63], ⟨679, true, (111139/1000000)⟩⟩, ⟨.polynomial 55, [50, 71, 24, 84, 92, 1, 64], ⟨79, true, (58061/500000)⟩⟩, ⟨.polynomial 27, [8, 91, 87], ⟨24, true, (213527/500000)⟩⟩, ⟨.polynomial 29, [7, 1, 3], ⟨49, true, (123467/250000)⟩⟩]
def state58 : List Endpoint := [⟨49, true, (123467/250000)⟩, ⟨24, true, (213527/500000)⟩, ⟨79, true, (58061/500000)⟩, ⟨679, true, (111139/1000000)⟩, ⟨479, true, (8919/40000)⟩, ⟨257, true, (9931/50000)⟩, ⟨146, true, (177003/1000000)⟩, ⟨67, true, (123667/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨49, true, (123467/250000)⟩, ⟨24, true, (213527/500000)⟩, ⟨79, true, (58061/500000)⟩, ⟨679, true, (111139/1000000)⟩, ⟨479, true, (8919/40000)⟩, ⟨257, true, (9931/50000)⟩, ⟨146, true, (177003/1000000)⟩, ⟨67, true, (123667/1000000)⟩, ⟨56, true, (50771/250000)⟩, ⟨26, true, (120527/500000)⟩, ⟨147, true, (158147/1000000)⟩, ⟨367, true, (5369/31250)⟩, ⟨237, true, (182407/1000000)⟩, ⟨127, true, (30809/250000)⟩, ⟨157, true, (33769/200000)⟩, ⟨149, true, (114081/1000000)⟩, ⟨129, true, (316/3125)⟩, ⟨346, true, (25033/200000)⟩, ⟨236, true, (2672/15625)⟩, ⟨123, true, (119669/500000)⟩, ⟨478, true, (326209/1000000)⟩, ⟨135, true, (74247/100000)⟩, ⟨249, true, (722629/1000000)⟩, ⟨36, true, (62151/200000)⟩, ⟨17, true, (132989/1000000)⟩, ⟨579, true, (33473/200000)⟩, ⟨457, true, (32539/250000)⟩, ⟨467, true, (104811/1000000)⟩, ⟨267, true, (171899/1000000)⟩, ⟨567, true, (7131/50000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 28, 30, 36, 38, 39, 40, 44, 45, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 30, [60, 24, 14], ⟨15, true, (197417/500000)⟩⟩, ⟨.polynomial 63, [25, 8, 44], ⟨16, true, (43707/125000)⟩⟩, ⟨.polynomial 31, [20, 58, 54], ⟨235, true, (22313/62500)⟩⟩, ⟨.polynomial 32, [15, 58, 52], ⟨239, true, (368407/1000000)⟩⟩, ⟨.polynomial 64, [39, 61, 10], ⟨126, false, (151623/250000)⟩⟩, ⟨.polynomial 34, [18, 33, 48], ⟨126, true, (77627/200000)⟩⟩, ⟨.polynomial 66, [39, 57, 16], ⟨347, false, (156337/250000)⟩⟩, ⟨.polynomial 35, [24, 18, 34], ⟨347, true, (50223/125000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (50223/125000)⟩, ⟨347, false, (156337/250000)⟩, ⟨126, true, (77627/200000)⟩, ⟨126, false, (151623/250000)⟩, ⟨239, true, (368407/1000000)⟩, ⟨235, true, (22313/62500)⟩, ⟨16, true, (43707/125000)⟩, ⟨15, true, (197417/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 36, [60, 19, 37], ⟨357, true, (101857/250000)⟩⟩, ⟨.polynomial 37, [60, 20, 52], ⟨136, true, (22363/62500)⟩⟩, ⟨.polynomial 38, [9], ⟨13, true, (197417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 28, 72, 34, 71, 2, 37], ⟨567, true, (35673/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [51, 64, 20, 35, 1, 44], ⟨136, false, (538517/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 27, 37, 73, 22, 69, 7], ⟨267, true, (10779/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 28, 38, 74, 75, 61, 20], ⟨467, true, (26209/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [51, 40, 17, 75, 16, 73, 37], ⟨247, true, (23691/62500)⟩⟩]
def state60 : List Endpoint := [⟨247, true, (23691/62500)⟩, ⟨467, true, (26209/250000)⟩, ⟨267, true, (10779/62500)⟩, ⟨136, false, (538517/1000000)⟩, ⟨567, true, (35673/250000)⟩, ⟨13, true, (197417/500000)⟩, ⟨136, true, (22363/62500)⟩, ⟨357, true, (101857/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [51, 22, 10, 73, 50, 32], ⟨269, false, (297881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [51, 21, 72, 1, 51], ⟨479, false, (404439/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [13, 61, 4, 31, 76, 66, 65], ⟨457, true, (32549/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 22, 74, 5, 82, 17, 78], ⟨17, true, (16633/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [53, 30, 71, 12, 74, 52], ⟨357, false, (612243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 6, 32, 38, 42, 69, 35], ⟨156, true, (118173/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [54, 0, 12, 74, 84, 11], ⟨36, true, (77729/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [55, 1, 13, 75, 20, 42], ⟨236, true, (85567/500000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (85567/500000)⟩, ⟨36, true, (77729/250000)⟩, ⟨156, true, (118173/500000)⟩, ⟨357, false, (612243/1000000)⟩, ⟨17, true, (16633/125000)⟩, ⟨457, true, (32549/250000)⟩, ⟨479, false, (404439/1000000)⟩, ⟨269, false, (297881/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 35, 76, 77, 70, 44], ⟨468, true, (16053/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 68, 36, 76, 46, 3], ⟨157, true, (84519/500000)⟩⟩, ⟨.polynomial 39, [11, 69], ⟨124, true, (352343/500000)⟩⟩, ⟨.polynomial 40, [12, 30], ⟨249, true, (28913/40000)⟩⟩, ⟨.polynomial 41, [13, 71], ⟨134, true, (352343/500000)⟩⟩, ⟨.polynomial 42, [17, 72], ⟨135, true, (371271/500000)⟩⟩, ⟨.polynomial 58, [90, 10, 4], ⟨15, true, (197551/500000)⟩⟩, ⟨.polynomial 46, [7, 87, 83], ⟨235, true, (178567/500000)⟩⟩]
def state62 : List Endpoint := [⟨235, true, (178567/500000)⟩, ⟨15, true, (197551/500000)⟩, ⟨135, true, (371271/500000)⟩, ⟨134, true, (352343/500000)⟩, ⟨249, true, (28913/40000)⟩, ⟨124, true, (352343/500000)⟩, ⟨157, true, (84519/500000)⟩, ⟨468, true, (16053/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨235, true, (178567/500000)⟩, ⟨15, true, (197551/500000)⟩, ⟨135, true, (371271/500000)⟩, ⟨134, true, (352343/500000)⟩, ⟨249, true, (28913/40000)⟩, ⟨124, true, (352343/500000)⟩, ⟨157, true, (84519/500000)⟩, ⟨468, true, (16053/125000)⟩, ⟨36, true, (77729/250000)⟩, ⟨156, true, (118173/500000)⟩, ⟨17, true, (16633/125000)⟩, ⟨457, true, (32549/250000)⟩, ⟨479, false, (404439/1000000)⟩, ⟨269, false, (297881/500000)⟩, ⟨247, true, (23691/62500)⟩, ⟨467, true, (26209/250000)⟩, ⟨267, true, (10779/62500)⟩, ⟨136, false, (538517/1000000)⟩, ⟨567, true, (35673/250000)⟩, ⟨13, true, (197417/500000)⟩, ⟨136, true, (22363/62500)⟩, ⟨239, true, (368407/1000000)⟩, ⟨49, true, (123467/250000)⟩, ⟨24, true, (213527/500000)⟩, ⟨257, true, (9931/50000)⟩, ⟨146, true, (177003/1000000)⟩, ⟨56, true, (50771/250000)⟩, ⟨147, true, (158147/1000000)⟩, ⟨127, true, (30809/250000)⟩, ⟨149, true, (114081/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 32, 33, 37, 38, 40, 42, 45, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [24, 28, 6], ⟨125, true, (245447/500000)⟩⟩, ⟨.polynomial 47, [16, 8, 42], ⟨478, true, (16313/50000)⟩⟩, ⟨.polynomial 48, [25, 1, 65, 60, 37], ⟨25, true, (268781/1000000)⟩⟩, ⟨.polynomial 49, [67, 5, 22, 3, 42], ⟨123, true, (47933/200000)⟩⟩, ⟨.polynomial 50, [4, 24, 0, 56, 36], ⟨236, true, (171221/1000000)⟩⟩, ⟨.polynomial 6, [59, 25, 8, 57, 37], ⟨346, true, (31297/250000)⟩⟩, ⟨.polynomial 68, [29, 51, 28, 64, 40], ⟨45, true, (202517/1000000)⟩⟩, ⟨.polynomial 8, [70, 36, 66, 12, 45], ⟨129, true, (25281/250000)⟩⟩]
def state63 : List Endpoint := [⟨129, true, (25281/250000)⟩, ⟨45, true, (202517/1000000)⟩, ⟨346, true, (31297/250000)⟩, ⟨236, true, (171221/1000000)⟩, ⟨123, true, (47933/200000)⟩, ⟨25, true, (268781/1000000)⟩, ⟨478, true, (16313/50000)⟩, ⟨125, true, (245447/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 10, [11, 52, 58, 56, 40], ⟨149, true, (28521/250000)⟩⟩, ⟨.polynomial 12, [11, 52, 60, 18, 26], ⟨157, true, (3381/20000)⟩⟩, ⟨.polynomial 67, [24, 52, 65, 37, 22], ⟨127, true, (15441/125000)⟩⟩, ⟨.polynomial 15, [60, 8, 66, 73, 32, 71, 47], ⟨237, true, (182647/1000000)⟩⟩, ⟨.polynomial 16, [32, 72, 55, 74, 63, 38, 49], ⟨367, true, (171897/1000000)⟩⟩, ⟨.polynomial 51, [38, 68, 56, 17, 28, 5, 26], ⟨147, true, (7913/50000)⟩⟩, ⟨.polynomial 52, [37, 34, 71, 33, 75, 10, 47], ⟨26, true, (241657/1000000)⟩⟩, ⟨.polynomial 53, [8, 35, 62, 34, 76, 17, 48], ⟨56, true, (203353/1000000)⟩⟩]
def state64 : List Endpoint := [⟨56, true, (203353/1000000)⟩, ⟨26, true, (241657/1000000)⟩, ⟨147, true, (7913/50000)⟩, ⟨367, true, (171897/1000000)⟩, ⟨237, true, (182647/1000000)⟩, ⟨127, true, (15441/125000)⟩, ⟨157, true, (3381/20000)⟩, ⟨149, true, (28521/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 61, [0, 67, 34, 35, 76, 36, 48], ⟨67, true, (6191/50000)⟩⟩, ⟨.polynomial 62, [19, 78, 18, 11, 36, 64, 56], ⟨146, true, (22139/125000)⟩⟩, ⟨.polynomial 21, [41, 8, 23, 78, 81, 29, 56], ⟨257, true, (19899/100000)⟩⟩, ⟨.polynomial 24, [10, 35, 11, 34, 23, 62, 54], ⟨679, true, (55619/500000)⟩⟩, ⟨.polynomial 27, [5, 81, 77], ⟨24, true, (427657/1000000)⟩⟩, ⟨.polynomial 30, [81, 31, 11], ⟨15, true, (197557/500000)⟩⟩, ⟨.polynomial 63, [32, 5, 65], ⟨16, true, (87471/250000)⟩⟩, ⟨.polynomial 31, [18, 79, 75], ⟨235, true, (357221/1000000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (357221/1000000)⟩, ⟨16, true, (87471/250000)⟩, ⟨15, true, (197557/500000)⟩, ⟨24, true, (427657/1000000)⟩, ⟨679, true, (55619/500000)⟩, ⟨257, true, (19899/100000)⟩, ⟨146, true, (22139/125000)⟩, ⟨67, true, (6191/50000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 32, [12, 79, 73], ⟨239, true, (368647/1000000)⟩⟩, ⟨.polynomial 34, [14, 41, 68], ⟨126, true, (6078/15625)⟩⟩, ⟨.polynomial 66, [59, 77, 12], ⟨347, false, (125047/200000)⟩⟩, ⟨.polynomial 35, [21, 14, 42], ⟨347, true, (401921/1000000)⟩⟩, ⟨.polynomial 36, [80, 15, 46], ⟨357, true, (407589/1000000)⟩⟩, ⟨.polynomial 37, [80, 16, 72], ⟨136, true, (357897/1000000)⟩⟩, ⟨.polynomial 38, [8], ⟨13, true, (197557/500000)⟩⟩, ⟨.polynomial 57, [34], ⟨145, false, (147657/500000)⟩⟩]
def state66 : List Endpoint := [⟨145, false, (147657/500000)⟩, ⟨13, true, (197557/500000)⟩, ⟨136, true, (357897/1000000)⟩, ⟨357, true, (407589/1000000)⟩, ⟨347, true, (401921/1000000)⟩, ⟨347, false, (125047/200000)⟩, ⟨126, true, (6078/15625)⟩, ⟨239, true, (368647/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨145, false, (147657/500000)⟩, ⟨13, true, (197557/500000)⟩, ⟨136, true, (357897/1000000)⟩, ⟨357, true, (407589/1000000)⟩, ⟨347, true, (401921/1000000)⟩, ⟨347, false, (125047/200000)⟩, ⟨126, true, (6078/15625)⟩, ⟨239, true, (368647/1000000)⟩, ⟨235, true, (357221/1000000)⟩, ⟨16, true, (87471/250000)⟩, ⟨24, true, (427657/1000000)⟩, ⟨679, true, (55619/500000)⟩, ⟨257, true, (19899/100000)⟩, ⟨146, true, (22139/125000)⟩, ⟨56, true, (203353/1000000)⟩, ⟨26, true, (241657/1000000)⟩, ⟨147, true, (7913/50000)⟩, ⟨367, true, (171897/1000000)⟩, ⟨127, true, (15441/125000)⟩, ⟨157, true, (3381/20000)⟩, ⟨149, true, (28521/250000)⟩, ⟨129, true, (25281/250000)⟩, ⟨346, true, (31297/250000)⟩, ⟨123, true, (47933/200000)⟩, ⟨478, true, (16313/50000)⟩, ⟨135, true, (371271/500000)⟩, ⟨36, true, (77729/250000)⟩, ⟨17, true, (16633/125000)⟩, ⟨457, true, (32549/250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10342482121/12600200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 30, 34, 40, 42, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [25], ⟨345, false, (128729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [40, 23, 59, 27, 58, 4, 29], ⟨567, true, (35683/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [40, 51, 16, 28, 3, 33], ⟨136, false, (269109/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 22, 30, 60, 18, 56, 9], ⟨267, true, (34557/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 23, 31, 61, 62, 48, 17], ⟨467, true, (26213/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 18, 11, 59, 38, 26], ⟨269, false, (595653/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 17, 58, 2, 66, 15, 62], ⟨17, true, (133107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [39, 23, 55, 11, 58, 38], ⟨357, false, (61213/100000)⟩⟩]
def state67 : List Endpoint := [⟨357, false, (61213/100000)⟩, ⟨17, true, (133107/1000000)⟩, ⟨269, false, (595653/1000000)⟩, ⟨467, true, (26213/250000)⟩, ⟨267, true, (34557/200000)⟩, ⟨136, false, (269109/500000)⟩, ⟨567, true, (35683/250000)⟩, ⟨345, false, (128729/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 3, 25, 30, 33, 53, 27], ⟨156, true, (236437/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [40, 0, 11, 58, 17, 32], ⟨236, true, (42823/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 8, 27, 59, 60, 53, 34], ⟨468, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 52, 28, 59, 36, 2], ⟨157, true, (4229/25000)⟩⟩, ⟨.polynomial 39, [7, 53], ⟨124, true, (352351/500000)⟩⟩, ⟨.polynomial 40, [8, 24], ⟨249, true, (36147/50000)⟩⟩, ⟨.polynomial 41, [9, 55], ⟨134, true, (352351/500000)⟩⟩, ⟨.polynomial 42, [13, 56], ⟨135, true, (371291/500000)⟩⟩]
def state68 : List Endpoint := [⟨135, true, (371291/500000)⟩, ⟨134, true, (352351/500000)⟩, ⟨249, true, (36147/50000)⟩, ⟨124, true, (352351/500000)⟩, ⟨157, true, (4229/25000)⟩, ⟨468, true, (64219/500000)⟩, ⟨236, true, (42823/250000)⟩, ⟨156, true, (236437/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 46, [6, 69, 65], ⟨235, true, (89323/250000)⟩⟩, ⟨.polynomial 65, [29, 35, 5], ⟨125, true, (245839/500000)⟩⟩, ⟨.polynomial 47, [13, 7, 58], ⟨478, true, (32629/100000)⟩⟩, ⟨.polynomial 48, [29, 1, 79, 74, 53], ⟨25, true, (269501/1000000)⟩⟩, ⟨.polynomial 49, [81, 4, 21, 3, 58], ⟨123, true, (119927/500000)⟩⟩, ⟨.polynomial 50, [4, 23, 0, 70, 52], ⟨236, true, (171341/1000000)⟩⟩, ⟨.polynomial 70, [21, 51, 72, 67, 7], ⟨458, false, (647/2500)⟩⟩, ⟨.polynomial 71, [53, 23, 74, 65, 7], ⟨459, false, (56797/200000)⟩⟩]
def state69 : List Endpoint := [⟨459, false, (56797/200000)⟩, ⟨458, false, (647/2500)⟩, ⟨236, true, (171341/1000000)⟩, ⟨123, true, (119927/500000)⟩, ⟨25, true, (269501/1000000)⟩, ⟨478, true, (32629/100000)⟩, ⟨125, true, (245839/500000)⟩, ⟨235, true, (89323/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨459, false, (56797/200000)⟩, ⟨458, false, (647/2500)⟩, ⟨236, true, (171341/1000000)⟩, ⟨25, true, (269501/1000000)⟩, ⟨478, true, (32629/100000)⟩, ⟨135, true, (371291/500000)⟩, ⟨134, true, (352351/500000)⟩, ⟨249, true, (36147/50000)⟩, ⟨124, true, (352351/500000)⟩, ⟨156, true, (236437/1000000)⟩, ⟨17, true, (133107/1000000)⟩, ⟨467, true, (26213/250000)⟩, ⟨267, true, (34557/200000)⟩, ⟨136, false, (269109/500000)⟩, ⟨567, true, (35683/250000)⟩, ⟨136, true, (357897/1000000)⟩, ⟨239, true, (368647/1000000)⟩, ⟨56, true, (203353/1000000)⟩, ⟨149, true, (28521/250000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659003/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 4, 5, 8, 9, 10, 11, 15, 17, 19, 20, 21, 22, 26, 31, 38, 44, 55, 58, 59, 60, 61, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 80, 81, 82, 83, 84] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 8, [38, 18, 34, 8, 23], ⟨129, true, (50563/500000)⟩⟩, ⟨.polynomial 10, [7, 26, 29, 27, 20], ⟨149, true, (22817/200000)⟩⟩, ⟨.polynomial 12, [7, 26, 31, 11, 15], ⟨157, true, (169167/1000000)⟩⟩, ⟨.polynomial 15, [30, 6, 35, 40, 19, 38, 24], ⟨237, true, (182783/1000000)⟩⟩, ⟨.polynomial 16, [19, 39, 28, 41, 33, 21, 26], ⟨367, true, (171947/1000000)⟩⟩, ⟨.polynomial 24, [3, 17, 4, 16, 12, 29, 25], ⟨679, true, (55647/500000)⟩⟩, ⟨.polynomial 30, [41, 16, 3], ⟨15, true, (197637/500000)⟩⟩, ⟨.polynomial 31, [9, 40, 37], ⟨235, true, (357341/1000000)⟩⟩]
def state70 : List Endpoint := [⟨235, true, (357341/1000000)⟩, ⟨15, true, (197637/500000)⟩, ⟨679, true, (55647/500000)⟩, ⟨367, true, (171947/1000000)⟩, ⟨237, true, (182783/1000000)⟩, ⟨157, true, (169167/1000000)⟩, ⟨149, true, (22817/200000)⟩, ⟨129, true, (50563/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 32, [4, 40, 35], ⟨239, true, (368783/1000000)⟩⟩, ⟨.polynomial 72, [21, 41, 3], ⟨269, true, (377079/1000000)⟩⟩, ⟨.polynomial 36, [40, 5, 24], ⟨357, true, (407679/1000000)⟩⟩, ⟨.polynomial 37, [40, 6, 35], ⟨136, true, (357947/1000000)⟩⟩, ⟨.polynomial 38, [5], ⟨13, true, (197637/500000)⟩⟩, ⟨.polynomial 57, [19], ⟨145, false, (147649/500000)⟩⟩, ⟨.polynomial 69, [19], ⟨345, false, (128709/500000)⟩⟩]
def state71 : List Endpoint := [⟨345, false, (128709/500000)⟩, ⟨145, false, (147649/500000)⟩, ⟨13, true, (197637/500000)⟩, ⟨136, true, (357947/1000000)⟩, ⟨357, true, (407679/1000000)⟩, ⟨269, true, (377079/1000000)⟩, ⟨239, true, (368783/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197637/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-357341/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-368783/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-36147/50000),[])]
def factor4 : Polynomial := [((-371291/500000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-352351/500000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-352351/500000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-357947/1000000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-32629/100000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-377079/1000000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-407679/1000000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[10]), ((-4171/5000),[])]
def factor15 : Polynomial := [(1,[13]), ((-161803/200000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (197637/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197637/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (357341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((357341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (368783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((368783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (36147/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((36147/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (128709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((128709/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (352351/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((352351/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (147649/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((147649/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (357947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((357947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (32629/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((32629/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨269, true, (377079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((377079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (407679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((407679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (647/2500)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((647/2500):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (56797/200000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((56797/200000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(425523/1000000)), ((31/251),(7933/15625)), ((659031/1000000),(220/251)), ((30791/50000),(220/251)), ((659031/1000000),(220/251)), ((30791/50000),(220/251)), ((62573/125000),(156699/200000)), ((377607/1000000),(685857/1000000)), ((43301/200000),(29301/62500)), ((89223/200000),(176279/250000)), ((4171/5000),1), ((31/251),(11501/25000)), ((31/251),(74571/200000)), ((161803/200000),1)]

def box0 : Box := [((31/251),(425523/1000000)), ((31/251),(7933/15625)), ((659003/1000000),(220/251)), ((30791/50000),(220/251)), ((659031/1000000),(220/251)), ((615793/1000000),(220/251)), ((497393/1000000),(156699/200000)), ((188739/500000),(85737/125000)), ((43301/200000),(58613/125000)), ((89223/200000),(176283/250000)), ((813157/1000000),1), ((31/251),(230059/500000)), ((31/251),(186433/500000)), ((784471/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(425523/1000000)⟩, ⟨1,1,false,(259577/500000)⟩, ⟨2,1,false,(7933/15625)⟩, ⟨3,12,false,(186433/500000)⟩, ⟨3,13,true,(784471/1000000)⟩, ⟨4,4,true,(659031/1000000)⟩, ⟨5,3,true,(615809/1000000)⟩, ⟨6,3,true,(30791/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmppmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(425523/1000000)), ((31/251),(7933/15625)), ((659031/1000000),(220/251)), ((30791/50000),(220/251)), ((659031/1000000),(220/251)), ((30791/50000),(220/251)), ((62573/125000),(156699/200000)), ((188793/500000),(685857/1000000)), ((43301/200000),(29301/62500)), ((89223/200000),(176283/250000)), ((4171/5000),1), ((31/251),(11501/25000)), ((31/251),(186433/500000)), ((784471/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(188793/500000)⟩, ⟨8,11,false,(11501/25000)⟩, ⟨9,7,false,(685857/1000000)⟩, ⟨10,6,true,(62573/125000)⟩, ⟨11,8,false,(29301/62500)⟩, ⟨12,5,true,(30791/50000)⟩, ⟨13,2,true,(659031/1000000)⟩, ⟨14,10,true,(4171/5000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨15,13,true,(161803/200000)⟩, ⟨3,12,false,(74571/200000)⟩, ⟨7,7,true,(377607/1000000)⟩, ⟨16,9,false,(176279/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false] ++ base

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-5365498920429/31375000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-105698623467/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-47451562879/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-278322539/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-727382139081/3921875000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((22545491691/784375000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((22124590951/627500000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-43794947199/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-944105643103/6275000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-38043/200000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((196375657911/10040000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-76412816411/3137500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((13570023093083/251000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-38590756699/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨158, false, (2569465229/3150050000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1421521030911/2510000000000)⟩, ⟨136, false, (140834337166317/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (340969/1000000)⟩, ⟨357, false, (33131449/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (41781247217/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (7429879627/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨25, false, (2606624148791/3921875000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨23, false, (80423847/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5688827103771/12550000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (11290005537/63001000000)⟩, ⟨36, true, (5365498920429/31375000000000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (5872204171/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11947920211/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2569465229/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2569465229/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1421521030911/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1421521030911/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (140834337166317/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((140834337166317/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (340969/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((340969/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((33131449/50200000))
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
    cap_seed hs (2,1,6) false (41781247217/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((41781247217/63001000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,6) true (7429879627/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((7429879627/12600200000))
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
    cap_seed hs (0,3,4) true (51710994463/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51710994463/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2606624148791/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2606624148791/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (641703462979/980468750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((641703462979/980468750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (80423847/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((80423847/251000000))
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,5,1) true (5688827103771/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5688827103771/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,4,5) true (11290005537/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11290005537/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (5365498920429/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-5365498920429/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (659031/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-659031/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (5872204171/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-5872204171/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11947920211/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11947920211/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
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
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 2 3 4 5 1
def clause : Clause := [[(-1,[345, 12]), (1,[145, 23]), (-1,[135, 24]), (1,[134, 25])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    signed_clause hs C71.terms (by
      have h := p.upper_area.2
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 73, 60], ⟨24, true, (34901/125000)⟩⟩, ⟨.polynomial 1, [8, 48, 46], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [84, 74, 82, 79, 25], ⟨13, true, (65627/500000)⟩⟩, ⟨.polynomial 3, [80, 76, 79, 78, 25], ⟨56, true, (14001/125000)⟩⟩, ⟨.polynomial 4, [3, 58, 84, 62, 16], ⟨29, true, (103261/1000000)⟩⟩, ⟨.polynomial 5, [66, 57, 64, 59, 16], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [83, 51, 3, 53, 13], ⟨36, true, (44741/200000)⟩⟩, ⟨.polynomial 7, [58, 52, 57, 54, 14], ⟨346, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (2259/20000)⟩, ⟨36, true, (44741/200000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103261/1000000)⟩, ⟨56, true, (14001/125000)⟩, ⟨13, true, (65627/500000)⟩, ⟨156, false, (100899/200000)⟩, ⟨24, true, (34901/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 68, 81, 69, 32], ⟨146, true, (138259/1000000)⟩⟩, ⟨.polynomial 9, [89, 44, 76, 70, 27], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [58, 1, 55, 50, 18], ⟨156, true, (29757/200000)⟩⟩, ⟨.polynomial 11, [61, 43, 54, 51, 18], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [62, 41, 56, 3, 15], ⟨147, true, (27589/200000)⟩⟩, ⟨.polynomial 13, [61, 42, 57, 2, 16], ⟨157, true, (139689/1000000)⟩⟩, ⟨.polynomial 14, [70, 59, 69, 61, 12], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [6, 97, 60, 14, 7, 95, 23], ⟨26, true, (11553/100000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (11553/100000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (139689/1000000)⟩, ⟨147, true, (27589/200000)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (29757/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (138259/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 97, 68, 93, 79, 87, 31], ⟨237, true, (79451/500000)⟩⟩, ⟨.polynomial 17, [62, 88, 46, 94, 61, 13, 34], ⟨367, true, (73981/500000)⟩⟩, ⟨.polynomial 18, [80, 87, 58, 2, 75, 91, 30], ⟨56, true, (30637/200000)⟩⟩, ⟨.polynomial 19, [81, 84, 55, 97, 77, 90, 29], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [97, 72, 66, 15, 91, 83, 30], ⟨37, true, (77057/500000)⟩⟩, ⟨.polynomial 21, [95, 68, 90, 72, 94, 69, 42], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [21, 8, 83, 93, 102, 60, 40], ⟨257, true, (148997/1000000)⟩⟩, ⟨.polynomial 23, [82, 51, 75, 1, 81, 52, 32], ⟨479, true, (39109/250000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (39109/250000)⟩, ⟨257, true, (148997/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (77057/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30637/200000)⟩, ⟨367, true, (73981/500000)⟩, ⟨237, true, (79451/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 53, 71, 92, 5, 68, 43], ⟨157, true, (142767/1000000)⟩⟩, ⟨.polynomial 25, [13, 78, 15, 59, 83, 54, 37], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [77, 55, 66, 8, 74, 60, 34], ⟨567, true, (10759/100000)⟩⟩, ⟨.polynomial 27, [104, 53, 98, 69, 6, 58, 33], ⟨68, true, (63843/500000)⟩⟩, ⟨.polynomial 28, [12, 101, 88], ⟨24, true, (30153/100000)⟩⟩, ⟨.polynomial 29, [9, 97, 16], ⟨14, true, (90651/250000)⟩⟩, ⟨.polynomial 30, [10, 95, 6], ⟨49, true, (76219/200000)⟩⟩, ⟨.polynomial 31, [102, 99, 6], ⟨15, true, (328767/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (328767/1000000)⟩, ⟨49, true, (76219/200000)⟩, ⟨14, true, (90651/250000)⟩, ⟨24, true, (30153/100000)⟩, ⟨68, true, (63843/500000)⟩, ⟨567, true, (10759/100000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142767/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 88, 79], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 33, [16, 85, 74], ⟨239, true, (172451/500000)⟩⟩, ⟨.polynomial 34, [11, 86, 64], ⟨259, true, (334997/1000000)⟩⟩, ⟨.polynomial 35, [29, 88, 64], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [44, 80, 23], ⟨347, false, (12911/20000)⟩⟩, ⟨.polynomial 37, [29, 19, 71], ⟨347, true, (44239/125000)⟩⟩, ⟨.polynomial 38, [85, 20, 11], ⟨357, true, (43569/125000)⟩⟩, ⟨.polynomial 39, [83, 21, 68], ⟨136, true, (166981/500000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (166981/500000)⟩, ⟨357, true, (43569/125000)⟩, ⟨347, true, (44239/125000)⟩, ⟨347, false, (12911/20000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (334997/1000000)⟩, ⟨239, true, (172451/500000)⟩, ⟨235, true, (288863/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, true, (166981/500000)⟩, ⟨357, true, (43569/125000)⟩, ⟨347, true, (44239/125000)⟩, ⟨347, false, (12911/20000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (334997/1000000)⟩, ⟨239, true, (172451/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (328767/1000000)⟩, ⟨49, true, (76219/200000)⟩, ⟨14, true, (90651/250000)⟩, ⟨24, true, (30153/100000)⟩, ⟨68, true, (63843/500000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142767/1000000)⟩, ⟨37, true, (77057/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30637/200000)⟩, ⟨367, true, (73981/500000)⟩, ⟨237, true, (79451/500000)⟩, ⟨26, true, (11553/100000)⟩, ⟨147, true, (27589/200000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (44741/200000)⟩, ⟨29, true, (103261/1000000)⟩, ⟨158, false, (2569465229/3150050000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1421521030911/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (340969/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨23, false, (80423847/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5688827103771/12550000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11290005537/63001000000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 27, 28, 30, 32, 33, 35, 40, 41, 42, 44, 45, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 69, 71, 72, 73, 76, 77, 78, 79, 80, 81, 83, 84, 87, 88, 89, 90, 91, 92, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 113, 115, 117, 118, 120, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 29], ⟨123, true, (3849/25000)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (328767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [47, 72, 82, 22, 86, 37], ⟨126, false, (614187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [48, 73, 83, 23, 29, 37], ⟨269, false, (612729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [49, 74, 84, 24, 2, 3, 37], ⟨136, false, (69851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [50, 75, 85, 25, 15, 76], ⟨146, true, (150139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 76, 86, 26, 15, 75], ⟨469, true, (76383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [52, 77, 87, 27, 85, 12, 60], ⟨569, true, (19227/125000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (19227/125000)⟩, ⟨469, true, (76383/500000)⟩, ⟨146, true, (150139/1000000)⟩, ⟨136, false, (69851/125000)⟩, ⟨269, false, (612729/1000000)⟩, ⟨126, false, (614187/1000000)⟩, ⟨13, true, (328767/1000000)⟩, ⟨123, true, (3849/25000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 32, 88, 33, 87, 9, 63], ⟨567, true, (24391/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [52, 70, 26, 34, 51, 49], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 31, 87, 26, 88, 63, 61], ⟨579, true, (63537/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 25, 88, 90, 22, 83, 82], ⟨247, true, (342351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 26, 89, 91, 32, 79, 16], ⟨267, true, (5021/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 63, 25, 30, 98, 20, 86], ⟨236, true, (30383/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 3, 88, 93, 94, 70, 7], ⟨467, true, (101421/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [5, 64, 90, 92, 24, 37, 8], ⟨479, true, (20187/125000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (20187/125000)⟩, ⟨467, true, (101421/1000000)⟩, ⟨236, true, (30383/250000)⟩, ⟨267, true, (5021/40000)⟩, ⟨247, true, (342351/1000000)⟩, ⟨579, true, (63537/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (24391/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 77, 83, 2, 99, 31, 95], ⟨67, true, (25137/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [53, 75, 83, 36, 101, 15, 93], ⟨17, true, (122119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 2, 84, 6, 89, 41], ⟨127, true, (55801/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 68, 6, 0, 91, 76, 75], ⟨457, true, (63699/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 69, 7, 1, 89, 42, 13], ⟨479, true, (208167/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 70, 8, 2, 26, 72, 13], ⟨579, true, (140693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 16, 22, 46, 107, 33, 106], ⟨26, true, (86227/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [56, 44, 83, 25, 88, 55], ⟨357, false, (126489/200000)⟩⟩]
def state7 : List Endpoint := [⟨357, false, (126489/200000)⟩, ⟨26, true, (86227/500000)⟩, ⟨579, true, (140693/1000000)⟩, ⟨479, true, (208167/1000000)⟩, ⟨457, true, (63699/500000)⟩, ⟨127, true, (55801/500000)⟩, ⟨17, true, (122119/1000000)⟩, ⟨67, true, (25137/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨357, false, (126489/200000)⟩, ⟨26, true, (86227/500000)⟩, ⟨579, true, (140693/1000000)⟩, ⟨479, true, (208167/1000000)⟩, ⟨457, true, (63699/500000)⟩, ⟨17, true, (122119/1000000)⟩, ⟨67, true, (25137/250000)⟩, ⟨467, true, (101421/1000000)⟩, ⟨267, true, (5021/40000)⟩, ⟨247, true, (342351/1000000)⟩, ⟨567, true, (24391/200000)⟩, ⟨146, true, (150139/1000000)⟩, ⟨136, false, (69851/125000)⟩, ⟨269, false, (612729/1000000)⟩, ⟨126, false, (614187/1000000)⟩, ⟨13, true, (328767/1000000)⟩, ⟨136, true, (166981/500000)⟩, ⟨347, true, (44239/125000)⟩, ⟨347, false, (12911/20000)⟩, ⟨239, true, (172451/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142767/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30637/200000)⟩, ⟨367, true, (73981/500000)⟩, ⟨237, true, (79451/500000)⟩, ⟨147, true, (27589/200000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨158, false, (2569465229/3150050000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (340969/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨23, false, (80423847/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5688827103771/12550000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11290005537/63001000000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 15, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 100, 103, 104, 105, 106, 108, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [36, 27, 59, 17, 34, 54, 31], ⟨578, false, (322281/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 8, 26, 31, 62, 57, 23], ⟨156, true, (43301/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 0, 18, 62, 77, 17], ⟨36, true, (285987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 28, 63, 65, 57, 55], ⟨468, true, (2407/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 53, 29, 63, 67, 15], ⟨147, true, (70243/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 52, 55, 15, 25, 31, 75], ⟨236, true, (8173/62500)⟩⟩, ⟨.polynomial 42, [13, 55], ⟨124, true, (701271/1000000)⟩⟩, ⟨.polynomial 43, [14, 28], ⟨249, true, (140841/200000)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (140841/200000)⟩, ⟨124, true, (701271/1000000)⟩, ⟨236, true, (8173/62500)⟩, ⟨147, true, (70243/500000)⟩, ⟨468, true, (2407/20000)⟩, ⟨36, true, (285987/1000000)⟩, ⟨156, true, (43301/200000)⟩, ⟨578, false, (322281/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [15, 57], ⟨134, true, (701271/1000000)⟩⟩, ⟨.polynomial 45, [19, 58], ⟨135, true, (144361/200000)⟩⟩, ⟨.polynomial 0, [11, 83, 78], ⟨24, true, (179227/500000)⟩⟩, ⟨.polynomial 46, [34, 16, 6], ⟨14, true, (49283/125000)⟩⟩, ⟨.polynomial 47, [17, 18, 61], ⟨16, true, (315667/1000000)⟩⟩, ⟨.polynomial 48, [7, 79, 73], ⟨235, true, (9899/31250)⟩⟩, ⟨.polynomial 49, [21, 10, 61], ⟨478, true, (314771/1000000)⟩⟩, ⟨.polynomial 50, [4, 82, 91, 84, 53], ⟨25, true, (214983/1000000)⟩⟩]
def state9 : List Endpoint := [⟨25, true, (214983/1000000)⟩, ⟨478, true, (314771/1000000)⟩, ⟨235, true, (9899/31250)⟩, ⟨16, true, (315667/1000000)⟩, ⟨14, true, (49283/125000)⟩, ⟨24, true, (179227/500000)⟩, ⟨135, true, (144361/200000)⟩, ⟨134, true, (701271/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [9, 81, 25, 45, 53], ⟨127, true, (112373/1000000)⟩⟩, ⟨.polynomial 51, [94, 7, 32, 3, 60], ⟨123, true, (48851/250000)⟩⟩, ⟨.polynomial 52, [4, 34, 0, 78, 53], ⟨236, true, (35357/250000)⟩⟩, ⟨.polynomial 7, [83, 35, 10, 79, 54], ⟨346, true, (60733/500000)⟩⟩, ⟨.polynomial 8, [8, 88, 93, 13, 65], ⟨146, true, (155671/1000000)⟩⟩, ⟨.polynomial 9, [97, 49, 92, 14, 63], ⟨129, true, (50281/500000)⟩⟩, ⟨.polynomial 11, [13, 73, 80, 78, 57], ⟨149, true, (113721/1000000)⟩⟩, ⟨.polynomial 13, [13, 72, 82, 21, 35], ⟨157, true, (78079/500000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (78079/500000)⟩, ⟨149, true, (113721/1000000)⟩, ⟨129, true, (50281/500000)⟩, ⟨146, true, (155671/1000000)⟩, ⟨346, true, (60733/500000)⟩, ⟨236, true, (35357/250000)⟩, ⟨123, true, (48851/250000)⟩, ⟨127, true, (112373/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨157, true, (78079/500000)⟩, ⟨149, true, (113721/1000000)⟩, ⟨129, true, (50281/500000)⟩, ⟨146, true, (155671/1000000)⟩, ⟨346, true, (60733/500000)⟩, ⟨236, true, (35357/250000)⟩, ⟨123, true, (48851/250000)⟩, ⟨127, true, (112373/1000000)⟩, ⟨25, true, (214983/1000000)⟩, ⟨478, true, (314771/1000000)⟩, ⟨16, true, (315667/1000000)⟩, ⟨14, true, (49283/125000)⟩, ⟨24, true, (179227/500000)⟩, ⟨135, true, (144361/200000)⟩, ⟨134, true, (701271/1000000)⟩, ⟨249, true, (140841/200000)⟩, ⟨124, true, (701271/1000000)⟩, ⟨36, true, (285987/1000000)⟩, ⟨579, true, (140693/1000000)⟩, ⟨479, true, (208167/1000000)⟩, ⟨457, true, (63699/500000)⟩, ⟨17, true, (122119/1000000)⟩, ⟨467, true, (101421/1000000)⟩, ⟨267, true, (5021/40000)⟩, ⟨567, true, (24391/200000)⟩, ⟨269, false, (612729/1000000)⟩, ⟨126, false, (614187/1000000)⟩, ⟨13, true, (328767/1000000)⟩, ⟨136, true, (166981/500000)⟩, ⟨239, true, (172451/500000)⟩, ⟨56, true, (30637/200000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨23, false, (80423847/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11290005537/63001000000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 26, 27, 28, 29, 31, 32, 34, 37, 38, 39, 40, 43, 48, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [53, 8, 59, 67, 29, 64, 38], ⟨237, true, (171759/1000000)⟩⟩, ⟨.polynomial 17, [29, 65, 48, 68, 56, 31, 40], ⟨367, true, (161509/1000000)⟩⟩, ⟨.polynomial 53, [5, 61, 49, 17, 24, 4, 27], ⟨147, true, (147157/1000000)⟩⟩, ⟨.polynomial 21, [14, 59, 13, 61, 68, 16, 44], ⟨146, true, (1629/10000)⟩⟩, ⟨.polynomial 54, [16, 32, 65, 31, 69, 10, 38], ⟨26, true, (38439/200000)⟩⟩, ⟨.polynomial 55, [71, 33, 56, 32, 70, 18, 39], ⟨56, true, (719/4000)⟩⟩, ⟨.polynomial 56, [72, 61, 26, 33, 70, 20, 39], ⟨47, true, (17651/125000)⟩⟩, ⟨.polynomial 22, [19, 7, 23, 71, 75, 27, 47], ⟨257, true, (44171/250000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (44171/250000)⟩, ⟨47, true, (17651/125000)⟩, ⟨56, true, (719/4000)⟩, ⟨26, true, (38439/200000)⟩, ⟨146, true, (1629/10000)⟩, ⟨147, true, (147157/1000000)⟩, ⟨367, true, (161509/1000000)⟩, ⟨237, true, (171759/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [9, 31, 10, 30, 23, 55, 44], ⟨679, true, (102641/1000000)⟩⟩, ⟨.polynomial 57, [21, 55, 20, 68, 77, 28, 45], ⟨79, true, (50977/500000)⟩⟩, ⟨.polynomial 28, [5, 75, 71], ⟨24, true, (75639/200000)⟩⟩, ⟨.polynomial 30, [4, 1, 30], ⟨49, true, (451329/1000000)⟩⟩, ⟨.polynomial 31, [76, 33, 12], ⟨15, true, (371277/1000000)⟩⟩, ⟨.polynomial 58, [77, 3, 31], ⟨59, true, (335647/1000000)⟩⟩, ⟨.polynomial 32, [19, 74, 70], ⟨235, true, (81857/250000)⟩⟩, ⟨.polynomial 33, [14, 74, 68], ⟨239, true, (357759/1000000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (357759/1000000)⟩, ⟨235, true, (81857/250000)⟩, ⟨59, true, (335647/1000000)⟩, ⟨15, true, (371277/1000000)⟩, ⟨49, true, (451329/1000000)⟩, ⟨24, true, (75639/200000)⟩, ⟨79, true, (50977/500000)⟩, ⟨679, true, (102641/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [8, 75, 34], ⟨259, true, (410377/1000000)⟩⟩, ⟨.polynomial 35, [24, 40, 64], ⟨126, true, (165449/500000)⟩⟩, ⟨.polynomial 37, [22, 16, 40], ⟨347, true, (96099/250000)⟩⟩, ⟨.polynomial 38, [75, 17, 43], ⟨357, true, (23529/62500)⟩⟩, ⟨.polynomial 39, [75, 18, 67], ⟨136, true, (347509/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨13, true, (371277/1000000)⟩⟩, ⟨.polynomial 59, [36], ⟨145, false, (298729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 84, 88, 18, 1, 29, 57], ⟨136, false, (273439/500000)⟩⟩]
def state13 : List Endpoint := [⟨136, false, (273439/500000)⟩, ⟨145, false, (298729/1000000)⟩, ⟨13, true, (371277/1000000)⟩, ⟨136, true, (347509/1000000)⟩, ⟨357, true, (23529/62500)⟩, ⟨347, true, (96099/250000)⟩, ⟨126, true, (165449/500000)⟩, ⟨259, true, (410377/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 85, 89, 19, 12, 39], ⟨469, true, (41049/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [68, 86, 90, 20, 11, 8, 74], ⟨569, true, (172577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 30, 91, 43, 13, 39, 78], ⟨156, true, (113981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 31, 92, 44, 91, 7, 47], ⟨567, true, (68551/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 28, 49, 92, 17, 90, 44], ⟨247, true, (90493/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 29, 50, 93, 24, 89, 11], ⟨267, true, (18749/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [68, 48, 20, 94, 95, 81, 5], ⟨467, true, (12879/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [68, 84, 90, 30, 99, 9, 94], ⟨17, true, (127369/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (127369/1000000)⟩, ⟨467, true, (12879/125000)⟩, ⟨267, true, (18749/125000)⟩, ⟨247, true, (90493/250000)⟩, ⟨567, true, (68551/500000)⟩, ⟨156, true, (113981/500000)⟩, ⟨569, true, (172577/1000000)⟩, ⟨469, true, (41049/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨17, true, (127369/1000000)⟩, ⟨467, true, (12879/125000)⟩, ⟨267, true, (18749/125000)⟩, ⟨247, true, (90493/250000)⟩, ⟨567, true, (68551/500000)⟩, ⟨156, true, (113981/500000)⟩, ⟨569, true, (172577/1000000)⟩, ⟨136, false, (273439/500000)⟩, ⟨145, false, (298729/1000000)⟩, ⟨13, true, (371277/1000000)⟩, ⟨136, true, (347509/1000000)⟩, ⟨347, true, (96099/250000)⟩, ⟨126, true, (165449/500000)⟩, ⟨259, true, (410377/1000000)⟩, ⟨239, true, (357759/1000000)⟩, ⟨235, true, (81857/250000)⟩, ⟨24, true, (75639/200000)⟩, ⟨679, true, (102641/1000000)⟩, ⟨47, true, (17651/125000)⟩, ⟨56, true, (719/4000)⟩, ⟨146, true, (1629/10000)⟩, ⟨147, true, (147157/1000000)⟩, ⟨367, true, (161509/1000000)⟩, ⟨149, true, (113721/1000000)⟩, ⟨129, true, (50281/500000)⟩, ⟨346, true, (60733/500000)⟩, ⟨123, true, (48851/250000)⟩, ⟨478, true, (314771/1000000)⟩, ⟨135, true, (144361/200000)⟩, ⟨124, true, (701271/1000000)⟩, ⟨479, true, (208167/1000000)⟩, ⟨126, false, (614187/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨23, false, (80423847/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 23, 25, 26, 28, 29, 30, 33, 34, 36, 38, 41, 45, 48, 51, 58, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [37, 20, 12, 61, 36, 24], ⟨269, false, (152481/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [37, 31, 60, 4, 30, 25], ⟨127, true, (115937/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [33, 49, 4, 0, 64, 54, 53], ⟨457, true, (128613/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 50, 5, 1, 16, 51, 9], ⟨579, true, (78039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [39, 24, 14, 29, 72, 20, 71], ⟨26, true, (206073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [40, 26, 60, 16, 63, 39], ⟨357, false, (623233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [40, 11, 16, 62, 72, 15], ⟨36, true, (75171/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [41, 12, 17, 63, 22, 33], ⟨236, true, (3011/20000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (3011/20000)⟩, ⟨36, true, (75171/250000)⟩, ⟨357, false, (623233/1000000)⟩, ⟨26, true, (206073/1000000)⟩, ⟨579, true, (78039/500000)⟩, ⟨457, true, (128613/1000000)⟩, ⟨127, true, (115937/1000000)⟩, ⟨269, false, (152481/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 12, 30, 64, 65, 58, 35], ⟨468, true, (126093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 13, 31, 65, 63, 57, 55], ⟨169, true, (133917/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 57, 32, 65, 38, 15], ⟨157, true, (161513/1000000)⟩⟩, ⟨.polynomial 42, [12, 58], ⟨124, true, (351441/500000)⟩⟩, ⟨.polynomial 43, [13, 29], ⟨249, true, (712523/1000000)⟩⟩, ⟨.polynomial 44, [14, 60], ⟨134, true, (351441/500000)⟩⟩, ⟨.polynomial 45, [18, 61], ⟨135, true, (92119/125000)⟩⟩, ⟨.polynomial 0, [10, 80, 76], ⟨24, true, (392073/1000000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (392073/1000000)⟩, ⟨135, true, (92119/125000)⟩, ⟨134, true, (351441/500000)⟩, ⟨249, true, (712523/1000000)⟩, ⟨124, true, (351441/500000)⟩, ⟨157, true, (161513/1000000)⟩, ⟨169, true, (133917/1000000)⟩, ⟨468, true, (126093/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [34, 16, 37], ⟨14, true, (207867/500000)⟩⟩, ⟨.polynomial 60, [81, 17, 6], ⟨15, true, (190941/500000)⟩⟩, ⟨.polynomial 48, [10, 78, 74], ⟨235, true, (6731/20000)⟩⟩, ⟨.polynomial 49, [20, 10, 64], ⟨478, true, (2577/8000)⟩⟩, ⟨.polynomial 5, [8, 79, 23, 44, 56], ⟨127, true, (29027/250000)⟩⟩, ⟨.polynomial 51, [89, 6, 30, 2, 62], ⟨123, true, (110377/500000)⟩⟩, ⟨.polynomial 52, [3, 32, 0, 78, 56], ⟨236, true, (156857/1000000)⟩⟩, ⟨.polynomial 7, [81, 33, 9, 79, 57], ⟨346, true, (61773/500000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (61773/500000)⟩, ⟨236, true, (156857/1000000)⟩, ⟨123, true, (110377/500000)⟩, ⟨127, true, (29027/250000)⟩, ⟨478, true, (2577/8000)⟩, ⟨235, true, (6731/20000)⟩, ⟨15, true, (190941/500000)⟩, ⟨14, true, (207867/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 61, [8, 76, 7, 86, 61], ⟨45, true, (9379/50000)⟩⟩, ⟨.polynomial 9, [92, 48, 88, 13, 65], ⟨129, true, (12607/125000)⟩⟩, ⟨.polynomial 11, [12, 74, 80, 78, 60], ⟨149, true, (28473/250000)⟩⟩, ⟨.polynomial 13, [12, 74, 82, 32, 34], ⟨157, true, (164089/1000000)⟩⟩, ⟨.polynomial 62, [86, 95, 13, 12, 36, 72, 63], ⟨25, true, (233553/1000000)⟩⟩, ⟨.polynomial 16, [82, 0, 88, 95, 43, 93, 67], ⟨237, true, (176187/1000000)⟩⟩, ⟨.polynomial 17, [40, 94, 77, 96, 85, 49, 69], ⟨367, true, (167161/1000000)⟩⟩, ⟨.polynomial 53, [51, 90, 78, 18, 32, 5, 30], ⟨147, true, (150519/1000000)⟩⟩]
def state18 : List Endpoint := [⟨147, true, (150519/1000000)⟩, ⟨367, true, (167161/1000000)⟩, ⟨237, true, (176187/1000000)⟩, ⟨25, true, (233553/1000000)⟩, ⟨157, true, (164089/1000000)⟩, ⟨149, true, (28473/250000)⟩, ⟨129, true, (12607/125000)⟩, ⟨45, true, (9379/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨147, true, (150519/1000000)⟩, ⟨367, true, (167161/1000000)⟩, ⟨237, true, (176187/1000000)⟩, ⟨157, true, (164089/1000000)⟩, ⟨149, true, (28473/250000)⟩, ⟨129, true, (12607/125000)⟩, ⟨45, true, (9379/50000)⟩, ⟨346, true, (61773/500000)⟩, ⟨236, true, (156857/1000000)⟩, ⟨123, true, (110377/500000)⟩, ⟨127, true, (29027/250000)⟩, ⟨478, true, (2577/8000)⟩, ⟨15, true, (190941/500000)⟩, ⟨14, true, (207867/500000)⟩, ⟨24, true, (392073/1000000)⟩, ⟨135, true, (92119/125000)⟩, ⟨134, true, (351441/500000)⟩, ⟨249, true, (712523/1000000)⟩, ⟨124, true, (351441/500000)⟩, ⟨169, true, (133917/1000000)⟩, ⟨36, true, (75171/250000)⟩, ⟨579, true, (78039/500000)⟩, ⟨457, true, (128613/1000000)⟩, ⟨17, true, (127369/1000000)⟩, ⟨467, true, (12879/125000)⟩, ⟨267, true, (18749/125000)⟩, ⟨247, true, (90493/250000)⟩, ⟨567, true, (68551/500000)⟩, ⟨13, true, (371277/1000000)⟩, ⟨136, true, (347509/1000000)⟩, ⟨126, false, (614187/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 28, 29, 32, 33, 34, 35, 36, 41, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 54, [14, 29, 59, 28, 63, 9, 34], ⟨26, true, (27283/125000)⟩⟩, ⟨.polynomial 55, [7, 30, 50, 29, 64, 16, 35], ⟨56, true, (191959/1000000)⟩⟩, ⟨.polynomial 56, [8, 55, 24, 30, 64, 18, 35], ⟨47, true, (148961/1000000)⟩⟩, ⟨.polynomial 63, [1, 56, 30, 31, 65, 32, 36], ⟨67, true, (23063/200000)⟩⟩, ⟨.polynomial 64, [19, 67, 16, 11, 32, 53, 44], ⟨146, true, (21427/125000)⟩⟩, ⟨.polynomial 22, [19, 8, 23, 67, 70, 27, 44], ⟨257, true, (37627/200000)⟩⟩, ⟨.polynomial 23, [32, 25, 63, 1, 23, 51, 36], ⟨479, true, (212769/1000000)⟩⟩, ⟨.polynomial 25, [11, 32, 12, 31, 24, 52, 43], ⟨679, true, (106947/1000000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (106947/1000000)⟩, ⟨479, true, (212769/1000000)⟩, ⟨257, true, (37627/200000)⟩, ⟨146, true, (21427/125000)⟩, ⟨67, true, (23063/200000)⟩, ⟨47, true, (148961/1000000)⟩, ⟨56, true, (191959/1000000)⟩, ⟨26, true, (27283/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [22, 52, 21, 65, 73, 1, 44], ⟨79, true, (108287/1000000)⟩⟩, ⟨.polynomial 28, [8, 72, 68], ⟨24, true, (50533/125000)⟩⟩, ⟨.polynomial 31, [72, 33, 13], ⟨15, true, (192229/500000)⟩⟩, ⟨.polynomial 58, [73, 2, 32], ⟨59, true, (71473/200000)⟩⟩, ⟨.polynomial 65, [35, 8, 57], ⟨16, true, (83921/250000)⟩⟩, ⟨.polynomial 32, [21, 71, 67], ⟨235, true, (342857/1000000)⟩⟩, ⟨.polynomial 33, [16, 71, 65], ⟨239, true, (362187/1000000)⟩⟩, ⟨.polynomial 66, [51, 74, 10], ⟨126, false, (612079/1000000)⟩⟩]
def state20 : List Endpoint := [⟨126, false, (612079/1000000)⟩, ⟨239, true, (362187/1000000)⟩, ⟨235, true, (342857/1000000)⟩, ⟨16, true, (83921/250000)⟩, ⟨59, true, (71473/200000)⟩, ⟨15, true, (192229/500000)⟩, ⟨24, true, (50533/125000)⟩, ⟨79, true, (108287/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [10, 73, 37], ⟨259, true, (437213/1000000)⟩⟩, ⟨.polynomial 35, [27, 42, 62], ⟨126, true, (3591/10000)⟩⟩, ⟨.polynomial 67, [51, 71, 21], ⟨357, false, (309703/500000)⟩⟩, ⟨.polynomial 38, [73, 20, 46], ⟨357, true, (397263/1000000)⟩⟩, ⟨.polynomial 39, [73, 21, 65], ⟨136, true, (353161/1000000)⟩⟩, ⟨.polynomial 41, [10], ⟨13, true, (192229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [64, 81, 85, 21, 0, 31, 56], ⟨136, false, (541403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [65, 82, 86, 22, 11, 6, 70], ⟨569, true, (44869/250000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (44869/250000)⟩, ⟨136, false, (541403/1000000)⟩, ⟨13, true, (192229/500000)⟩, ⟨136, true, (353161/1000000)⟩, ⟨357, true, (397263/1000000)⟩, ⟨357, false, (309703/500000)⟩, ⟨126, true, (3591/10000)⟩, ⟨259, true, (437213/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 31, 87, 44, 13, 39, 74], ⟨156, true, (23229/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 32, 88, 45, 87, 5, 47], ⟨567, true, (3513/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 29, 49, 88, 16, 86, 44], ⟨247, true, (369873/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 30, 50, 89, 26, 85, 9], ⟨267, true, (4041/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 31, 51, 90, 91, 77, 23], ⟨467, true, (104049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [65, 24, 11, 88, 64, 34], ⟨269, false, (601377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [65, 23, 87, 3, 48, 35], ⟨127, true, (117139/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 76, 3, 0, 91, 81, 80], ⟨457, true, (129317/1000000)⟩⟩]
def state22 : List Endpoint := [⟨457, true, (129317/1000000)⟩, ⟨127, true, (117139/1000000)⟩, ⟨269, false, (601377/1000000)⟩, ⟨467, true, (104049/1000000)⟩, ⟨267, true, (4041/25000)⟩, ⟨247, true, (369873/1000000)⟩, ⟨567, true, (3513/25000)⟩, ⟨156, true, (23229/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 77, 4, 1, 15, 78, 8], ⟨579, true, (161849/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 25, 90, 5, 98, 20, 94], ⟨17, true, (130529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [68, 29, 13, 41, 100, 24, 99], ⟨26, true, (43683/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [68, 10, 14, 89, 99, 13], ⟨36, true, (76583/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [69, 11, 15, 90, 22, 45], ⟨236, true, (5049/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [18, 11, 38, 91, 92, 85, 48], ⟨468, true, (127401/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [19, 12, 39, 92, 90, 84, 82], ⟨169, true, (33799/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 84, 40, 92, 54, 14], ⟨157, true, (41623/250000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (41623/250000)⟩, ⟨169, true, (33799/250000)⟩, ⟨468, true, (127401/1000000)⟩, ⟨236, true, (5049/31250)⟩, ⟨36, true, (76583/250000)⟩, ⟨26, true, (43683/200000)⟩, ⟨17, true, (130529/1000000)⟩, ⟨579, true, (161849/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨157, true, (41623/250000)⟩, ⟨169, true, (33799/250000)⟩, ⟨468, true, (127401/1000000)⟩, ⟨236, true, (5049/31250)⟩, ⟨36, true, (76583/250000)⟩, ⟨26, true, (43683/200000)⟩, ⟨17, true, (130529/1000000)⟩, ⟨579, true, (161849/1000000)⟩, ⟨457, true, (129317/1000000)⟩, ⟨127, true, (117139/1000000)⟩, ⟨269, false, (601377/1000000)⟩, ⟨467, true, (104049/1000000)⟩, ⟨267, true, (4041/25000)⟩, ⟨247, true, (369873/1000000)⟩, ⟨567, true, (3513/25000)⟩, ⟨156, true, (23229/100000)⟩, ⟨136, false, (541403/1000000)⟩, ⟨13, true, (192229/500000)⟩, ⟨136, true, (353161/1000000)⟩, ⟨126, false, (612079/1000000)⟩, ⟨239, true, (362187/1000000)⟩, ⟨679, true, (106947/1000000)⟩, ⟨257, true, (37627/200000)⟩, ⟨146, true, (21427/125000)⟩, ⟨47, true, (148961/1000000)⟩, ⟨56, true, (191959/1000000)⟩, ⟨147, true, (150519/1000000)⟩, ⟨149, true, (28473/250000)⟩, ⟨129, true, (12607/125000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 24, 25, 32, 34, 35, 37, 38, 40, 44, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [11, 43], ⟨124, true, (703899/1000000)⟩⟩, ⟨.polynomial 43, [12, 22], ⟨249, true, (358923/500000)⟩⟩, ⟨.polynomial 44, [13, 45], ⟨134, true, (703899/1000000)⟩⟩, ⟨.polynomial 45, [17, 46], ⟨135, true, (74037/100000)⟩⟩, ⟨.polynomial 0, [9, 65, 61], ⟨24, true, (80883/200000)⟩⟩, ⟨.polynomial 46, [29, 11, 31], ⟨14, true, (430009/1000000)⟩⟩, ⟨.polynomial 60, [66, 12, 6], ⟨15, true, (390021/1000000)⟩⟩, ⟨.polynomial 48, [10, 63, 59], ⟨235, true, (21723/62500)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (21723/62500)⟩, ⟨15, true, (390021/1000000)⟩, ⟨14, true, (430009/1000000)⟩, ⟨24, true, (80883/200000)⟩, ⟨135, true, (74037/100000)⟩, ⟨134, true, (703899/1000000)⟩, ⟨249, true, (358923/500000)⟩, ⟨124, true, (703899/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 68, [30, 17, 8], ⟨125, true, (235883/500000)⟩⟩, ⟨.polynomial 49, [20, 11, 50], ⟨478, true, (6489/20000)⟩⟩, ⟨.polynomial 50, [5, 1, 73, 68, 44], ⟨25, true, (61819/250000)⟩⟩, ⟨.polynomial 5, [10, 66, 24, 39, 44], ⟨127, true, (117247/1000000)⟩⟩, ⟨.polynomial 51, [76, 8, 29, 4, 50], ⟨123, true, (23101/100000)⟩⟩, ⟨.polynomial 52, [5, 31, 0, 65, 44], ⟨236, true, (82277/500000)⟩⟩, ⟨.polynomial 7, [68, 32, 11, 66, 45], ⟨346, true, (2489/20000)⟩⟩, ⟨.polynomial 61, [10, 63, 9, 73, 49], ⟨45, true, (193863/1000000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (193863/1000000)⟩, ⟨346, true, (2489/20000)⟩, ⟨236, true, (82277/500000)⟩, ⟨123, true, (23101/100000)⟩, ⟨127, true, (117247/1000000)⟩, ⟨25, true, (61819/250000)⟩, ⟨478, true, (6489/20000)⟩, ⟨125, true, (235883/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 9, [79, 43, 75, 15, 53], ⟨129, true, (101003/1000000)⟩⟩, ⟨.polynomial 11, [14, 61, 67, 65, 48], ⟨149, true, (57/500)⟩⟩, ⟨.polynomial 13, [14, 61, 69, 33, 34], ⟨157, true, (167079/1000000)⟩⟩, ⟨.polynomial 16, [68, 8, 74, 81, 39, 79, 54], ⟨237, true, (35749/200000)⟩⟩, ⟨.polynomial 17, [38, 80, 63, 82, 71, 45, 56], ⟨367, true, (84839/500000)⟩⟩, ⟨.polynomial 53, [44, 76, 64, 19, 32, 4, 31], ⟨147, true, (30999/200000)⟩⟩, ⟨.polynomial 54, [17, 40, 79, 39, 83, 9, 54], ⟨26, true, (57063/250000)⟩⟩, ⟨.polynomial 55, [7, 41, 70, 40, 84, 19, 55], ⟨56, true, (197461/1000000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (197461/1000000)⟩, ⟨26, true, (57063/250000)⟩, ⟨147, true, (30999/200000)⟩, ⟨367, true, (84839/500000)⟩, ⟨237, true, (35749/200000)⟩, ⟨157, true, (167079/1000000)⟩, ⟨149, true, (57/500)⟩, ⟨129, true, (101003/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [8, 75, 32, 41, 84, 21, 55], ⟨47, true, (151979/1000000)⟩⟩, ⟨.polynomial 63, [1, 76, 39, 42, 85, 43, 56], ⟨67, true, (6003/50000)⟩⟩, ⟨.polynomial 64, [22, 87, 19, 11, 43, 73, 64], ⟨146, true, (87363/500000)⟩⟩, ⟨.polynomial 22, [22, 8, 26, 87, 90, 35, 64], ⟨257, true, (192643/1000000)⟩⟩, ⟨.polynomial 23, [41, 29, 83, 1, 26, 71, 47], ⟨479, true, (43463/200000)⟩⟩, ⟨.polynomial 25, [11, 41, 12, 40, 27, 72, 63], ⟨679, true, (5459/50000)⟩⟩, ⟨.polynomial 57, [25, 72, 24, 85, 93, 1, 64], ⟨79, true, (55797/500000)⟩⟩, ⟨.polynomial 28, [8, 92, 88], ⟨24, true, (103563/250000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (103563/250000)⟩, ⟨79, true, (55797/500000)⟩, ⟨679, true, (5459/50000)⟩, ⟨479, true, (43463/200000)⟩, ⟨257, true, (192643/1000000)⟩, ⟨146, true, (87363/500000)⟩, ⟨67, true, (6003/50000)⟩, ⟨47, true, (151979/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [92, 38, 13], ⟨15, true, (24413/62500)⟩⟩, ⟨.polynomial 58, [93, 2, 40], ⟨59, true, (366443/1000000)⟩⟩, ⟨.polynomial 65, [40, 8, 77], ⟨16, true, (343589/1000000)⟩⟩, ⟨.polynomial 32, [21, 91, 87], ⟨235, true, (175277/500000)⟩⟩, ⟨.polynomial 33, [16, 91, 85], ⟨239, true, (72949/200000)⟩⟩, ⟨.polynomial 66, [71, 94, 10], ⟨126, false, (608769/1000000)⟩⟩, ⟨.polynomial 34, [10, 93, 45], ⟨259, true, (111873/250000)⟩⟩, ⟨.polynomial 35, [27, 51, 82], ⟨126, true, (371887/1000000)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (371887/1000000)⟩, ⟨259, true, (111873/250000)⟩, ⟨126, false, (608769/1000000)⟩, ⟨239, true, (72949/200000)⟩, ⟨235, true, (175277/500000)⟩, ⟨16, true, (343589/1000000)⟩, ⟨59, true, (366443/1000000)⟩, ⟨15, true, (24413/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨126, true, (371887/1000000)⟩, ⟨259, true, (111873/250000)⟩, ⟨126, false, (608769/1000000)⟩, ⟨239, true, (72949/200000)⟩, ⟨235, true, (175277/500000)⟩, ⟨16, true, (343589/1000000)⟩, ⟨59, true, (366443/1000000)⟩, ⟨15, true, (24413/62500)⟩, ⟨24, true, (103563/250000)⟩, ⟨79, true, (55797/500000)⟩, ⟨679, true, (5459/50000)⟩, ⟨479, true, (43463/200000)⟩, ⟨257, true, (192643/1000000)⟩, ⟨146, true, (87363/500000)⟩, ⟨47, true, (151979/1000000)⟩, ⟨56, true, (197461/1000000)⟩, ⟨26, true, (57063/250000)⟩, ⟨147, true, (30999/200000)⟩, ⟨367, true, (84839/500000)⟩, ⟨157, true, (167079/1000000)⟩, ⟨149, true, (57/500)⟩, ⟨129, true, (101003/1000000)⟩, ⟨346, true, (2489/20000)⟩, ⟨123, true, (23101/100000)⟩, ⟨478, true, (6489/20000)⟩, ⟨135, true, (74037/100000)⟩, ⟨249, true, (358923/500000)⟩, ⟨124, true, (703899/1000000)⟩, ⟨36, true, (76583/250000)⟩, ⟨17, true, (130529/1000000)⟩, ⟨579, true, (161849/1000000)⟩, ⟨457, true, (129317/1000000)⟩, ⟨467, true, (104049/1000000)⟩, ⟨567, true, (3513/25000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 30, 36, 38, 39, 44, 46, 47, 48, 51, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [37, 56, 17], ⟨347, false, (1257/2000)⟩⟩, ⟨.polynomial 37, [23, 19, 33], ⟨347, true, (398177/1000000)⟩⟩, ⟨.polynomial 38, [59, 20, 35], ⟨357, true, (201599/500000)⟩⟩, ⟨.polynomial 39, [59, 21, 51], ⟨136, true, (177839/500000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (24413/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [50, 67, 71, 21, 0, 28, 42], ⟨136, false, (8423/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [51, 68, 72, 22, 12, 7, 56], ⟨569, true, (182227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 29, 73, 35, 72, 4, 38], ⟨567, true, (1417/10000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (1417/10000)⟩, ⟨569, true, (182227/1000000)⟩, ⟨136, false, (8423/15625)⟩, ⟨13, true, (24413/62500)⟩, ⟨136, true, (177839/500000)⟩, ⟨357, true, (201599/500000)⟩, ⟨347, true, (398177/1000000)⟩, ⟨347, false, (1257/2000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 27, 37, 73, 24, 69, 8], ⟨267, true, (166537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 28, 38, 74, 75, 61, 22], ⟨467, true, (26129/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [50, 40, 19, 75, 18, 73, 36], ⟨247, true, (187003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [50, 24, 11, 73, 49, 32], ⟨269, false, (149513/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [50, 23, 72, 1, 39, 33], ⟨127, true, (23557/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [51, 24, 73, 2, 51], ⟨479, false, (409489/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 62, 5, 1, 77, 67, 66], ⟨457, true, (811/6250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 63, 6, 2, 16, 64, 8], ⟨579, true, (82209/500000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (82209/500000)⟩, ⟨457, true, (811/6250)⟩, ⟨479, false, (409489/1000000)⟩, ⟨127, true, (23557/200000)⟩, ⟨269, false, (149513/250000)⟩, ⟨247, true, (187003/500000)⟩, ⟨467, true, (26129/250000)⟩, ⟨267, true, (166537/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 26, 76, 7, 84, 21, 80], ⟨17, true, (131967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [54, 34, 73, 15, 76, 53], ⟨357, false, (123079/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 8, 36, 40, 43, 71, 37], ⟨156, true, (117357/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 0, 15, 76, 86, 14], ⟨36, true, (308877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [56, 1, 16, 77, 24, 43], ⟨236, true, (41691/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 39, 78, 79, 72, 45], ⟨468, true, (127977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 14, 40, 79, 77, 71, 69], ⟨169, true, (33957/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 71, 41, 79, 48, 4], ⟨157, true, (8411/50000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (8411/50000)⟩, ⟨169, true, (33957/250000)⟩, ⟨468, true, (127977/1000000)⟩, ⟨236, true, (41691/250000)⟩, ⟨36, true, (308877/1000000)⟩, ⟨156, true, (117357/500000)⟩, ⟨357, false, (123079/200000)⟩, ⟨17, true, (131967/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [14, 72], ⟨124, true, (352183/500000)⟩⟩, ⟨.polynomial 43, [15, 35], ⟨249, true, (360273/500000)⟩⟩, ⟨.polynomial 44, [16, 74], ⟨134, true, (352183/500000)⟩⟩, ⟨.polynomial 45, [19, 75], ⟨135, true, (14831/20000)⟩⟩, ⟨.polynomial 46, [42, 11, 45], ⟨14, true, (438941/1000000)⟩⟩, ⟨.polynomial 60, [94, 12, 5], ⟨15, true, (393187/1000000)⟩⟩, ⟨.polynomial 48, [9, 91, 87], ⟨235, true, (88191/250000)⟩⟩, ⟨.polynomial 68, [43, 18, 7], ⟨125, true, (59831/125000)⟩⟩]
def state32 : List Endpoint := [⟨125, true, (59831/125000)⟩, ⟨235, true, (88191/250000)⟩, ⟨15, true, (393187/1000000)⟩, ⟨14, true, (438941/1000000)⟩, ⟨135, true, (14831/20000)⟩, ⟨134, true, (352183/500000)⟩, ⟨249, true, (360273/500000)⟩, ⟨124, true, (352183/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨125, true, (59831/125000)⟩, ⟨235, true, (88191/250000)⟩, ⟨15, true, (393187/1000000)⟩, ⟨14, true, (438941/1000000)⟩, ⟨135, true, (14831/20000)⟩, ⟨134, true, (352183/500000)⟩, ⟨249, true, (360273/500000)⟩, ⟨124, true, (352183/500000)⟩, ⟨169, true, (33957/250000)⟩, ⟨468, true, (127977/1000000)⟩, ⟨36, true, (308877/1000000)⟩, ⟨156, true, (117357/500000)⟩, ⟨17, true, (131967/1000000)⟩, ⟨579, true, (82209/500000)⟩, ⟨457, true, (811/6250)⟩, ⟨479, false, (409489/1000000)⟩, ⟨269, false, (149513/250000)⟩, ⟨247, true, (187003/500000)⟩, ⟨467, true, (26129/250000)⟩, ⟨267, true, (166537/1000000)⟩, ⟨567, true, (1417/10000)⟩, ⟨136, false, (8423/15625)⟩, ⟨13, true, (24413/62500)⟩, ⟨136, true, (177839/500000)⟩, ⟨126, false, (608769/1000000)⟩, ⟨239, true, (72949/200000)⟩, ⟨24, true, (103563/250000)⟩, ⟨146, true, (87363/500000)⟩, ⟨56, true, (197461/1000000)⟩, ⟨147, true, (30999/200000)⟩, ⟨149, true, (57/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 34, 35, 40, 45, 47, 49, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [18, 9, 43], ⟨478, true, (325493/1000000)⟩⟩, ⟨.polynomial 50, [27, 1, 66, 61, 37], ⟨25, true, (255823/1000000)⟩⟩, ⟨.polynomial 51, [68, 6, 24, 3, 42], ⟨123, true, (23589/100000)⟩⟩, ⟨.polynomial 52, [4, 26, 0, 57, 36], ⟨236, true, (168179/1000000)⟩⟩, ⟨.polynomial 7, [60, 27, 9, 58, 37], ⟨346, true, (62427/500000)⟩⟩, ⟨.polynomial 61, [31, 55, 8, 65, 41], ⟨45, true, (49523/250000)⟩⟩, ⟨.polynomial 9, [71, 36, 67, 13, 45], ⟨129, true, (50537/500000)⟩⟩, ⟨.polynomial 11, [12, 53, 59, 57, 40], ⟨149, true, (2281/20000)⟩⟩]
def state33 : List Endpoint := [⟨149, true, (2281/20000)⟩, ⟨129, true, (50537/500000)⟩, ⟨45, true, (49523/250000)⟩, ⟨346, true, (62427/500000)⟩, ⟨236, true, (168179/1000000)⟩, ⟨123, true, (23589/100000)⟩, ⟨25, true, (255823/1000000)⟩, ⟨478, true, (325493/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [12, 53, 61, 19, 29], ⟨157, true, (168423/1000000)⟩⟩, ⟨.polynomial 69, [26, 53, 66, 38, 24], ⟨127, true, (60071/500000)⟩⟩, ⟨.polynomial 16, [61, 8, 67, 74, 35, 72, 47], ⟨237, true, (180309/1000000)⟩⟩, ⟨.polynomial 17, [34, 73, 56, 75, 64, 39, 49], ⟨367, true, (21351/125000)⟩⟩, ⟨.polynomial 53, [39, 69, 57, 18, 30, 5, 28], ⟨147, true, (78441/500000)⟩⟩, ⟨.polynomial 54, [39, 36, 72, 35, 76, 10, 47], ⟨26, true, (14661/62500)⟩⟩, ⟨.polynomial 55, [8, 37, 63, 36, 77, 18, 48], ⟨56, true, (3133/15625)⟩⟩, ⟨.polynomial 56, [9, 68, 29, 37, 77, 20, 48], ⟨47, true, (76791/500000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (76791/500000)⟩, ⟨56, true, (3133/15625)⟩, ⟨26, true, (14661/62500)⟩, ⟨147, true, (78441/500000)⟩, ⟨367, true, (21351/125000)⟩, ⟨237, true, (180309/1000000)⟩, ⟨127, true, (60071/500000)⟩, ⟨157, true, (168423/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 63, [1, 69, 36, 38, 78, 39, 49], ⟨67, true, (61081/500000)⟩⟩, ⟨.polynomial 64, [21, 80, 19, 12, 39, 66, 57], ⟨146, true, (35227/200000)⟩⟩, ⟨.polynomial 22, [44, 9, 25, 80, 83, 32, 57], ⟨257, true, (97839/500000)⟩⟩, ⟨.polynomial 23, [36, 27, 76, 1, 25, 64, 43], ⟨479, true, (220431/1000000)⟩⟩, ⟨.polynomial 25, [12, 39, 13, 38, 26, 65, 56], ⟨679, true, (4407/40000)⟩⟩, ⟨.polynomial 57, [47, 65, 24, 78, 86, 1, 57], ⟨79, true, (28479/250000)⟩⟩, ⟨.polynomial 28, [8, 85, 81], ⟨24, true, (13143/31250)⟩⟩, ⟨.polynomial 31, [85, 35, 14], ⟨15, true, (39339/100000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (39339/100000)⟩, ⟨24, true, (13143/31250)⟩, ⟨79, true, (28479/250000)⟩, ⟨679, true, (4407/40000)⟩, ⟨479, true, (220431/1000000)⟩, ⟨257, true, (97839/500000)⟩, ⟨146, true, (35227/200000)⟩, ⟨67, true, (61081/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 58, [86, 2, 37], ⟨59, true, (185667/500000)⟩⟩, ⟨.polynomial 65, [37, 8, 70], ⟨16, true, (347129/1000000)⟩⟩, ⟨.polynomial 32, [22, 84, 80], ⟨235, true, (354179/1000000)⟩⟩, ⟨.polynomial 33, [16, 84, 78], ⟨239, true, (366309/1000000)⟩⟩, ⟨.polynomial 66, [64, 87, 10], ⟨126, false, (1898/3125)⟩⟩, ⟨.polynomial 34, [10, 86, 42], ⟨259, true, (56637/125000)⟩⟩, ⟨.polynomial 35, [20, 49, 75], ⟨126, true, (379679/1000000)⟩⟩, ⟨.polynomial 36, [65, 84, 18], ⟨347, false, (626613/1000000)⟩⟩]
def state36 : List Endpoint := [⟨347, false, (626613/1000000)⟩, ⟨126, true, (379679/1000000)⟩, ⟨259, true, (56637/125000)⟩, ⟨126, false, (1898/3125)⟩, ⟨239, true, (366309/1000000)⟩, ⟨235, true, (354179/1000000)⟩, ⟨16, true, (347129/1000000)⟩, ⟨59, true, (185667/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [27, 20, 50], ⟨347, true, (200089/500000)⟩⟩, ⟨.polynomial 38, [87, 21, 53], ⟨357, true, (101377/250000)⟩⟩, ⟨.polynomial 39, [87, 22, 79], ⟨136, true, (44601/125000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (39339/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [78, 95, 99, 22, 0, 33, 70], ⟨136, false, (537983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [79, 96, 100, 23, 12, 7, 84], ⟨569, true, (91859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 33, 101, 48, 100, 4, 52], ⟨567, true, (142241/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 30, 51, 101, 25, 97, 8], ⟨267, true, (6781/40000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (6781/40000)⟩, ⟨567, true, (142241/1000000)⟩, ⟨569, true, (91859/500000)⟩, ⟨136, false, (537983/1000000)⟩, ⟨13, true, (39339/100000)⟩, ⟨136, true, (44601/125000)⟩, ⟨357, true, (101377/250000)⟩, ⟨347, true, (200089/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨267, true, (6781/40000)⟩, ⟨567, true, (142241/1000000)⟩, ⟨569, true, (91859/500000)⟩, ⟨136, false, (537983/1000000)⟩, ⟨13, true, (39339/100000)⟩, ⟨136, true, (44601/125000)⟩, ⟨347, true, (200089/500000)⟩, ⟨347, false, (626613/1000000)⟩, ⟨126, true, (379679/1000000)⟩, ⟨259, true, (56637/125000)⟩, ⟨126, false, (1898/3125)⟩, ⟨239, true, (366309/1000000)⟩, ⟨235, true, (354179/1000000)⟩, ⟨16, true, (347129/1000000)⟩, ⟨24, true, (13143/31250)⟩, ⟨79, true, (28479/250000)⟩, ⟨679, true, (4407/40000)⟩, ⟨479, true, (220431/1000000)⟩, ⟨257, true, (97839/500000)⟩, ⟨146, true, (35227/200000)⟩, ⟨47, true, (76791/500000)⟩, ⟨56, true, (3133/15625)⟩, ⟨147, true, (78441/500000)⟩, ⟨367, true, (21351/125000)⟩, ⟨127, true, (60071/500000)⟩, ⟨157, true, (168423/1000000)⟩, ⟨149, true, (2281/20000)⟩, ⟨129, true, (50537/500000)⟩, ⟨346, true, (62427/500000)⟩, ⟨123, true, (23589/100000)⟩, ⟨478, true, (325493/1000000)⟩, ⟨135, true, (14831/20000)⟩, ⟨249, true, (360273/500000)⟩, ⟨17, true, (131967/1000000)⟩, ⟨579, true, (82209/500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 35, 37, 39, 44, 46, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 25, 33, 66, 67, 53, 19], ⟨467, true, (52357/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [42, 35, 16, 67, 15, 65, 33], ⟨247, true, (47061/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [42, 21, 10, 65, 41, 29], ⟨269, false, (119327/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [42, 20, 64, 1, 42], ⟨479, false, (407007/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [14, 53, 4, 28, 68, 58, 57], ⟨457, true, (25999/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 54, 5, 29, 14, 55, 7], ⟨579, true, (166083/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 22, 67, 6, 75, 19, 71], ⟨17, true, (33153/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [45, 29, 64, 13, 67, 44], ⟨357, false, (153377/250000)⟩⟩]
def state38 : List Endpoint := [⟨357, false, (153377/250000)⟩, ⟨17, true, (33153/250000)⟩, ⟨579, true, (166083/1000000)⟩, ⟨457, true, (25999/200000)⟩, ⟨479, false, (407007/1000000)⟩, ⟨269, false, (119327/200000)⟩, ⟨247, true, (47061/125000)⟩, ⟨467, true, (52357/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [15, 7, 31, 36, 39, 62, 33], ⟨156, true, (235737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 0, 14, 67, 77, 13], ⟨36, true, (155011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [47, 1, 15, 68, 22, 39], ⟨236, true, (16921/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 34, 69, 70, 63, 41], ⟨468, true, (64121/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 13, 35, 70, 68, 62, 60], ⟨169, true, (136123/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 62, 36, 70, 44, 4], ⟨157, true, (168941/1000000)⟩⟩, ⟨.polynomial 42, [13, 63], ⟨124, true, (176141/250000)⟩⟩, ⟨.polynomial 43, [14, 31], ⟨249, true, (721739/1000000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (721739/1000000)⟩, ⟨124, true, (176141/250000)⟩, ⟨157, true, (168941/1000000)⟩, ⟨169, true, (136123/1000000)⟩, ⟨468, true, (64121/500000)⟩, ⟨236, true, (16921/100000)⟩, ⟨36, true, (155011/500000)⟩, ⟨156, true, (235737/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [15, 65], ⟨134, true, (176141/250000)⟩⟩, ⟨.polynomial 45, [18, 66], ⟨135, true, (742091/1000000)⟩⟩, ⟨.polynomial 46, [38, 11, 40], ⟨14, true, (110769/250000)⟩⟩, ⟨.polynomial 60, [85, 12, 5], ⟨15, true, (394553/1000000)⟩⟩, ⟨.polynomial 48, [9, 82, 78], ⟨235, true, (35521/100000)⟩⟩, ⟨.polynomial 68, [39, 45, 7], ⟨125, true, (484761/1000000)⟩⟩, ⟨.polynomial 49, [21, 10, 69], ⟨478, true, (81489/250000)⟩⟩, ⟨.polynomial 50, [37, 1, 92, 87, 63], ⟨25, true, (26221/100000)⟩⟩]
def state40 : List Endpoint := [⟨25, true, (26221/100000)⟩, ⟨478, true, (81489/250000)⟩, ⟨125, true, (484761/1000000)⟩, ⟨235, true, (35521/100000)⟩, ⟨15, true, (394553/1000000)⟩, ⟨14, true, (110769/250000)⟩, ⟨135, true, (742091/1000000)⟩, ⟨134, true, (176141/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [94, 6, 28, 3, 68], ⟨123, true, (47633/200000)⟩⟩, ⟨.polynomial 52, [4, 30, 0, 83, 62], ⟨236, true, (169871/1000000)⟩⟩, ⟨.polynomial 7, [86, 31, 9, 84, 63], ⟨346, true, (62517/500000)⟩⟩, ⟨.polynomial 61, [41, 81, 8, 91, 67], ⟨45, true, (2003/10000)⟩⟩, ⟨.polynomial 9, [97, 54, 93, 13, 71], ⟨129, true, (20221/200000)⟩⟩, ⟨.polynomial 11, [12, 79, 85, 83, 66], ⟨149, true, (114071/1000000)⟩⟩, ⟨.polynomial 13, [12, 79, 87, 21, 33], ⟨157, true, (33807/200000)⟩⟩, ⟨.polynomial 69, [29, 79, 92, 53, 27], ⟨127, true, (121873/1000000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (121873/1000000)⟩, ⟨157, true, (33807/200000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨129, true, (20221/200000)⟩, ⟨45, true, (2003/10000)⟩, ⟨346, true, (62517/500000)⟩, ⟨236, true, (169871/1000000)⟩, ⟨123, true, (47633/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, true, (121873/1000000)⟩, ⟨157, true, (33807/200000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨129, true, (20221/200000)⟩, ⟨45, true, (2003/10000)⟩, ⟨346, true, (62517/500000)⟩, ⟨236, true, (169871/1000000)⟩, ⟨123, true, (47633/200000)⟩, ⟨25, true, (26221/100000)⟩, ⟨478, true, (81489/250000)⟩, ⟨15, true, (394553/1000000)⟩, ⟨14, true, (110769/250000)⟩, ⟨135, true, (742091/1000000)⟩, ⟨134, true, (176141/250000)⟩, ⟨249, true, (721739/1000000)⟩, ⟨124, true, (176141/250000)⟩, ⟨169, true, (136123/1000000)⟩, ⟨36, true, (155011/500000)⟩, ⟨17, true, (33153/250000)⟩, ⟨579, true, (166083/1000000)⟩, ⟨457, true, (25999/200000)⟩, ⟨269, false, (119327/200000)⟩, ⟨247, true, (47061/125000)⟩, ⟨467, true, (52357/500000)⟩, ⟨267, true, (6781/40000)⟩, ⟨567, true, (142241/1000000)⟩, ⟨13, true, (39339/100000)⟩, ⟨136, true, (44601/125000)⟩, ⟨126, false, (1898/3125)⟩, ⟨239, true, (366309/1000000)⟩, ⟨24, true, (13143/31250)⟩, ⟨146, true, (35227/200000)⟩, ⟨56, true, (3133/15625)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 22, 25, 26, 27, 29, 30, 31, 32, 33, 36, 37, 42, 43, 46, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [53, 8, 59, 66, 29, 64, 39], ⟨237, true, (18143/100000)⟩⟩, ⟨.polynomial 17, [28, 65, 48, 67, 56, 33, 41], ⟨367, true, (171397/1000000)⟩⟩, ⟨.polynomial 53, [33, 61, 49, 16, 25, 5, 23], ⟨147, true, (1577/10000)⟩⟩, ⟨.polynomial 54, [33, 30, 64, 29, 68, 10, 39], ⟨26, true, (238221/1000000)⟩⟩, ⟨.polynomial 55, [8, 31, 55, 30, 69, 16, 40], ⟨56, true, (101009/500000)⟩⟩, ⟨.polynomial 56, [9, 60, 25, 31, 69, 18, 40], ⟨47, true, (77177/500000)⟩⟩, ⟨.polynomial 63, [1, 61, 31, 32, 70, 33, 41], ⟨67, true, (61567/500000)⟩⟩, ⟨.polynomial 64, [19, 72, 17, 12, 33, 58, 49], ⟨146, true, (176763/1000000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (176763/1000000)⟩, ⟨67, true, (61567/500000)⟩, ⟨47, true, (77177/500000)⟩, ⟨56, true, (101009/500000)⟩, ⟨26, true, (238221/1000000)⟩, ⟨147, true, (1577/10000)⟩, ⟨367, true, (171397/1000000)⟩, ⟨237, true, (18143/100000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [38, 9, 23, 72, 75, 28, 49], ⟨257, true, (197487/1000000)⟩⟩, ⟨.polynomial 23, [31, 25, 68, 1, 23, 56, 37], ⟨479, true, (221959/1000000)⟩⟩, ⟨.polynomial 25, [12, 34, 13, 33, 24, 57, 48], ⟨679, true, (110721/1000000)⟩⟩, ⟨.polynomial 57, [41, 57, 22, 70, 78, 1, 49], ⟨79, true, (28797/250000)⟩⟩, ⟨.polynomial 28, [8, 77, 73], ⟨24, true, (424221/1000000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (491501/1000000)⟩⟩, ⟨.polynomial 31, [78, 32, 15], ⟨15, true, (394647/1000000)⟩⟩, ⟨.polynomial 58, [79, 3, 34], ⟨59, true, (374271/1000000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (374271/1000000)⟩, ⟨15, true, (394647/1000000)⟩, ⟨49, true, (491501/1000000)⟩, ⟨24, true, (424221/1000000)⟩, ⟨79, true, (28797/250000)⟩, ⟨679, true, (110721/1000000)⟩, ⟨479, true, (221959/1000000)⟩, ⟨257, true, (197487/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 65, [34, 9, 63], ⟨16, true, (174373/500000)⟩⟩, ⟨.polynomial 32, [23, 77, 73], ⟨235, true, (355871/1000000)⟩⟩, ⟨.polynomial 33, [17, 77, 71], ⟨239, true, (36743/100000)⟩⟩, ⟨.polynomial 66, [57, 80, 11], ⟨126, false, (151683/250000)⟩⟩, ⟨.polynomial 34, [11, 79, 39], ⟨259, true, (45657/100000)⟩⟩, ⟨.polynomial 35, [21, 45, 68], ⟨126, true, (192199/500000)⟩⟩, ⟨.polynomial 36, [58, 77, 19], ⟨347, false, (125159/200000)⟩⟩, ⟨.polynomial 37, [28, 21, 46], ⟨347, true, (80229/200000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (80229/200000)⟩, ⟨347, false, (125159/200000)⟩, ⟨126, true, (192199/500000)⟩, ⟨259, true, (45657/100000)⟩, ⟨126, false, (151683/250000)⟩, ⟨239, true, (36743/100000)⟩, ⟨235, true, (355871/1000000)⟩, ⟨16, true, (174373/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [80, 22, 49], ⟨357, true, (203319/500000)⟩⟩, ⟨.polynomial 39, [80, 23, 72], ⟨136, true, (357397/1000000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (394647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 88, 92, 23, 0, 34, 63], ⟨136, false, (268741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [72, 89, 93, 24, 12, 7, 77], ⟨569, true, (184629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 34, 94, 46, 93, 4, 49], ⟨567, true, (142509/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 31, 48, 94, 26, 90, 8], ⟨267, true, (85627/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 32, 49, 95, 96, 82, 23], ⟨467, true, (104803/1000000)⟩⟩]
def state45 : List Endpoint := [⟨467, true, (104803/1000000)⟩, ⟨267, true, (85627/500000)⟩, ⟨567, true, (142509/1000000)⟩, ⟨569, true, (184629/1000000)⟩, ⟨136, false, (268741/500000)⟩, ⟨13, true, (394647/1000000)⟩, ⟨136, true, (357397/1000000)⟩, ⟨357, true, (203319/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 51, 20, 96, 19, 94, 46], ⟨247, true, (377931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [71, 25, 11, 94, 70, 36], ⟨269, false, (149001/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [71, 24, 93, 1, 71], ⟨479, false, (101391/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 82, 4, 35, 97, 87, 86], ⟨457, true, (3253/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 83, 5, 36, 15, 84, 7], ⟨579, true, (167133/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 26, 96, 6, 104, 20, 100], ⟨17, true, (66453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [74, 35, 93, 14, 96, 73], ⟨357, false, (61269/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 37, 44, 51, 91, 40], ⟨156, true, (118099/500000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (118099/500000)⟩, ⟨357, false, (61269/100000)⟩, ⟨17, true, (66453/500000)⟩, ⟨579, true, (167133/1000000)⟩, ⟨457, true, (3253/25000)⟩, ⟨479, false, (101391/250000)⟩, ⟨269, false, (149001/250000)⟩, ⟨247, true, (377931/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨156, true, (118099/500000)⟩, ⟨357, false, (61269/100000)⟩, ⟨17, true, (66453/500000)⟩, ⟨579, true, (167133/1000000)⟩, ⟨457, true, (3253/25000)⟩, ⟨479, false, (101391/250000)⟩, ⟨269, false, (149001/250000)⟩, ⟨247, true, (377931/1000000)⟩, ⟨467, true, (104803/1000000)⟩, ⟨267, true, (85627/500000)⟩, ⟨567, true, (142509/1000000)⟩, ⟨136, false, (268741/500000)⟩, ⟨13, true, (394647/1000000)⟩, ⟨136, true, (357397/1000000)⟩, ⟨126, false, (151683/250000)⟩, ⟨239, true, (36743/100000)⟩, ⟨235, true, (355871/1000000)⟩, ⟨49, true, (491501/1000000)⟩, ⟨24, true, (424221/1000000)⟩, ⟨679, true, (110721/1000000)⟩, ⟨257, true, (197487/1000000)⟩, ⟨146, true, (176763/1000000)⟩, ⟨47, true, (77177/500000)⟩, ⟨56, true, (101009/500000)⟩, ⟨147, true, (1577/10000)⟩, ⟨367, true, (171397/1000000)⟩, ⟨127, true, (121873/1000000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨123, true, (47633/200000)⟩, ⟨478, true, (81489/250000)⟩, ⟨135, true, (742091/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 21, 22, 26, 27, 29, 31, 32, 34, 35, 37, 38, 40, 42, 47, 49, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [33, 0, 13, 54, 64, 12], ⟨36, true, (155299/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [34, 1, 14, 55, 17, 29], ⟨236, true, (170379/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 27, 56, 57, 50, 31], ⟨468, true, (3209/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 13, 28, 57, 55, 49, 47], ⟨169, true, (68131/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 49, 29, 57, 34, 4], ⟨157, true, (21159/125000)⟩⟩, ⟨.polynomial 42, [13, 50], ⟨124, true, (704653/1000000)⟩⟩, ⟨.polynomial 43, [14, 25], ⟨249, true, (361187/500000)⟩⟩, ⟨.polynomial 44, [15, 52], ⟨134, true, (704653/1000000)⟩⟩]
def state47 : List Endpoint := [⟨134, true, (704653/1000000)⟩, ⟨249, true, (361187/500000)⟩, ⟨124, true, (704653/1000000)⟩, ⟨157, true, (21159/125000)⟩, ⟨169, true, (68131/500000)⟩, ⟨468, true, (3209/25000)⟩, ⟨236, true, (170379/1000000)⟩, ⟨36, true, (155299/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [18, 53], ⟨135, true, (742359/1000000)⟩⟩, ⟨.polynomial 46, [31, 11, 33], ⟨14, true, (2781/6250)⟩⟩, ⟨.polynomial 60, [72, 12, 5], ⟨15, true, (197589/500000)⟩⟩, ⟨.polynomial 48, [9, 69, 65], ⟨235, true, (356379/1000000)⟩⟩, ⟨.polynomial 68, [32, 38, 7], ⟨125, true, (61079/125000)⟩⟩, ⟨.polynomial 49, [21, 10, 56], ⟨478, true, (326163/1000000)⟩⟩, ⟨.polynomial 50, [32, 1, 79, 74, 50], ⟨25, true, (266099/1000000)⟩⟩, ⟨.polynomial 51, [81, 6, 27, 3, 55], ⟨123, true, (239229/1000000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (239229/1000000)⟩, ⟨25, true, (266099/1000000)⟩, ⟨478, true, (326163/1000000)⟩, ⟨125, true, (61079/125000)⟩, ⟨235, true, (356379/1000000)⟩, ⟨15, true, (197589/500000)⟩, ⟨14, true, (2781/6250)⟩, ⟨135, true, (742359/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [4, 29, 0, 70, 49], ⟨236, true, (170699/1000000)⟩⟩, ⟨.polynomial 7, [73, 30, 9, 71, 50], ⟨346, true, (125127/1000000)⟩⟩, ⟨.polynomial 70, [36, 65, 35, 78, 53], ⟨45, true, (201463/1000000)⟩⟩, ⟨.polynomial 9, [84, 46, 80, 13, 58], ⟨129, true, (50559/500000)⟩⟩, ⟨.polynomial 11, [12, 66, 72, 70, 53], ⟨149, true, (713/6250)⟩⟩, ⟨.polynomial 13, [12, 66, 74, 21, 32], ⟨157, true, (84659/500000)⟩⟩, ⟨.polynomial 69, [29, 66, 79, 46, 27], ⟨127, true, (4913/40000)⟩⟩, ⟨.polynomial 16, [74, 8, 80, 87, 38, 85, 60], ⟨237, true, (22767/125000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (22767/125000)⟩, ⟨127, true, (4913/40000)⟩, ⟨157, true, (84659/500000)⟩, ⟨149, true, (713/6250)⟩, ⟨129, true, (50559/500000)⟩, ⟨45, true, (201463/1000000)⟩, ⟨346, true, (125127/1000000)⟩, ⟨236, true, (170699/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 17, [37, 86, 69, 88, 77, 47, 62], ⟨367, true, (42923/250000)⟩⟩, ⟨.polynomial 53, [46, 82, 70, 18, 33, 5, 31], ⟨147, true, (158081/1000000)⟩⟩, ⟨.polynomial 54, [44, 39, 85, 38, 89, 10, 60], ⟨26, true, (60059/250000)⟩⟩, ⟨.polynomial 55, [8, 40, 76, 39, 90, 18, 61], ⟨56, true, (202789/1000000)⟩⟩, ⟨.polynomial 56, [9, 81, 32, 40, 90, 20, 61], ⟨47, true, (15473/100000)⟩⟩, ⟨.polynomial 63, [1, 82, 39, 41, 91, 42, 62], ⟨67, true, (123603/1000000)⟩⟩, ⟨.polynomial 64, [21, 93, 19, 12, 42, 79, 70], ⟨146, true, (5533/31250)⟩⟩, ⟨.polynomial 22, [49, 9, 25, 93, 96, 35, 70], ⟨257, true, (49623/250000)⟩⟩]
def state50 : List Endpoint := [⟨257, true, (49623/250000)⟩, ⟨146, true, (5533/31250)⟩, ⟨67, true, (123603/1000000)⟩, ⟨47, true, (15473/100000)⟩, ⟨56, true, (202789/1000000)⟩, ⟨26, true, (60059/250000)⟩, ⟨147, true, (158081/1000000)⟩, ⟨367, true, (42923/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨257, true, (49623/250000)⟩, ⟨146, true, (5533/31250)⟩, ⟨67, true, (123603/1000000)⟩, ⟨47, true, (15473/100000)⟩, ⟨56, true, (202789/1000000)⟩, ⟨26, true, (60059/250000)⟩, ⟨147, true, (158081/1000000)⟩, ⟨367, true, (42923/250000)⟩, ⟨237, true, (22767/125000)⟩, ⟨127, true, (4913/40000)⟩, ⟨157, true, (84659/500000)⟩, ⟨149, true, (713/6250)⟩, ⟨129, true, (50559/500000)⟩, ⟨346, true, (125127/1000000)⟩, ⟨236, true, (170699/1000000)⟩, ⟨123, true, (239229/1000000)⟩, ⟨478, true, (326163/1000000)⟩, ⟨14, true, (2781/6250)⟩, ⟨135, true, (742359/1000000)⟩, ⟨249, true, (361187/500000)⟩, ⟨169, true, (68131/500000)⟩, ⟨36, true, (155299/500000)⟩, ⟨17, true, (66453/500000)⟩, ⟨579, true, (167133/1000000)⟩, ⟨457, true, (3253/25000)⟩, ⟨247, true, (377931/1000000)⟩, ⟨467, true, (104803/1000000)⟩, ⟨267, true, (85627/500000)⟩, ⟨567, true, (142509/1000000)⟩, ⟨126, false, (151683/250000)⟩, ⟨24, true, (424221/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 22, 23, 25, 28, 31, 34, 35, 36, 39, 40, 41, 42, 46, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [25, 20, 57, 1, 19, 45, 29], ⟨479, true, (222741/1000000)⟩⟩, ⟨.polynomial 25, [12, 28, 13, 27, 20, 46, 37], ⟨679, true, (111027/1000000)⟩⟩, ⟨.polynomial 57, [32, 46, 19, 59, 67, 1, 38], ⟨79, true, (115857/1000000)⟩⟩, ⟨.polynomial 28, [8, 66, 62], ⟨24, true, (106559/250000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (30833/62500)⟩⟩, ⟨.polynomial 31, [67, 27, 15], ⟨15, true, (49403/125000)⟩⟩, ⟨.polynomial 58, [68, 3, 29], ⟨59, true, (37599/100000)⟩⟩, ⟨.polynomial 65, [29, 9, 52], ⟨16, true, (349509/1000000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (349509/1000000)⟩, ⟨59, true, (37599/100000)⟩, ⟨15, true, (49403/125000)⟩, ⟨49, true, (30833/62500)⟩, ⟨24, true, (106559/250000)⟩, ⟨79, true, (115857/1000000)⟩, ⟨679, true, (111027/1000000)⟩, ⟨479, true, (222741/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 32, [22, 66, 62], ⟨235, true, (356699/1000000)⟩⟩, ⟨.polynomial 33, [17, 66, 60], ⟨239, true, (46017/125000)⟩⟩, ⟨.polynomial 66, [46, 69, 11], ⟨126, false, (606439/1000000)⟩⟩, ⟨.polynomial 34, [11, 68, 34], ⟨259, true, (3669/8000)⟩⟩, ⟨.polynomial 35, [21, 39, 57], ⟨126, true, (387079/1000000)⟩⟩, ⟨.polynomial 36, [47, 66, 19], ⟨347, false, (312707/500000)⟩⟩, ⟨.polynomial 37, [27, 21, 40], ⟨347, true, (200811/500000)⟩⟩, ⟨.polynomial 38, [69, 22, 43], ⟨357, true, (407201/1000000)⟩⟩]
def state52 : List Endpoint := [⟨357, true, (407201/1000000)⟩, ⟨347, true, (200811/500000)⟩, ⟨347, false, (312707/500000)⟩, ⟨126, true, (387079/1000000)⟩, ⟨259, true, (3669/8000)⟩, ⟨126, false, (606439/1000000)⟩, ⟨239, true, (46017/125000)⟩, ⟨235, true, (356699/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [69, 23, 61], ⟨136, true, (89423/250000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (49403/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [60, 77, 81, 23, 0, 33, 52], ⟨136, false, (16789/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 78, 82, 24, 12, 7, 66], ⟨569, true, (37033/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [61, 33, 83, 41, 82, 4, 44], ⟨567, true, (142647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 31, 43, 83, 26, 79, 8], ⟨267, true, (172211/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 32, 44, 84, 85, 71, 23], ⟨467, true, (26211/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 46, 20, 85, 19, 83, 42], ⟨247, true, (378761/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (378761/1000000)⟩, ⟨467, true, (26211/250000)⟩, ⟨267, true, (172211/1000000)⟩, ⟨567, true, (142647/1000000)⟩, ⟨569, true, (37033/200000)⟩, ⟨136, false, (16789/31250)⟩, ⟨13, true, (49403/125000)⟩, ⟨136, true, (89423/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 25, 11, 83, 59, 36], ⟨269, false, (595709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [60, 24, 82, 1, 60], ⟨479, false, (202367/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 71, 4, 35, 86, 76, 75], ⟨457, true, (65093/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 72, 5, 36, 15, 73, 7], ⟨579, true, (20967/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 26, 85, 6, 93, 20, 89], ⟨17, true, (26609/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [63, 35, 82, 14, 85, 62], ⟨357, false, (612309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 37, 43, 48, 80, 40], ⟨156, true, (47283/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [64, 0, 14, 85, 95, 13], ⟨36, true, (310881/1000000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (310881/1000000)⟩, ⟨156, true, (47283/200000)⟩, ⟨357, false, (612309/1000000)⟩, ⟨17, true, (26609/200000)⟩, ⟨579, true, (20967/125000)⟩, ⟨457, true, (65093/500000)⟩, ⟨479, false, (202367/500000)⟩, ⟨269, false, (595709/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [65, 1, 15, 86, 23, 47], ⟨236, true, (3419/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 40, 87, 88, 81, 49], ⟨468, true, (128413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 13, 41, 88, 86, 80, 78], ⟨169, true, (136331/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 80, 42, 88, 53, 4], ⟨157, true, (16943/100000)⟩⟩, ⟨.polynomial 42, [13, 81], ⟨124, true, (352347/500000)⟩⟩, ⟨.polynomial 43, [14, 35], ⟨249, true, (722721/1000000)⟩⟩, ⟨.polynomial 44, [15, 83], ⟨134, true, (352347/500000)⟩⟩, ⟨.polynomial 45, [18, 84], ⟨135, true, (742497/1000000)⟩⟩]
def state55 : List Endpoint := [⟨135, true, (742497/1000000)⟩, ⟨134, true, (352347/500000)⟩, ⟨249, true, (722721/1000000)⟩, ⟨124, true, (352347/500000)⟩, ⟨157, true, (16943/100000)⟩, ⟨169, true, (136331/1000000)⟩, ⟨468, true, (128413/1000000)⟩, ⟨236, true, (3419/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨135, true, (742497/1000000)⟩, ⟨134, true, (352347/500000)⟩, ⟨249, true, (722721/1000000)⟩, ⟨124, true, (352347/500000)⟩, ⟨157, true, (16943/100000)⟩, ⟨169, true, (136331/1000000)⟩, ⟨468, true, (128413/1000000)⟩, ⟨236, true, (3419/20000)⟩, ⟨36, true, (310881/1000000)⟩, ⟨156, true, (47283/200000)⟩, ⟨17, true, (26609/200000)⟩, ⟨579, true, (20967/125000)⟩, ⟨457, true, (65093/500000)⟩, ⟨479, false, (202367/500000)⟩, ⟨269, false, (595709/1000000)⟩, ⟨247, true, (378761/1000000)⟩, ⟨467, true, (26211/250000)⟩, ⟨267, true, (172211/1000000)⟩, ⟨567, true, (142647/1000000)⟩, ⟨136, false, (16789/31250)⟩, ⟨13, true, (49403/125000)⟩, ⟨136, true, (89423/250000)⟩, ⟨126, false, (606439/1000000)⟩, ⟨239, true, (46017/125000)⟩, ⟨49, true, (30833/62500)⟩, ⟨24, true, (106559/250000)⟩, ⟨257, true, (49623/250000)⟩, ⟨146, true, (5533/31250)⟩, ⟨47, true, (15473/100000)⟩, ⟨56, true, (202789/1000000)⟩, ⟨147, true, (158081/1000000)⟩, ⟨127, true, (4913/40000)⟩, ⟨149, true, (713/6250)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 29, 30, 35, 36, 40, 41, 43, 44, 46, 49, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 46, [28, 10, 30], ⟨14, true, (13933/31250)⟩⟩, ⟨.polynomial 60, [65, 11, 5], ⟨15, true, (15819/40000)⟩⟩, ⟨.polynomial 48, [9, 62, 58], ⟨235, true, (7139/20000)⟩⟩, ⟨.polynomial 68, [29, 34, 7], ⟨125, true, (490747/1000000)⟩⟩, ⟨.polynomial 49, [20, 10, 49], ⟨478, true, (326257/1000000)⟩⟩, ⟨.polynomial 50, [30, 1, 72, 67, 43], ⟨25, true, (268251/1000000)⟩⟩, ⟨.polynomial 51, [74, 6, 26, 3, 48], ⟨123, true, (29967/125000)⟩⟩, ⟨.polynomial 52, [4, 28, 0, 63, 42], ⟨236, true, (85553/500000)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (85553/500000)⟩, ⟨123, true, (29967/125000)⟩, ⟨25, true, (268251/1000000)⟩, ⟨478, true, (326257/1000000)⟩, ⟨125, true, (490747/1000000)⟩, ⟨235, true, (7139/20000)⟩, ⟨15, true, (15819/40000)⟩, ⟨14, true, (13933/31250)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [66, 29, 9, 64, 43], ⟨346, true, (125173/1000000)⟩⟩, ⟨.polynomial 70, [34, 58, 33, 71, 46], ⟨45, true, (101129/500000)⟩⟩, ⟨.polynomial 9, [77, 42, 73, 13, 51], ⟨129, true, (809/8000)⟩⟩, ⟨.polynomial 11, [12, 59, 65, 63, 46], ⟨149, true, (28521/250000)⟩⟩, ⟨.polynomial 13, [12, 59, 67, 21, 31], ⟨157, true, (169453/1000000)⟩⟩, ⟨.polynomial 69, [28, 59, 72, 43, 26], ⟨127, true, (24671/200000)⟩⟩, ⟨.polynomial 16, [67, 8, 73, 80, 37, 78, 53], ⟨237, true, (182539/1000000)⟩⟩, ⟨.polynomial 17, [36, 79, 62, 81, 70, 44, 55], ⟨367, true, (171843/1000000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (171843/1000000)⟩, ⟨237, true, (182539/1000000)⟩, ⟨127, true, (24671/200000)⟩, ⟨157, true, (169453/1000000)⟩, ⟨149, true, (28521/250000)⟩, ⟨129, true, (809/8000)⟩, ⟨45, true, (101129/500000)⟩, ⟨346, true, (125173/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [43, 75, 63, 18, 32, 5, 30], ⟨147, true, (158267/1000000)⟩⟩, ⟨.polynomial 54, [42, 38, 78, 37, 82, 10, 53], ⟨26, true, (60329/250000)⟩⟩, ⟨.polynomial 55, [8, 39, 69, 38, 83, 18, 54], ⟨56, true, (203257/1000000)⟩⟩, ⟨.polynomial 56, [9, 74, 31, 39, 83, 20, 54], ⟨47, true, (77467/500000)⟩⟩, ⟨.polynomial 63, [1, 75, 38, 40, 84, 41, 55], ⟨67, true, (387/3125)⟩⟩, ⟨.polynomial 64, [21, 86, 19, 12, 41, 72, 63], ⟨146, true, (35439/200000)⟩⟩, ⟨.polynomial 22, [47, 9, 25, 86, 89, 34, 63], ⟨257, true, (99517/500000)⟩⟩, ⟨.polynomial 23, [38, 28, 82, 1, 25, 70, 45], ⟨479, true, (223153/1000000)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (223153/1000000)⟩, ⟨257, true, (99517/500000)⟩, ⟨146, true, (35439/200000)⟩, ⟨67, true, (387/3125)⟩, ⟨47, true, (77467/500000)⟩, ⟨56, true, (203257/1000000)⟩, ⟨26, true, (60329/250000)⟩, ⟨147, true, (158267/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 25, [12, 41, 13, 40, 26, 71, 62], ⟨679, true, (22239/200000)⟩⟩, ⟨.polynomial 57, [50, 71, 24, 84, 92, 1, 63], ⟨79, true, (11621/100000)⟩⟩, ⟨.polynomial 28, [8, 91, 87], ⟨24, true, (106829/250000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (494297/1000000)⟩⟩, ⟨.polynomial 31, [92, 38, 15], ⟨15, true, (197749/500000)⟩⟩, ⟨.polynomial 65, [39, 8, 76], ⟨16, true, (69977/200000)⟩⟩, ⟨.polynomial 32, [22, 90, 86], ⟨235, true, (178553/500000)⟩⟩, ⟨.polynomial 33, [16, 90, 84], ⟨239, true, (368539/1000000)⟩⟩]
def state59 : List Endpoint := [⟨239, true, (368539/1000000)⟩, ⟨235, true, (178553/500000)⟩, ⟨16, true, (69977/200000)⟩, ⟨15, true, (197749/500000)⟩, ⟨49, true, (494297/1000000)⟩, ⟨24, true, (106829/250000)⟩, ⟨79, true, (11621/100000)⟩, ⟨679, true, (22239/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨239, true, (368539/1000000)⟩, ⟨235, true, (178553/500000)⟩, ⟨16, true, (69977/200000)⟩, ⟨15, true, (197749/500000)⟩, ⟨49, true, (494297/1000000)⟩, ⟨24, true, (106829/250000)⟩, ⟨79, true, (11621/100000)⟩, ⟨679, true, (22239/200000)⟩, ⟨479, true, (223153/1000000)⟩, ⟨257, true, (99517/500000)⟩, ⟨146, true, (35439/200000)⟩, ⟨56, true, (203257/1000000)⟩, ⟨26, true, (60329/250000)⟩, ⟨147, true, (158267/1000000)⟩, ⟨367, true, (171843/1000000)⟩, ⟨127, true, (24671/200000)⟩, ⟨157, true, (169453/1000000)⟩, ⟨149, true, (28521/250000)⟩, ⟨129, true, (809/8000)⟩, ⟨346, true, (125173/1000000)⟩, ⟨123, true, (29967/125000)⟩, ⟨478, true, (326257/1000000)⟩, ⟨135, true, (742497/1000000)⟩, ⟨249, true, (722721/1000000)⟩, ⟨36, true, (310881/1000000)⟩, ⟨17, true, (26609/200000)⟩, ⟨579, true, (20967/125000)⟩, ⟨457, true, (65093/500000)⟩, ⟨467, true, (26211/250000)⟩, ⟨267, true, (172211/1000000)⟩, ⟨567, true, (142647/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 32, 34, 40, 42, 43, 44, 48, 49, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [36, 59, 10], ⟨126, false, (6063/10000)⟩⟩, ⟨.polynomial 35, [16, 30, 46], ⟨126, true, (194283/500000)⟩⟩, ⟨.polynomial 36, [36, 55, 15], ⟨347, false, (156307/250000)⟩⟩, ⟨.polynomial 37, [22, 17, 31], ⟨347, true, (20093/50000)⟩⟩, ⟨.polynomial 38, [58, 18, 34], ⟨357, true, (40749/100000)⟩⟩, ⟨.polynomial 39, [58, 19, 50], ⟨136, true, (357843/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (197749/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [49, 66, 70, 19, 0, 27, 41], ⟨136, false, (537137/1000000)⟩⟩]
def state60 : List Endpoint := [⟨136, false, (537137/1000000)⟩, ⟨13, true, (197749/500000)⟩, ⟨136, true, (357843/1000000)⟩, ⟨357, true, (40749/100000)⟩, ⟨347, true, (20093/50000)⟩, ⟨347, false, (156307/250000)⟩, ⟨126, true, (194283/500000)⟩, ⟨126, false, (6063/10000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 27, 71, 32, 70, 3, 35], ⟨567, true, (142717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 25, 34, 71, 21, 67, 7], ⟨267, true, (21591/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 26, 35, 72, 73, 59, 20], ⟨467, true, (3277/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 37, 17, 73, 16, 71, 34], ⟨247, true, (379219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [48, 22, 10, 71, 47, 30], ⟨269, false, (59557/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [48, 21, 70, 1, 48], ⟨479, false, (101069/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [13, 59, 4, 29, 74, 64, 63], ⟨457, true, (130221/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 22, 72, 5, 80, 17, 76], ⟨17, true, (133113/1000000)⟩⟩]
def state61 : List Endpoint := [⟨17, true, (133113/1000000)⟩, ⟨457, true, (130221/1000000)⟩, ⟨479, false, (101069/250000)⟩, ⟨269, false, (59557/100000)⟩, ⟨247, true, (379219/1000000)⟩, ⟨467, true, (3277/31250)⟩, ⟨267, true, (21591/125000)⟩, ⟨567, true, (142717/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [50, 29, 69, 12, 72, 49], ⟨357, false, (612123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 6, 31, 36, 39, 67, 33], ⟨156, true, (118261/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 0, 12, 72, 82, 11], ⟨36, true, (19439/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 1, 13, 73, 20, 39], ⟨236, true, (171231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 11, 34, 74, 75, 68, 41], ⟨468, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 66, 35, 74, 43, 3], ⟨157, true, (169507/1000000)⟩⟩, ⟨.polynomial 42, [11, 67], ⟨124, true, (352357/500000)⟩⟩, ⟨.polynomial 43, [12, 30], ⟨249, true, (722909/1000000)⟩⟩]
def state62 : List Endpoint := [⟨249, true, (722909/1000000)⟩, ⟨124, true, (352357/500000)⟩, ⟨157, true, (169507/1000000)⟩, ⟨468, true, (64219/500000)⟩, ⟨236, true, (171231/1000000)⟩, ⟨36, true, (19439/62500)⟩, ⟨156, true, (118261/500000)⟩, ⟨357, false, (612123/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 44, [13, 69], ⟨134, true, (352357/500000)⟩⟩, ⟨.polynomial 45, [16, 70], ⟨135, true, (742567/1000000)⟩⟩, ⟨.polynomial 60, [88, 10, 4], ⟨15, true, (19781/50000)⟩⟩, ⟨.polynomial 48, [7, 85, 81], ⟨235, true, (357231/1000000)⟩⟩, ⟨.polynomial 68, [37, 43, 6], ⟨125, true, (61487/125000)⟩⟩, ⟨.polynomial 49, [18, 8, 72], ⟨478, true, (163151/500000)⟩⟩, ⟨.polynomial 50, [35, 1, 95, 90, 66], ⟨25, true, (33677/125000)⟩⟩, ⟨.polynomial 51, [97, 5, 24, 3, 71], ⟨123, true, (119991/500000)⟩⟩]
def state63 : List Endpoint := [⟨123, true, (119991/500000)⟩, ⟨25, true, (33677/125000)⟩, ⟨478, true, (163151/500000)⟩, ⟨125, true, (61487/125000)⟩, ⟨235, true, (357231/1000000)⟩, ⟨15, true, (19781/50000)⟩, ⟨135, true, (742567/1000000)⟩, ⟨134, true, (352357/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨123, true, (119991/500000)⟩, ⟨25, true, (33677/125000)⟩, ⟨478, true, (163151/500000)⟩, ⟨15, true, (19781/50000)⟩, ⟨135, true, (742567/1000000)⟩, ⟨134, true, (352357/500000)⟩, ⟨249, true, (722909/1000000)⟩, ⟨124, true, (352357/500000)⟩, ⟨36, true, (19439/62500)⟩, ⟨156, true, (118261/500000)⟩, ⟨17, true, (133113/1000000)⟩, ⟨457, true, (130221/1000000)⟩, ⟨479, false, (101069/250000)⟩, ⟨269, false, (59557/100000)⟩, ⟨247, true, (379219/1000000)⟩, ⟨467, true, (3277/31250)⟩, ⟨267, true, (21591/125000)⟩, ⟨567, true, (142717/1000000)⟩, ⟨136, false, (537137/1000000)⟩, ⟨13, true, (197749/500000)⟩, ⟨136, true, (357843/1000000)⟩, ⟨239, true, (368539/1000000)⟩, ⟨49, true, (494297/1000000)⟩, ⟨24, true, (106829/250000)⟩, ⟨146, true, (35439/200000)⟩, ⟨56, true, (203257/1000000)⟩, ⟨147, true, (158267/1000000)⟩, ⟨149, true, (28521/250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51710994463/63001000000)⟩, ⟨24, false, (641703462979/980468750000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 5, 6, 7, 8, 9, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 36, 37, 42, 43, 45, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 7, [53, 20, 5, 51, 30], ⟨346, true, (31299/250000)⟩⟩, ⟨.polynomial 70, [24, 45, 23, 58, 33], ⟨45, true, (202681/1000000)⟩⟩, ⟨.polynomial 9, [64, 29, 60, 9, 38], ⟨129, true, (12641/125000)⟩⟩, ⟨.polynomial 11, [8, 46, 52, 50, 33], ⟨149, true, (57043/500000)⟩⟩, ⟨.polynomial 13, [8, 46, 54, 13, 22], ⟨157, true, (169519/1000000)⟩⟩, ⟨.polynomial 69, [19, 46, 59, 31, 17], ⟨127, true, (123643/1000000)⟩⟩, ⟨.polynomial 16, [54, 7, 60, 67, 27, 65, 40], ⟨237, true, (4569/25000)⟩⟩, ⟨.polynomial 17, [27, 66, 49, 68, 57, 32, 42], ⟨367, true, (17193/100000)⟩⟩]
def state64 : List Endpoint := [⟨367, true, (17193/100000)⟩, ⟨237, true, (4569/25000)⟩, ⟨127, true, (123643/1000000)⟩, ⟨157, true, (169519/1000000)⟩, ⟨149, true, (57043/500000)⟩, ⟨129, true, (12641/125000)⟩, ⟨45, true, (202681/1000000)⟩, ⟨346, true, (31299/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [32, 62, 50, 14, 23, 5, 21], ⟨147, true, (158359/1000000)⟩⟩, ⟨.polynomial 54, [32, 29, 65, 28, 69, 9, 40], ⟨26, true, (120943/500000)⟩⟩, ⟨.polynomial 55, [8, 30, 56, 29, 70, 14, 41], ⟨56, true, (203501/1000000)⟩⟩, ⟨.polynomial 63, [0, 61, 28, 30, 70, 31, 41], ⟨67, true, (61979/500000)⟩⟩, ⟨.polynomial 64, [16, 72, 15, 11, 31, 58, 49], ⟨146, true, (177263/1000000)⟩⟩, ⟨.polynomial 22, [36, 8, 20, 72, 75, 24, 49], ⟨257, true, (99661/500000)⟩⟩, ⟨.polynomial 25, [10, 30, 11, 29, 20, 56, 47], ⟨679, true, (22257/200000)⟩⟩, ⟨.polynomial 28, [5, 75, 71], ⟨24, true, (213943/500000)⟩⟩]
def state65 : List Endpoint := [⟨24, true, (213943/500000)⟩, ⟨679, true, (22257/200000)⟩, ⟨257, true, (99661/500000)⟩, ⟨146, true, (177263/1000000)⟩, ⟨67, true, (61979/500000)⟩, ⟨56, true, (203501/1000000)⟩, ⟨26, true, (120943/500000)⟩, ⟨147, true, (158359/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 31, [75, 26, 11], ⟨15, true, (24727/62500)⟩⟩, ⟨.polynomial 65, [27, 5, 59], ⟨16, true, (350071/1000000)⟩⟩, ⟨.polynomial 33, [11, 72, 66], ⟨239, true, (9219/25000)⟩⟩, ⟨.polynomial 35, [13, 35, 61], ⟨126, true, (389371/1000000)⟩⟩, ⟨.polynomial 36, [51, 70, 11], ⟨347, false, (39071/62500)⟩⟩, ⟨.polynomial 37, [20, 13, 36], ⟨347, true, (40199/100000)⟩⟩, ⟨.polynomial 38, [73, 14, 39], ⟨357, true, (407647/1000000)⟩⟩, ⟨.polynomial 39, [73, 15, 65], ⟨136, true, (35793/100000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (35793/100000)⟩, ⟨357, true, (407647/1000000)⟩, ⟨347, true, (40199/100000)⟩, ⟨347, false, (39071/62500)⟩, ⟨126, true, (389371/1000000)⟩, ⟨239, true, (9219/25000)⟩, ⟨16, true, (350071/1000000)⟩, ⟨15, true, (24727/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [7], ⟨13, true, (24727/62500)⟩⟩, ⟨.polynomial 59, [30], ⟨145, false, (147643/500000)⟩⟩, ⟨.polynomial 71, [30], ⟨345, false, (257433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 83, 87, 17, 2, 27, 58], ⟨136, false, (537083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 27, 88, 36, 87, 5, 39], ⟨567, true, (28551/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 24, 39, 88, 19, 84, 9], ⟨267, true, (173003/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 25, 40, 89, 90, 76, 17], ⟨467, true, (104873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [64, 18, 11, 87, 63, 28], ⟨269, false, (595501/1000000)⟩⟩]
def state67 : List Endpoint := [⟨269, false, (595501/1000000)⟩, ⟨467, true, (104873/1000000)⟩, ⟨267, true, (173003/1000000)⟩, ⟨567, true, (28551/200000)⟩, ⟨136, false, (537083/1000000)⟩, ⟨345, false, (257433/1000000)⟩, ⟨145, false, (147643/500000)⟩, ⟨13, true, (24727/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨269, false, (595501/1000000)⟩, ⟨467, true, (104873/1000000)⟩, ⟨267, true, (173003/1000000)⟩, ⟨567, true, (28551/200000)⟩, ⟨136, false, (537083/1000000)⟩, ⟨345, false, (257433/1000000)⟩, ⟨145, false, (147643/500000)⟩, ⟨136, true, (35793/100000)⟩, ⟨347, true, (40199/100000)⟩, ⟨347, false, (39071/62500)⟩, ⟨239, true, (9219/25000)⟩, ⟨16, true, (350071/1000000)⟩, ⟨24, true, (213943/500000)⟩, ⟨679, true, (22257/200000)⟩, ⟨257, true, (99661/500000)⟩, ⟨56, true, (203501/1000000)⟩, ⟨147, true, (158359/1000000)⟩, ⟨367, true, (17193/100000)⟩, ⟨127, true, (123643/1000000)⟩, ⟨157, true, (169519/1000000)⟩, ⟨149, true, (57043/500000)⟩, ⟨346, true, (31299/250000)⟩, ⟨478, true, (163151/500000)⟩, ⟨135, true, (742567/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23, 24, 26, 27, 28, 31, 34, 36, 60, 61, 62, 63, 65, 66, 67, 68, 72, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 13, 43, 2, 49, 11, 45], ⟨17, true, (133147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [28, 17, 40, 9, 43, 27], ⟨357, false, (612031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 3, 19, 23, 25, 38, 21], ⟨156, true, (118287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 6, 20, 43, 44, 38, 25], ⟨468, true, (2569/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 37, 21, 43, 27, 1], ⟨157, true, (33909/200000)⟩⟩, ⟨.polynomial 42, [6, 38], ⟨124, true, (704723/1000000)⟩⟩, ⟨.polynomial 43, [7, 19], ⟨249, true, (11297/15625)⟩⟩, ⟨.polynomial 44, [8, 40], ⟨134, true, (704723/1000000)⟩⟩]
def state68 : List Endpoint := [⟨134, true, (704723/1000000)⟩, ⟨249, true, (11297/15625)⟩, ⟨124, true, (704723/1000000)⟩, ⟨157, true, (33909/200000)⟩, ⟨468, true, (2569/20000)⟩, ⟨156, true, (118287/500000)⟩, ⟨357, false, (612031/1000000)⟩, ⟨17, true, (133147/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 45, [11, 41], ⟨135, true, (148521/200000)⟩⟩, ⟨.polynomial 68, [23, 27, 4], ⟨125, true, (49251/100000)⟩⟩, ⟨.polynomial 49, [11, 6, 42], ⟨478, true, (326323/1000000)⟩⟩, ⟨.polynomial 50, [23, 1, 60, 55, 39], ⟨25, true, (67509/250000)⟩⟩, ⟨.polynomial 72, [17, 36, 53, 48, 4], ⟨458, false, (129383/500000)⟩⟩, ⟨.polynomial 73, [38, 19, 55, 47, 4], ⟨459, false, (70987/250000)⟩⟩, ⟨.polynomial 9, [63, 34, 59, 8, 45], ⟨129, true, (101129/1000000)⟩⟩, ⟨.polynomial 11, [7, 49, 53, 51, 41], ⟨149, true, (114087/1000000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (114087/1000000)⟩, ⟨129, true, (101129/1000000)⟩, ⟨459, false, (70987/250000)⟩, ⟨458, false, (129383/500000)⟩, ⟨25, true, (67509/250000)⟩, ⟨478, true, (326323/1000000)⟩, ⟨125, true, (49251/100000)⟩, ⟨135, true, (148521/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨149, true, (114087/1000000)⟩, ⟨129, true, (101129/1000000)⟩, ⟨459, false, (70987/250000)⟩, ⟨458, false, (129383/500000)⟩, ⟨25, true, (67509/250000)⟩, ⟨478, true, (326323/1000000)⟩, ⟨135, true, (148521/200000)⟩, ⟨134, true, (704723/1000000)⟩, ⟨249, true, (11297/15625)⟩, ⟨156, true, (118287/500000)⟩, ⟨17, true, (133147/1000000)⟩, ⟨467, true, (104873/1000000)⟩, ⟨267, true, (173003/1000000)⟩, ⟨567, true, (28551/200000)⟩, ⟨136, false, (537083/1000000)⟩, ⟨136, true, (35793/100000)⟩, ⟨239, true, (9219/25000)⟩, ⟨56, true, (203501/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (659031/1000000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 15, 17, 18, 19, 20, 23, 26, 31, 44, 45, 46, 49, 50, 53, 55, 56, 57, 59, 62, 63, 64] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 13, [6, 21, 24, 9, 14], ⟨157, true, (10597/62500)⟩⟩, ⟨.polynomial 16, [24, 5, 28, 31, 17, 29, 20], ⟨237, true, (91439/500000)⟩⟩, ⟨.polynomial 17, [17, 30, 23, 32, 26, 19, 22], ⟨367, true, (21497/125000)⟩⟩, ⟨.polynomial 25, [3, 15, 4, 14, 11, 24, 21], ⟨679, true, (111333/1000000)⟩⟩, ⟨.polynomial 31, [32, 14, 3], ⟨15, true, (395699/1000000)⟩⟩, ⟨.polynomial 33, [3, 32, 28], ⟨239, true, (184439/500000)⟩⟩, ⟨.polynomial 74, [18, 33, 2], ⟨269, true, (47167/125000)⟩⟩, ⟨.polynomial 38, [32, 4, 20], ⟨357, true, (407731/1000000)⟩⟩]
def state70 : List Endpoint := [⟨357, true, (407731/1000000)⟩, ⟨269, true, (47167/125000)⟩, ⟨239, true, (184439/500000)⟩, ⟨15, true, (395699/1000000)⟩, ⟨679, true, (111333/1000000)⟩, ⟨367, true, (21497/125000)⟩, ⟨237, true, (91439/500000)⟩, ⟨157, true, (10597/62500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 39, [32, 5, 29], ⟨136, true, (44747/125000)⟩⟩, ⟨.polynomial 41, [4], ⟨13, true, (395699/1000000)⟩⟩, ⟨.polynomial 59, [17], ⟨145, false, (295277/1000000)⟩⟩, ⟨.polynomial 71, [17], ⟨345, false, (51479/200000)⟩⟩]
def state71 : List Endpoint := [⟨345, false, (51479/200000)⟩, ⟨145, false, (295277/1000000)⟩, ⟨13, true, (395699/1000000)⟩, ⟨136, true, (44747/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-395699/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-184439/500000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-11297/15625),[])]
def factor3 : Polynomial := [((-148521/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-704723/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-704723/1000000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-44747/125000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-326323/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-47167/125000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-407731/1000000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[10]), ((-417117/500000),[])]
def factor14 : Polynomial := [(1,[13]), ((-202263/250000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (395699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((395699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (184439/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((184439/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (11297/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((11297/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (51479/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((51479/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (704723/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((704723/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (295277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((295277/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (44747/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((44747/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (326323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((326323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (47167/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((47167/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (407731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((407731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (129383/500000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((129383/500000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (70987/250000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((70987/250000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(212519/500000)), ((31/251),(507617/1000000)), ((131819/200000),(220/251)), ((61587/100000),(220/251)), ((131819/200000),(220/251)), ((61587/100000),(220/251)), ((500841/1000000),(156699/200000)), ((377699/1000000),(85719/125000)), ((43301/200000),(117191/250000)), ((89223/200000),(705087/1000000)), ((417117/500000),1), ((31/251),(229999/500000)), ((31/251),(14909/40000)), ((202263/250000),1)]

def box0 : Box := [((31/251),(212519/500000)), ((31/251),(507617/1000000)), ((659031/1000000),(220/251)), ((61587/100000),(220/251)), ((329539/500000),(220/251)), ((30791/50000),(220/251)), ((62573/125000),(156699/200000)), ((377651/1000000),(685857/1000000)), ((43301/200000),(29301/62500)), ((89223/200000),(176279/250000)), ((4171/5000),1), ((31/251),(229999/500000)), ((31/251),(74549/200000)), ((161803/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(212519/500000)⟩, ⟨1,1,false,(507617/1000000)⟩, ⟨2,12,false,(74549/200000)⟩, ⟨3,4,true,(329539/500000)⟩, ⟨4,3,true,(153963/250000)⟩, ⟨5,3,true,(61587/100000)⟩, ⟨6,7,true,(377651/1000000)⟩, ⟨7,11,false,(229999/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(212519/500000)), ((31/251),(507617/1000000)), ((329539/500000),(220/251)), ((61587/100000),(220/251)), ((329539/500000),(220/251)), ((61587/100000),(220/251)), ((500841/1000000),(156699/200000)), ((377651/1000000),(85719/125000)), ((43301/200000),(117191/250000)), ((89223/200000),(176279/250000)), ((417117/500000),1), ((31/251),(229999/500000)), ((31/251),(14909/40000)), ((202263/250000),1)]
def cutGroup1 : List Cut := [⟨8,7,false,(85719/125000)⟩, ⟨9,6,true,(500841/1000000)⟩, ⟨10,8,false,(117191/250000)⟩, ⟨11,5,true,(61587/100000)⟩, ⟨12,2,true,(329539/500000)⟩, ⟨13,10,true,(417117/500000)⟩, ⟨14,13,true,(202263/250000)⟩, ⟨2,12,false,(14909/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨3,4,true,(131819/200000)⟩, ⟨6,7,true,(377687/1000000)⟩, ⟨15,9,false,(705087/1000000)⟩, ⟨12,2,true,(131819/200000)⟩, ⟨6,7,true,(377699/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmppmppp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmpppm
