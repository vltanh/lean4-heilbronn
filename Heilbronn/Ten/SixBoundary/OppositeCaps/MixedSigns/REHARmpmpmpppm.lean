module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpmppp

/-! The scalar contradiction of the HA/RE route Rmpmpmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpppm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,7,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-209451672309/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-211009359/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7238810937/80320000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-21966444077847/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((5549269/196878125))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-158343657593/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-90538414267/1960937500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2675033363/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-20624393521/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3631952377/80320000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-808920413283/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2849157881/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((722849092108871/7875125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (41834002397/63001000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨37, false, (5972380859/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (11331257379/50000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (418025483/3937562500)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (943419829/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (46820385060559/125500000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5523171761/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (41834002397/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((41834002397/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2070292279/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2070292279/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51553724891/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51553724891/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51866412157/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51866412157/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25977328239/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25977328239/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (40696689370189/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((40696689370189/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2070292279/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2070292279/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (11331257379/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-11331257379/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (418025483/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-418025483/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (137930999/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-137930999/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27423983/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27423983/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (943419829/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-943419829/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (557225859589/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-557225859589/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (46820385060559/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-46820385060559/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5523171761/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5523171761/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (-1,[57, 458]), (1,[58, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 74, 35], ⟨45, true, (292163/1000000)⟩⟩, ⟨.polynomial 1, [88, 73, 86, 79, 22], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [83, 76, 82, 79, 20], ⟨36, true, (153013/1000000)⟩⟩, ⟨.polynomial 3, [80, 75, 79, 77, 21], ⟨68, true, (34881/250000)⟩⟩, ⟨.polynomial 4, [91, 45, 84, 65, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [68, 50, 66, 52, 17], ⟨138, true, (116293/1000000)⟩⟩, ⟨.polynomial 6, [85, 33, 74, 50, 20], ⟨139, true, (29187/250000)⟩⟩, ⟨.polynomial 7, [67, 46, 61, 54, 17], ⟨146, true, (77749/500000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (77749/500000)⟩, ⟨139, true, (29187/250000)⟩, ⟨138, true, (116293/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (34881/250000)⟩, ⟨36, true, (153013/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨45, true, (292163/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 44, 73, 50, 27], ⟨579, true, (109483/1000000)⟩⟩, ⟨.polynomial 9, [4, 42, 81, 54, 25], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 10, [73, 87, 49, 96, 64, 91, 27], ⟨236, true, (102191/1000000)⟩⟩, ⟨.polynomial 11, [50, 86, 36, 92, 4, 88, 28], ⟨369, true, (18991/200000)⟩⟩, ⟨.polynomial 12, [36, 76, 49, 72, 6, 71, 20], ⟨137, true, (6711/50000)⟩⟩, ⟨.polynomial 13, [12, 63, 46, 95, 85, 72, 29], ⟨257, true, (26657/200000)⟩⟩, ⟨.polynomial 14, [62, 12, 13, 75, 94, 72, 36], ⟨258, true, (284283/1000000)⟩⟩, ⟨.polynomial 15, [59, 66, 54, 70, 58, 67, 24], ⟨156, true, (34197/250000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (34197/250000)⟩, ⟨258, true, (284283/1000000)⟩, ⟨257, true, (26657/200000)⟩, ⟨137, true, (6711/50000)⟩, ⟨369, true, (18991/200000)⟩, ⟨236, true, (102191/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (109483/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 6, 40, 96, 85, 58, 20], ⟨78, true, (26869/200000)⟩⟩, ⟨.polynomial 17, [77, 59, 70, 65, 76, 61, 28], ⟨147, true, (91227/500000)⟩⟩, ⟨.polynomial 18, [77, 58, 67, 66, 75, 60, 29], ⟨479, true, (11721/100000)⟩⟩, ⟨.polynomial 19, [105, 58, 96, 82, 102, 66, 39], ⟨246, true, (141/1000)⟩⟩, ⟨.polynomial 20, [19, 59, 94, 67, 97, 64, 40], ⟨456, true, (97791/500000)⟩⟩, ⟨.polynomial 21, [95, 8, 88, 65, 94, 60, 41], ⟨567, true, (135661/1000000)⟩⟩, ⟨.polynomial 22, [2, 15, 73, 69, 79, 61, 32], ⟨469, true, (144123/1000000)⟩⟩, ⟨.polynomial 23, [79, 16, 74, 67, 78, 62, 33], ⟨569, true, (133199/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (133199/1000000)⟩, ⟨469, true, (144123/1000000)⟩, ⟨567, true, (135661/1000000)⟩, ⟨456, true, (97791/500000)⟩, ⟨246, true, (141/1000)⟩, ⟨479, true, (11721/100000)⟩, ⟨147, true, (91227/500000)⟩, ⟨78, true, (26869/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [109, 54, 9, 101, 22, 3, 37], ⟨246, true, (14201/100000)⟩⟩, ⟨.polynomial 25, [112, 59, 105, 84, 110, 71, 36], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [106, 49, 16, 93, 21, 4, 39], ⟨367, true, (99049/1000000)⟩⟩, ⟨.polynomial 27, [107, 50, 69, 23, 100, 65, 27], ⟨37, true, (31163/200000)⟩⟩, ⟨.polynomial 28, [92, 52, 88, 65, 91, 57, 34], ⟨278, true, (11833/100000)⟩⟩, ⟨.polynomial 29, [1, 3, 75], ⟨34, true, (190237/500000)⟩⟩, ⟨.polynomial 30, [27, 101, 69], ⟨13, true, (339013/1000000)⟩⟩, ⟨.polynomial 31, [108, 105, 10], ⟨45, true, (190791/500000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (190791/500000)⟩, ⟨13, true, (339013/1000000)⟩, ⟨34, true, (190237/500000)⟩, ⟨278, true, (11833/100000)⟩, ⟨37, true, (31163/200000)⟩, ⟨367, true, (99049/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (14201/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6, 15, 61], ⟨48, true, (89751/250000)⟩⟩, ⟨.polynomial 33, [107, 100, 11], ⟨57, true, (321661/1000000)⟩⟩, ⟨.polynomial 34, [96, 20, 76], ⟨235, true, (63857/200000)⟩⟩, ⟨.polynomial 35, [24, 89, 74], ⟨123, true, (288191/1000000)⟩⟩, ⟨.polynomial 36, [11, 87, 13], ⟨249, true, (379133/1000000)⟩⟩, ⟨.polynomial 37, [93, 88, 13], ⟨259, true, (319199/1000000)⟩⟩, ⟨.polynomial 38, [84, 74, 19], ⟨349, true, (30321/100000)⟩⟩, ⟨.polynomial 39, [81, 12, 17], ⟨356, true, (32771/100000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (32771/100000)⟩, ⟨349, true, (30321/100000)⟩, ⟨259, true, (319199/1000000)⟩, ⟨249, true, (379133/1000000)⟩, ⟨123, true, (288191/1000000)⟩, ⟨235, true, (63857/200000)⟩, ⟨57, true, (321661/1000000)⟩, ⟨48, true, (89751/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨356, true, (32771/100000)⟩, ⟨349, true, (30321/100000)⟩, ⟨259, true, (319199/1000000)⟩, ⟨249, true, (379133/1000000)⟩, ⟨123, true, (288191/1000000)⟩, ⟨235, true, (63857/200000)⟩, ⟨57, true, (321661/1000000)⟩, ⟨48, true, (89751/250000)⟩, ⟨45, true, (190791/500000)⟩, ⟨13, true, (339013/1000000)⟩, ⟨34, true, (190237/500000)⟩, ⟨278, true, (11833/100000)⟩, ⟨37, true, (31163/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (14201/100000)⟩, ⟨456, true, (97791/500000)⟩, ⟨479, true, (11721/100000)⟩, ⟨147, true, (91227/500000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (34197/250000)⟩, ⟨257, true, (26657/200000)⟩, ⟨137, true, (6711/50000)⟩, ⟨369, true, (18991/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (109483/1000000)⟩, ⟨146, true, (77749/500000)⟩, ⟨139, true, (29187/250000)⟩, ⟨138, true, (116293/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (153013/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (11331257379/50000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 82, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 99, 100, 101, 104, 105, 106, 107, 108, 111, 112, 114, 117, 120, 122, 123, 124, 125, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [64, 61, 24], ⟨359, true, (295483/1000000)⟩⟩, ⟨.polynomial 41, [18, 57, 53], ⟨148, true, (184227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 2, 87, 31, 84, 28, 56], ⟨169, true, (95519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, false⟩, [53, 67, 9, 15, 52, 47], ⟨17, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [54, 68, 10, 16, 88, 27], ⟨578, true, (54749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 69, 11, 17, 87, 31, 59], ⟨179, true, (20343/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [55, 69, 89, 35, 24, 68, 58], ⟨678, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 70, 90, 36, 86, 68, 1], ⟨679, true, (12123/100000)⟩⟩]
def state5 : List Endpoint := [⟨679, true, (12123/100000)⟩, ⟨678, true, (3953/40000)⟩, ⟨179, true, (20343/200000)⟩, ⟨578, true, (54749/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (95519/1000000)⟩, ⟨148, true, (184227/500000)⟩, ⟨359, true, (295483/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [56, 23, 93, 94, 18, 95], ⟨36, true, (6163/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 24, 94, 95, 16, 93], ⟨68, true, (37749/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [58, 25, 95, 96, 102, 88, 15], ⟨236, true, (3803/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [59, 26, 96, 97, 61, 80], ⟨356, false, (151853/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [60, 27, 97, 98, 55, 71], ⟨568, false, (611787/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [60, 38, 96, 99, 101, 88, 85], ⟨267, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 9, 32, 20, 106, 19, 91], ⟨237, true, (127683/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [11, 68, 96, 98, 43, 42, 77], ⟨368, true, (97333/1000000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (97333/1000000)⟩, ⟨237, true, (127683/1000000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨356, false, (151853/250000)⟩, ⟨236, true, (3803/25000)⟩, ⟨68, true, (37749/250000)⟩, ⟨36, true, (6163/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 83, 91, 1, 107, 103, 24], ⟨57, true, (357323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [59, 84, 92, 2, 106, 8, 103], ⟨67, true, (50803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 85, 93, 3, 92, 18, 33], ⟨567, true, (145919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [61, 86, 94, 4, 21, 18, 77], ⟨579, true, (76703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 83, 93, 9, 23, 21, 77], ⟨469, true, (8147/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 84, 94, 10, 23, 20, 75], ⟨569, true, (76703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 44, 92, 11, 112, 31, 104], ⟨16, true, (15423/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 42, 96, 97, 98, 83, 40], ⟨467, true, (20621/200000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (20621/200000)⟩, ⟨16, true, (15423/125000)⟩, ⟨569, true, (76703/500000)⟩, ⟨469, true, (8147/50000)⟩, ⟨579, true, (76703/500000)⟩, ⟨567, true, (145919/1000000)⟩, ⟨67, true, (50803/500000)⟩, ⟨57, true, (357323/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 40, 85, 91, 87, 49, 21], ⟨167, true, (100389/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 80, 46, 89, 91, 84, 23], ⟨478, true, (61113/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [58, 78, 0, 43, 104, 30, 103], ⟨237, true, (18457/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 79, 22, 82, 27, 90, 11], ⟨367, true, (24153/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [15, 21, 23, 9, 119, 117, 58], ⟨27, true, (125487/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [16, 22, 24, 10, 116, 20, 57], ⟨37, true, (203783/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [17, 23, 25, 11, 114, 20], ⟨78, true, (13913/100000)⟩⟩, ⟨.polynomial 42, [13, 3], ⟨35, true, (729221/1000000)⟩⟩]
def state8 : List Endpoint := [⟨35, true, (729221/1000000)⟩, ⟨78, true, (13913/100000)⟩, ⟨37, true, (203783/1000000)⟩, ⟨27, true, (125487/1000000)⟩, ⟨367, true, (24153/200000)⟩, ⟨237, true, (18457/125000)⟩, ⟨478, true, (61113/500000)⟩, ⟨167, true, (100389/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨35, true, (729221/1000000)⟩, ⟨78, true, (13913/100000)⟩, ⟨37, true, (203783/1000000)⟩, ⟨27, true, (125487/1000000)⟩, ⟨367, true, (24153/200000)⟩, ⟨237, true, (18457/125000)⟩, ⟨478, true, (61113/500000)⟩, ⟨167, true, (100389/1000000)⟩, ⟨467, true, (20621/200000)⟩, ⟨16, true, (15423/125000)⟩, ⟨569, true, (76703/500000)⟩, ⟨469, true, (8147/50000)⟩, ⟨579, true, (76703/500000)⟩, ⟨567, true, (145919/1000000)⟩, ⟨67, true, (50803/500000)⟩, ⟨57, true, (357323/1000000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨356, false, (151853/250000)⟩, ⟨236, true, (3803/25000)⟩, ⟨36, true, (6163/40000)⟩, ⟨679, true, (12123/100000)⟩, ⟨678, true, (3953/40000)⟩, ⟨578, true, (54749/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (95519/1000000)⟩, ⟨45, true, (190791/500000)⟩, ⟨278, true, (11833/100000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (14201/100000)⟩, ⟨257, true, (26657/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 40, 43, 45, 46, 52, 55, 60, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 112, 114, 117, 118, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [14, 22], ⟨58, true, (707281/1000000)⟩⟩, ⟨.polynomial 44, [3, 29, 66], ⟨34, true, (214221/500000)⟩⟩, ⟨.polynomial 45, [53, 4, 64], ⟨57, false, (9058/15625)⟩⟩, ⟨.polynomial 46, [23, 12, 64], ⟨13, true, (370459/1000000)⟩⟩, ⟨.polynomial 47, [32, 5, 10], ⟨48, true, (78603/200000)⟩⟩, ⟨.polynomial 48, [83, 80, 16], ⟨49, true, (17447/50000)⟩⟩, ⟨.polynomial 49, [15, 20, 13], ⟨17, true, (325379/1000000)⟩⟩, ⟨.polynomial 50, [12, 79, 72], ⟨234, true, (41707/125000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (41707/125000)⟩, ⟨17, true, (325379/1000000)⟩, ⟨49, true, (17447/50000)⟩, ⟨48, true, (78603/200000)⟩, ⟨13, true, (370459/1000000)⟩, ⟨57, false, (9058/15625)⟩, ⟨34, true, (214221/500000)⟩, ⟨58, true, (707281/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [27, 78, 69], ⟨123, true, (8453/25000)⟩⟩, ⟨.polynomial 52, [38, 77, 20], ⟨249, true, (7959/20000)⟩⟩, ⟨.polynomial 53, [40, 37, 33], ⟨258, true, (361113/1000000)⟩⟩, ⟨.polynomial 54, [82, 79, 21], ⟨259, true, (169703/500000)⟩⟩, ⟨.polynomial 55, [82, 28, 19], ⟨127, true, (309361/1000000)⟩⟩, ⟨.polynomial 56, [29, 81, 34], ⟨279, true, (165101/500000)⟩⟩, ⟨.polynomial 57, [76, 18, 27], ⟨356, true, (89921/250000)⟩⟩, ⟨.polynomial 58, [77, 74, 27], ⟨359, true, (169703/500000)⟩⟩]
def state10 : List Endpoint := [⟨359, true, (169703/500000)⟩, ⟨356, true, (89921/250000)⟩, ⟨279, true, (165101/500000)⟩, ⟨127, true, (309361/1000000)⟩, ⟨259, true, (169703/500000)⟩, ⟨258, true, (361113/1000000)⟩, ⟨249, true, (7959/20000)⟩, ⟨123, true, (8453/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [24, 22, 38], ⟨468, true, (81039/250000)⟩⟩, ⟨.polynomial 1, [99, 16, 98, 49, 68], ⟨28, true, (21197/200000)⟩⟩, ⟨.polynomial 2, [16, 95, 18, 96, 67], ⟨36, true, (41501/250000)⟩⟩, ⟨.polynomial 3, [97, 18, 14, 96, 68], ⟨68, true, (78889/500000)⟩⟩, ⟨.polynomial 4, [102, 51, 20, 94, 62], ⟨38, true, (102133/1000000)⟩⟩, ⟨.polynomial 5, [12, 85, 95, 87, 64], ⟨138, true, (7789/62500)⟩⟩, ⟨.polynomial 6, [18, 76, 98, 85, 67], ⟨139, true, (32409/250000)⟩⟩, ⟨.polynomial 9, [2, 80, 22, 87, 70], ⟨358, true, (99969/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (99969/1000000)⟩, ⟨139, true, (32409/250000)⟩, ⟨138, true, (7789/62500)⟩, ⟨38, true, (102133/1000000)⟩, ⟨68, true, (78889/500000)⟩, ⟨36, true, (41501/250000)⟩, ⟨28, true, (21197/200000)⟩, ⟨468, true, (81039/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [85, 18, 49, 22, 1, 102, 72], ⟨369, true, (113457/1000000)⟩⟩, ⟨.polynomial 12, [78, 17, 85, 98, 3, 97, 64], ⟨137, true, (17887/125000)⟩⟩, ⟨.polynomial 60, [93, 29, 52, 31, 26, 98, 78], ⟨257, true, (84999/500000)⟩⟩, ⟨.polynomial 15, [90, 95, 88, 15, 12, 96, 67], ⟨156, true, (154213/1000000)⟩⟩, ⟨.polynomial 61, [42, 4, 50, 28, 8, 90, 46], ⟨78, true, (79761/500000)⟩⟩, ⟨.polynomial 17, [102, 91, 16, 96, 101, 92, 71], ⟨147, true, (93717/500000)⟩⟩, ⟨.polynomial 18, [102, 14, 16, 97, 20, 92, 72], ⟨479, true, (145229/1000000)⟩⟩, ⟨.polynomial 20, [57, 92, 108, 97, 109, 94, 81], ⟨456, true, (104091/500000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (104091/500000)⟩, ⟨479, true, (145229/1000000)⟩, ⟨147, true, (93717/500000)⟩, ⟨78, true, (79761/500000)⟩, ⟨156, true, (154213/1000000)⟩, ⟨257, true, (84999/500000)⟩, ⟨137, true, (17887/125000)⟩, ⟨369, true, (113457/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [109, 6, 46, 95, 47, 93, 82], ⟨567, true, (77557/500000)⟩⟩, ⟨.polynomial 62, [59, 93, 90, 35, 28, 95, 77], ⟨347, true, (10381/100000)⟩⟩, ⟨.polynomial 24, [115, 17, 23, 112, 16, 2, 78], ⟨246, true, (10417/62500)⟩⟩, ⟨.polynomial 25, [117, 93, 35, 107, 116, 1, 77], ⟨47, true, (70007/500000)⟩⟩, ⟨.polynomial 28, [28, 89, 109, 96, 27, 42, 73], ⟨278, true, (141677/1000000)⟩⟩, ⟨.polynomial 29, [39, 1, 3], ⟨34, true, (447607/1000000)⟩⟩, ⟨.polynomial 30, [19, 47, 99], ⟨13, true, (95597/250000)⟩⟩, ⟨.polynomial 31, [117, 116, 7], ⟨45, true, (197091/500000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (197091/500000)⟩, ⟨13, true, (95597/250000)⟩, ⟨34, true, (447607/1000000)⟩, ⟨278, true, (141677/1000000)⟩, ⟨47, true, (70007/500000)⟩, ⟨246, true, (10417/62500)⟩, ⟨347, true, (10381/100000)⟩, ⟨567, true, (77557/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨45, true, (197091/500000)⟩, ⟨13, true, (95597/250000)⟩, ⟨34, true, (447607/1000000)⟩, ⟨278, true, (141677/1000000)⟩, ⟨47, true, (70007/500000)⟩, ⟨246, true, (10417/62500)⟩, ⟨347, true, (10381/100000)⟩, ⟨567, true, (77557/500000)⟩, ⟨456, true, (104091/500000)⟩, ⟨479, true, (145229/1000000)⟩, ⟨147, true, (93717/500000)⟩, ⟨78, true, (79761/500000)⟩, ⟨156, true, (154213/1000000)⟩, ⟨257, true, (84999/500000)⟩, ⟨369, true, (113457/1000000)⟩, ⟨358, true, (99969/1000000)⟩, ⟨139, true, (32409/250000)⟩, ⟨138, true, (7789/62500)⟩, ⟨38, true, (102133/1000000)⟩, ⟨36, true, (41501/250000)⟩, ⟨468, true, (81039/250000)⟩, ⟨359, true, (169703/500000)⟩, ⟨279, true, (165101/500000)⟩, ⟨259, true, (169703/500000)⟩, ⟨17, true, (325379/1000000)⟩, ⟨49, true, (17447/50000)⟩, ⟨57, false, (9058/15625)⟩, ⟨58, true, (707281/1000000)⟩, ⟨35, true, (729221/1000000)⟩, ⟨37, true, (203783/1000000)⟩, ⟨27, true, (125487/1000000)⟩, ⟨367, true, (24153/200000)⟩, ⟨237, true, (18457/125000)⟩, ⟨167, true, (100389/1000000)⟩, ⟨16, true, (15423/125000)⟩, ⟨67, true, (50803/500000)⟩, ⟨57, true, (357323/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨356, false, (151853/250000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 33, 34, 37, 39, 40, 42, 43, 44, 45, 47, 49, 54, 55, 57, 58, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 63, [32, 78, 6], ⟨234, true, (172233/500000)⟩⟩, ⟨.polynomial 34, [33, 14, 70], ⟨235, true, (205327/500000)⟩⟩, ⟨.polynomial 38, [8, 68, 11], ⟨349, true, (342039/1000000)⟩⟩, ⟨.polynomial 39, [72, 34, 10], ⟨356, true, (368879/1000000)⟩⟩, ⟨.polynomial 64, [28, 30], ⟨15, true, (140993/1000000)⟩⟩, ⟨.polynomial 65, [4], ⟨123, true, (172233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 2, 89, 25, 88, 22, 67], ⟨169, true, (96887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 76, 43, 36, 2, 77], ⟨157, true, (119493/500000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (119493/500000)⟩, ⟨169, true, (96887/1000000)⟩, ⟨123, true, (172233/500000)⟩, ⟨15, true, (140993/1000000)⟩, ⟨356, true, (368879/1000000)⟩, ⟨349, true, (342039/1000000)⟩, ⟨235, true, (205327/500000)⟩, ⟨234, true, (172233/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 77, 44, 37, 35, 23], ⟨578, true, (579/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 78, 45, 38, 91, 25, 70], ⟨179, true, (21587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [67, 78, 44, 29, 35, 7, 72], ⟨469, true, (87811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 79, 45, 30, 22, 78, 71], ⟨678, true, (102373/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 20, 95, 96, 14, 40], ⟨36, true, (10547/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [69, 21, 96, 97, 101, 12, 11], ⟨236, true, (174609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [67, 3, 95, 98, 44, 92, 36], ⟨267, true, (31667/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 6, 26, 51, 103, 13, 95], ⟨237, true, (150813/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (150813/1000000)⟩, ⟨267, true, (31667/250000)⟩, ⟨236, true, (174609/1000000)⟩, ⟨36, true, (10547/62500)⟩, ⟨678, true, (102373/1000000)⟩, ⟨469, true, (87811/500000)⟩, ⟨179, true, (21587/200000)⟩, ⟨578, true, (579/5000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [55, 49, 51, 50, 34, 33, 83], ⟨368, true, (1/10)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 23, 95, 1, 104, 45, 17], ⟨57, true, (368761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 24, 96, 2, 103, 5, 102], ⟨67, true, (51837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 25, 97, 3, 96, 15, 27], ⟨567, true, (79097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [70, 26, 98, 4, 43, 41, 83], ⟨579, true, (83239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 89, 97, 7, 44, 42, 82], ⟨569, true, (81221/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 90, 98, 8, 44, 88, 12], ⟨679, true, (1043/8000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 37, 97, 9, 109, 24, 105], ⟨16, true, (128741/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (128741/1000000)⟩, ⟨679, true, (1043/8000)⟩, ⟨569, true, (81221/500000)⟩, ⟨579, true, (83239/500000)⟩, ⟨567, true, (79097/500000)⟩, ⟨67, true, (51837/500000)⟩, ⟨57, true, (368761/1000000)⟩, ⟨368, true, (1/10)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [69, 36, 100, 101, 102, 89, 34], ⟨467, true, (103667/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [63, 5, 56, 94, 113, 112, 110], ⟨27, true, (6499/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 6, 57, 95, 97, 90, 46], ⟨478, true, (128391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 6, 93, 96, 95, 39, 20], ⟨167, true, (1263/12500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [69, 88, 1, 38, 27, 22, 108], ⟨237, true, (33387/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 89, 20, 21, 25, 97, 12], ⟨367, true, (63133/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [67, 18, 21, 10, 58, 17, 48], ⟨37, true, (54919/250000)⟩⟩, ⟨.polynomial 42, [12, 1], ⟨35, true, (73679/100000)⟩⟩]
def state17 : List Endpoint := [⟨35, true, (73679/100000)⟩, ⟨37, true, (54919/250000)⟩, ⟨367, true, (63133/500000)⟩, ⟨237, true, (33387/200000)⟩, ⟨167, true, (1263/12500)⟩, ⟨478, true, (128391/1000000)⟩, ⟨27, true, (6499/50000)⟩, ⟨467, true, (103667/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨35, true, (73679/100000)⟩, ⟨37, true, (54919/250000)⟩, ⟨367, true, (63133/500000)⟩, ⟨237, true, (33387/200000)⟩, ⟨167, true, (1263/12500)⟩, ⟨478, true, (128391/1000000)⟩, ⟨27, true, (6499/50000)⟩, ⟨467, true, (103667/1000000)⟩, ⟨16, true, (128741/1000000)⟩, ⟨679, true, (1043/8000)⟩, ⟨569, true, (81221/500000)⟩, ⟨579, true, (83239/500000)⟩, ⟨567, true, (79097/500000)⟩, ⟨67, true, (51837/500000)⟩, ⟨57, true, (368761/1000000)⟩, ⟨267, true, (31667/250000)⟩, ⟨236, true, (174609/1000000)⟩, ⟨36, true, (10547/62500)⟩, ⟨678, true, (102373/1000000)⟩, ⟨469, true, (87811/500000)⟩, ⟨578, true, (579/5000)⟩, ⟨169, true, (96887/1000000)⟩, ⟨45, true, (197091/500000)⟩, ⟨278, true, (141677/1000000)⟩, ⟨47, true, (70007/500000)⟩, ⟨246, true, (10417/62500)⟩, ⟨347, true, (10381/100000)⟩, ⟨78, true, (79761/500000)⟩, ⟨257, true, (84999/500000)⟩, ⟨358, true, (99969/1000000)⟩, ⟨38, true, (102133/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨356, false, (151853/250000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 25, 32, 35, 36, 37, 38, 43, 45, 47, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [13, 18], ⟨58, true, (712897/1000000)⟩⟩, ⟨.polynomial 44, [2, 25, 27], ⟨34, true, (927/2000)⟩⟩, ⟨.polynomial 45, [54, 16, 64], ⟨37, false, (207367/500000)⟩⟩, ⟨.polynomial 45, [55, 4, 65], ⟨57, false, (563819/1000000)⟩⟩, ⟨.polynomial 46, [21, 12, 65], ⟨13, true, (390493/1000000)⟩⟩, ⟨.polynomial 47, [29, 32, 10], ⟨48, true, (427927/1000000)⟩⟩, ⟨.polynomial 48, [83, 80, 25], ⟨49, true, (180811/500000)⟩⟩, ⟨.polynomial 49, [15, 20, 11], ⟨17, true, (66691/200000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (66691/200000)⟩, ⟨49, true, (180811/500000)⟩, ⟨48, true, (427927/1000000)⟩, ⟨13, true, (390493/1000000)⟩, ⟨57, false, (563819/1000000)⟩, ⟨37, false, (207367/500000)⟩, ⟨34, true, (927/2000)⟩, ⟨58, true, (712897/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [11, 79, 34], ⟨234, true, (72749/200000)⟩⟩, ⟨.polynomial 51, [25, 78, 70], ⟨123, true, (360609/1000000)⟩⟩, ⟨.polynomial 52, [35, 77, 29], ⟨249, true, (217647/500000)⟩⟩, ⟨.polynomial 53, [39, 34, 31], ⟨258, true, (17099/40000)⟩⟩, ⟨.polynomial 54, [82, 79, 22], ⟨259, true, (174221/500000)⟩⟩, ⟨.polynomial 55, [82, 28, 17], ⟨127, true, (80177/250000)⟩⟩, ⟨.polynomial 56, [29, 81, 23], ⟨279, true, (350043/1000000)⟩⟩, ⟨.polynomial 57, [77, 17, 27], ⟨356, true, (18873/50000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (18873/50000)⟩, ⟨279, true, (350043/1000000)⟩, ⟨127, true, (80177/250000)⟩, ⟨259, true, (174221/500000)⟩, ⟨258, true, (17099/40000)⟩, ⟨249, true, (217647/500000)⟩, ⟨123, true, (360609/1000000)⟩, ⟨234, true, (72749/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [78, 75, 27], ⟨359, true, (176239/500000)⟩⟩, ⟨.polynomial 59, [24, 22, 35], ⟨468, true, (334431/1000000)⟩⟩, ⟨.polynomial 1, [99, 17, 98, 48, 70], ⟨28, true, (108151/1000000)⟩⟩, ⟨.polynomial 2, [17, 95, 19, 96, 69], ⟨36, true, (172117/1000000)⟩⟩, ⟨.polynomial 3, [97, 19, 14, 96, 70], ⟨68, true, (163589/1000000)⟩⟩, ⟨.polynomial 4, [102, 50, 21, 94, 64], ⟨38, true, (51673/500000)⟩⟩, ⟨.polynomial 5, [12, 86, 95, 87, 66], ⟨138, true, (7987/62500)⟩⟩, ⟨.polynomial 66, [45, 85, 37, 89, 75], ⟨457, true, (46893/500000)⟩⟩]
def state20 : List Endpoint := [⟨457, true, (46893/500000)⟩, ⟨138, true, (7987/62500)⟩, ⟨38, true, (51673/500000)⟩, ⟨68, true, (163589/1000000)⟩, ⟨36, true, (172117/1000000)⟩, ⟨28, true, (108151/1000000)⟩, ⟨468, true, (334431/1000000)⟩, ⟨359, true, (176239/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [19, 79, 99, 87, 70], ⟨139, true, (132459/1000000)⟩⟩, ⟨.polynomial 67, [39, 85, 52, 87, 22], ⟨578, true, (59231/500000)⟩⟩, ⟨.polynomial 9, [4, 84, 25, 90, 74], ⟨358, true, (25203/250000)⟩⟩, ⟨.polynomial 11, [88, 20, 48, 25, 2, 104, 76], ⟨369, true, (120661/1000000)⟩⟩, ⟨.polynomial 12, [82, 19, 88, 100, 5, 99, 68], ⟨137, true, (73891/500000)⟩⟩, ⟨.polynomial 60, [95, 35, 51, 32, 29, 100, 82], ⟨257, true, (36609/200000)⟩⟩, ⟨.polynomial 15, [93, 97, 91, 17, 14, 98, 71], ⟨156, true, (6301/40000)⟩⟩, ⟨.polynomial 61, [44, 4, 49, 31, 10, 93, 63], ⟨78, true, (166431/1000000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (166431/1000000)⟩, ⟨156, true, (6301/40000)⟩, ⟨257, true, (36609/200000)⟩, ⟨137, true, (73891/500000)⟩, ⟨369, true, (120661/1000000)⟩, ⟨358, true, (25203/250000)⟩, ⟨578, true, (59231/500000)⟩, ⟨139, true, (132459/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [104, 94, 18, 98, 103, 95, 75], ⟨147, true, (37859/200000)⟩⟩, ⟨.polynomial 18, [104, 16, 18, 99, 22, 95, 76], ⟨479, true, (15471/100000)⟩⟩, ⟨.polynomial 20, [56, 95, 110, 99, 111, 97, 85], ⟨456, true, (104979/500000)⟩⟩, ⟨.polynomial 21, [111, 6, 48, 98, 49, 96, 86], ⟨567, true, (39777/250000)⟩⟩, ⟨.polynomial 62, [58, 96, 94, 37, 30, 98, 81], ⟨347, true, (55269/500000)⟩⟩, ⟨.polynomial 24, [117, 19, 25, 114, 18, 2, 82], ⟨246, true, (177717/1000000)⟩⟩, ⟨.polynomial 25, [119, 14, 38, 109, 118, 1, 81], ⟨47, true, (143539/1000000)⟩⟩, ⟨.polynomial 28, [30, 93, 111, 99, 29, 44, 77], ⟨278, true, (75271/500000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (75271/500000)⟩, ⟨47, true, (143539/1000000)⟩, ⟨246, true, (177717/1000000)⟩, ⟨347, true, (55269/500000)⟩, ⟨567, true, (39777/250000)⟩, ⟨456, true, (104979/500000)⟩, ⟨479, true, (15471/100000)⟩, ⟨147, true, (37859/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨278, true, (75271/500000)⟩, ⟨47, true, (143539/1000000)⟩, ⟨246, true, (177717/1000000)⟩, ⟨347, true, (55269/500000)⟩, ⟨567, true, (39777/250000)⟩, ⟨456, true, (104979/500000)⟩, ⟨479, true, (15471/100000)⟩, ⟨147, true, (37859/200000)⟩, ⟨78, true, (166431/1000000)⟩, ⟨156, true, (6301/40000)⟩, ⟨257, true, (36609/200000)⟩, ⟨369, true, (120661/1000000)⟩, ⟨358, true, (25203/250000)⟩, ⟨578, true, (59231/500000)⟩, ⟨139, true, (132459/1000000)⟩, ⟨138, true, (7987/62500)⟩, ⟨38, true, (51673/500000)⟩, ⟨36, true, (172117/1000000)⟩, ⟨468, true, (334431/1000000)⟩, ⟨359, true, (176239/500000)⟩, ⟨279, true, (350043/1000000)⟩, ⟨259, true, (174221/500000)⟩, ⟨17, true, (66691/200000)⟩, ⟨49, true, (180811/500000)⟩, ⟨57, false, (563819/1000000)⟩, ⟨35, true, (73679/100000)⟩, ⟨37, true, (54919/250000)⟩, ⟨367, true, (63133/500000)⟩, ⟨237, true, (33387/200000)⟩, ⟨167, true, (1263/12500)⟩, ⟨27, true, (6499/50000)⟩, ⟨16, true, (128741/1000000)⟩, ⟨67, true, (51837/500000)⟩, ⟨57, true, (368761/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨356, false, (151853/250000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 22, 23, 25, 27, 32, 33, 36, 40, 41, 42, 43, 44, 46, 48, 53, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [26, 1, 3], ⟨34, true, (473753/1000000)⟩⟩, ⟨.polynomial 30, [18, 32, 65], ⟨13, true, (196929/500000)⟩⟩, ⟨.polynomial 31, [82, 81, 7], ⟨45, true, (197979/500000)⟩⟩, ⟨.polynomial 63, [31, 77, 6], ⟨234, true, (370473/1000000)⟩⟩, ⟨.polynomial 34, [32, 14, 69], ⟨235, true, (22149/50000)⟩⟩, ⟨.polynomial 68, [15, 5, 18], ⟨258, true, (452049/1000000)⟩⟩, ⟨.polynomial 38, [9, 68, 12], ⟨349, true, (44781/125000)⟩⟩, ⟨.polynomial 39, [72, 34, 11], ⟨356, true, (189187/500000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (189187/500000)⟩, ⟨349, true, (44781/125000)⟩, ⟨258, true, (452049/1000000)⟩, ⟨235, true, (22149/50000)⟩, ⟨234, true, (370473/1000000)⟩, ⟨45, true, (197979/500000)⟩, ⟨13, true, (196929/500000)⟩, ⟨34, true, (473753/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [30, 32], ⟨15, true, (149673/1000000)⟩⟩, ⟨.polynomial 65, [5], ⟨123, true, (370473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 2, 89, 27, 88, 24, 68], ⟨169, true, (48593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [66, 76, 44, 37, 8, 80], ⟨457, true, (46987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 77, 45, 38, 3, 78], ⟨157, true, (247079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 78, 46, 39, 91, 27, 71], ⟨179, true, (109601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 78, 45, 31, 37, 7, 73], ⟨469, true, (2853/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 79, 46, 32, 23, 78, 72], ⟨678, true, (103347/1000000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (103347/1000000)⟩, ⟨469, true, (2853/15625)⟩, ⟨179, true, (109601/1000000)⟩, ⟨157, true, (247079/1000000)⟩, ⟨457, true, (46987/500000)⟩, ⟨169, true, (48593/500000)⟩, ⟨123, true, (370473/1000000)⟩, ⟨15, true, (149673/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [69, 21, 95, 96, 15, 41], ⟨36, true, (173587/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [70, 22, 96, 97, 101, 13, 12], ⟨236, true, (91487/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [68, 3, 95, 98, 48, 92, 38], ⟨267, true, (5207/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [55, 48, 51, 50, 35, 34, 82], ⟨368, true, (20177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 23, 94, 48, 103, 45, 17], ⟨57, true, (37309/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 24, 95, 49, 102, 4, 101], ⟨67, true, (20871/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 25, 96, 50, 95, 14, 27], ⟨567, true, (32559/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [70, 26, 97, 51, 44, 42, 83], ⟨579, true, (34469/200000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (34469/200000)⟩, ⟨567, true, (32559/200000)⟩, ⟨67, true, (20871/200000)⟩, ⟨57, true, (37309/100000)⟩, ⟨368, true, (20177/200000)⟩, ⟨267, true, (5207/40000)⟩, ⟨236, true, (91487/500000)⟩, ⟨36, true, (173587/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 88, 96, 6, 45, 43, 82], ⟨569, true, (82779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 89, 97, 7, 45, 87, 11], ⟨679, true, (66911/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 37, 96, 8, 108, 24, 104], ⟨16, true, (65079/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [69, 36, 99, 100, 101, 15, 34], ⟨467, true, (103987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [63, 5, 55, 93, 112, 111, 109], ⟨27, true, (8229/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 6, 56, 94, 96, 90, 47], ⟨478, true, (25993/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 6, 92, 95, 94, 39, 19], ⟨167, true, (50743/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [69, 88, 1, 38, 27, 21, 107], ⟨237, true, (175161/1000000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (175161/1000000)⟩, ⟨167, true, (50743/500000)⟩, ⟨478, true, (25993/200000)⟩, ⟨27, true, (8229/62500)⟩, ⟨467, true, (103987/1000000)⟩, ⟨16, true, (65079/500000)⟩, ⟨679, true, (66911/500000)⟩, ⟨569, true, (82779/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨237, true, (175161/1000000)⟩, ⟨167, true, (50743/500000)⟩, ⟨478, true, (25993/200000)⟩, ⟨27, true, (8229/62500)⟩, ⟨467, true, (103987/1000000)⟩, ⟨16, true, (65079/500000)⟩, ⟨679, true, (66911/500000)⟩, ⟨569, true, (82779/500000)⟩, ⟨579, true, (34469/200000)⟩, ⟨567, true, (32559/200000)⟩, ⟨67, true, (20871/200000)⟩, ⟨57, true, (37309/100000)⟩, ⟨368, true, (20177/200000)⟩, ⟨267, true, (5207/40000)⟩, ⟨36, true, (173587/1000000)⟩, ⟨678, true, (103347/1000000)⟩, ⟨469, true, (2853/15625)⟩, ⟨157, true, (247079/1000000)⟩, ⟨169, true, (48593/500000)⟩, ⟨123, true, (370473/1000000)⟩, ⟨356, true, (189187/500000)⟩, ⟨258, true, (452049/1000000)⟩, ⟨45, true, (197979/500000)⟩, ⟨47, true, (143539/1000000)⟩, ⟨246, true, (177717/1000000)⟩, ⟨347, true, (55269/500000)⟩, ⟨78, true, (166431/1000000)⟩, ⟨358, true, (25203/250000)⟩, ⟨578, true, (59231/500000)⟩, ⟨38, true, (51673/500000)⟩, ⟨35, true, (73679/100000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨356, false, (151853/250000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 24, 26, 29, 33, 34, 35, 40, 44, 45, 48, 57, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 53, 28, 17, 20, 60, 12], ⟨367, true, (31919/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 16, 29, 10, 31, 15, 30], ⟨37, true, (13997/62500)⟩⟩, ⟨.polynomial 42, [12, 1], ⟨35, true, (738881/1000000)⟩⟩, ⟨.polynomial 43, [13, 18], ⟨58, true, (89319/125000)⟩⟩, ⟨.polynomial 44, [2, 27, 29], ⟨34, true, (478029/1000000)⟩⟩, ⟨.polynomial 45, [56, 16, 66], ⟨37, false, (82081/200000)⟩⟩, ⟨.polynomial 45, [57, 4, 67], ⟨57, false, (559543/1000000)⟩⟩, ⟨.polynomial 46, [21, 12, 67], ⟨13, true, (79349/200000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (79349/200000)⟩, ⟨57, false, (559543/1000000)⟩, ⟨37, false, (82081/200000)⟩, ⟨34, true, (478029/1000000)⟩, ⟨58, true, (89319/125000)⟩, ⟨35, true, (738881/1000000)⟩, ⟨37, true, (13997/62500)⟩, ⟨367, true, (31919/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [31, 34, 10], ⟨48, true, (87987/200000)⟩⟩, ⟨.polynomial 48, [85, 82, 25], ⟨49, true, (23037/62500)⟩⟩, ⟨.polynomial 49, [15, 20, 11], ⟨17, true, (335999/1000000)⟩⟩, ⟨.polynomial 50, [11, 81, 36], ⟨234, true, (378699/1000000)⟩⟩, ⟨.polynomial 52, [36, 78, 28], ⟨249, true, (453309/1000000)⟩⟩, ⟨.polynomial 54, [82, 79, 20], ⟨259, true, (175779/500000)⟩⟩, ⟨.polynomial 55, [82, 27, 15], ⟨127, true, (324661/1000000)⟩⟩, ⟨.polynomial 56, [28, 81, 21], ⟨279, true, (356997/1000000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (356997/1000000)⟩, ⟨127, true, (324661/1000000)⟩, ⟨259, true, (175779/500000)⟩, ⟨249, true, (453309/1000000)⟩, ⟨234, true, (378699/1000000)⟩, ⟨17, true, (335999/1000000)⟩, ⟨49, true, (23037/62500)⟩, ⟨48, true, (87987/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 69, [41, 15, 20], ⟨346, true, (342201/1000000)⟩⟩, ⟨.polynomial 57, [78, 16, 26], ⟨356, true, (383471/1000000)⟩⟩, ⟨.polynomial 58, [79, 76, 26], ⟨359, true, (71669/200000)⟩⟩, ⟨.polynomial 59, [23, 21, 34], ⟨468, true, (337299/1000000)⟩⟩, ⟨.polynomial 1, [100, 16, 99, 49, 71], ⟨28, true, (108713/1000000)⟩⟩, ⟨.polynomial 70, [18, 31, 19, 96, 14], ⟨36, true, (10939/62500)⟩⟩, ⟨.polynomial 3, [98, 18, 13, 97, 71], ⟨68, true, (165549/1000000)⟩⟩, ⟨.polynomial 4, [103, 50, 20, 95, 65], ⟨38, true, (25927/250000)⟩⟩]
def state29 : List Endpoint := [⟨38, true, (25927/250000)⟩, ⟨68, true, (165549/1000000)⟩, ⟨36, true, (10939/62500)⟩, ⟨28, true, (108713/1000000)⟩, ⟨468, true, (337299/1000000)⟩, ⟨359, true, (71669/200000)⟩, ⟨356, true, (383471/1000000)⟩, ⟨346, true, (342201/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 5, [43, 87, 96, 88, 67], ⟨138, true, (64591/500000)⟩⟩, ⟨.polynomial 66, [47, 86, 36, 90, 76], ⟨457, true, (11823/125000)⟩⟩, ⟨.polynomial 71, [23, 83, 48, 53, 70], ⟨345, true, (6197/50000)⟩⟩, ⟨.polynomial 6, [19, 81, 101, 89, 72], ⟨139, true, (6667/50000)⟩⟩, ⟨.polynomial 67, [39, 87, 54, 89, 22], ⟨578, true, (61129/500000)⟩⟩, ⟨.polynomial 9, [5, 86, 25, 92, 76], ⟨358, true, (101061/1000000)⟩⟩, ⟨.polynomial 11, [90, 20, 48, 25, 2, 106, 78], ⟨369, true, (12369/100000)⟩⟩, ⟨.polynomial 12, [84, 19, 90, 102, 6, 101, 70], ⟨137, true, (30017/200000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (30017/200000)⟩, ⟨369, true, (12369/100000)⟩, ⟨358, true, (101061/1000000)⟩, ⟨578, true, (61129/500000)⟩, ⟨139, true, (6667/50000)⟩, ⟨345, true, (6197/50000)⟩, ⟨457, true, (11823/125000)⟩, ⟨138, true, (64591/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 60, [5, 35, 54, 32, 29, 102, 84], ⟨257, true, (18793/100000)⟩⟩, ⟨.polynomial 72, [97, 99, 93, 20, 16, 100, 73], ⟨146, true, (165723/1000000)⟩⟩, ⟨.polynomial 15, [96, 100, 94, 20, 16, 101, 74], ⟨156, true, (39663/250000)⟩⟩, ⟨.polynomial 61, [45, 5, 50, 32, 12, 96, 67], ⟨78, true, (6737/40000)⟩⟩, ⟨.polynomial 17, [107, 97, 21, 9, 106, 98, 78], ⟨147, true, (190131/1000000)⟩⟩, ⟨.polynomial 18, [107, 18, 21, 10, 24, 98, 79], ⟨479, true, (79503/500000)⟩⟩, ⟨.polynomial 20, [60, 98, 113, 102, 114, 100, 88], ⟨456, true, (6569/31250)⟩⟩, ⟨.polynomial 62, [61, 98, 96, 37, 30, 100, 83], ⟨347, true, (56227/500000)⟩⟩]
def state31 : List Endpoint := [⟨347, true, (56227/500000)⟩, ⟨456, true, (6569/31250)⟩, ⟨479, true, (79503/500000)⟩, ⟨147, true, (190131/1000000)⟩, ⟨78, true, (6737/40000)⟩, ⟨156, true, (39663/250000)⟩, ⟨146, true, (165723/1000000)⟩, ⟨257, true, (18793/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 24, [119, 20, 61, 116, 19, 1, 84], ⟨246, true, (181403/1000000)⟩⟩, ⟨.polynomial 25, [121, 15, 38, 111, 120, 1, 83], ⟨47, true, (72303/500000)⟩⟩, ⟨.polynomial 28, [30, 95, 113, 101, 61, 44, 79], ⟨278, true, (77119/500000)⟩⟩, ⟨.polynomial 30, [21, 48, 103], ⟨13, true, (199091/500000)⟩⟩, ⟨.polynomial 31, [120, 119, 5], ⟨45, true, (24763/62500)⟩⟩, ⟨.polynomial 32, [3, 9, 47], ⟨48, true, (110749/250000)⟩⟩, ⟨.polynomial 63, [46, 116, 6], ⟨234, true, (76123/200000)⟩⟩, ⟨.polynomial 34, [47, 14, 108], ⟨235, true, (456091/1000000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (456091/1000000)⟩, ⟨234, true, (76123/200000)⟩, ⟨48, true, (110749/250000)⟩, ⟨45, true, (24763/62500)⟩, ⟨13, true, (199091/500000)⟩, ⟨278, true, (77119/500000)⟩, ⟨47, true, (72303/500000)⟩, ⟨246, true, (181403/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨235, true, (456091/1000000)⟩, ⟨234, true, (76123/200000)⟩, ⟨48, true, (110749/250000)⟩, ⟨45, true, (24763/62500)⟩, ⟨13, true, (199091/500000)⟩, ⟨278, true, (77119/500000)⟩, ⟨47, true, (72303/500000)⟩, ⟨246, true, (181403/1000000)⟩, ⟨347, true, (56227/500000)⟩, ⟨456, true, (6569/31250)⟩, ⟨479, true, (79503/500000)⟩, ⟨147, true, (190131/1000000)⟩, ⟨78, true, (6737/40000)⟩, ⟨156, true, (39663/250000)⟩, ⟨146, true, (165723/1000000)⟩, ⟨257, true, (18793/100000)⟩, ⟨137, true, (30017/200000)⟩, ⟨369, true, (12369/100000)⟩, ⟨358, true, (101061/1000000)⟩, ⟨578, true, (61129/500000)⟩, ⟨139, true, (6667/50000)⟩, ⟨345, true, (6197/50000)⟩, ⟨138, true, (64591/500000)⟩, ⟨38, true, (25927/250000)⟩, ⟨36, true, (10939/62500)⟩, ⟨468, true, (337299/1000000)⟩, ⟨359, true, (71669/200000)⟩, ⟨356, true, (383471/1000000)⟩, ⟨279, true, (356997/1000000)⟩, ⟨259, true, (175779/500000)⟩, ⟨17, true, (335999/1000000)⟩, ⟨49, true, (23037/62500)⟩, ⟨57, false, (559543/1000000)⟩, ⟨58, true, (89319/125000)⟩, ⟨35, true, (738881/1000000)⟩, ⟨37, true, (13997/62500)⟩, ⟨367, true, (31919/250000)⟩, ⟨237, true, (175161/1000000)⟩, ⟨167, true, (50743/500000)⟩, ⟨27, true, (8229/62500)⟩, ⟨16, true, (65079/500000)⟩, ⟨567, true, (32559/200000)⟩, ⟨67, true, (20871/200000)⟩, ⟨57, true, (37309/100000)⟩, ⟨678, true, (103347/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 32, 34, 37, 38, 41, 44, 45, 46, 47, 48, 49, 51, 53, 57, 58, 59, 63, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [15, 5, 19], ⟨258, true, (232213/500000)⟩⟩, ⟨.polynomial 38, [9, 72, 11], ⟨349, true, (18223/50000)⟩⟩, ⟨.polynomial 73, [43, 21, 46], ⟨568, true, (971/2500)⟩⟩, ⟨.polynomial 64, [33, 35], ⟨15, true, (7611/50000)⟩⟩, ⟨.polynomial 65, [5], ⟨123, true, (76123/200000)⟩⟩, ⟨.polynomial 74, [26], ⟨135, false, (43803/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 33, 93, 30, 92, 26, 73], ⟨169, true, (304/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 81, 50, 42, 3, 82], ⟨157, true, (250063/1000000)⟩⟩]
def state33 : List Endpoint := [⟨157, true, (250063/1000000)⟩, ⟨169, true, (304/3125)⟩, ⟨135, false, (43803/50000)⟩, ⟨123, true, (76123/200000)⟩, ⟨15, true, (7611/50000)⟩, ⟨568, true, (971/2500)⟩, ⟨349, true, (18223/50000)⟩, ⟨258, true, (232213/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 82, 51, 43, 94, 28, 75], ⟨179, true, (110171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [72, 82, 49, 33, 40, 7, 77], ⟨469, true, (185369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 83, 50, 34, 22, 82, 76], ⟨678, true, (25907/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 20, 98, 99, 13, 44], ⟨68, true, (165987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [74, 21, 99, 100, 104, 13, 12], ⟨236, true, (46577/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [72, 3, 98, 101, 52, 95, 41], ⟨267, true, (65731/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [71, 11, 2, 101, 78, 32], ⟨356, false, (9481/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [72, 34, 27, 58, 18, 85], ⟨457, true, (94851/1000000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (94851/1000000)⟩, ⟨356, false, (9481/15625)⟩, ⟨267, true, (65731/500000)⟩, ⟨236, true, (46577/250000)⟩, ⟨68, true, (165987/1000000)⟩, ⟨678, true, (25907/250000)⟩, ⟨469, true, (185369/1000000)⟩, ⟨179, true, (110171/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [62, 54, 58, 56, 39, 38, 88], ⟨368, true, (50621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [73, 25, 99, 54, 108, 51, 20], ⟨57, true, (374909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [74, 26, 100, 55, 107, 42, 106], ⟨67, true, (52279/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [75, 27, 101, 56, 100, 46, 28], ⟨567, true, (165037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [76, 28, 102, 57, 49, 46, 89], ⟨579, true, (34889/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [75, 94, 101, 8, 50, 47, 88], ⟨569, true, (166823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 95, 102, 9, 50, 93, 13], ⟨679, true, (135047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [76, 40, 101, 10, 113, 27, 109], ⟨16, true, (32673/250000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (32673/250000)⟩, ⟨679, true, (135047/1000000)⟩, ⟨569, true, (166823/1000000)⟩, ⟨579, true, (34889/200000)⟩, ⟨567, true, (165037/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨57, true, (374909/1000000)⟩, ⟨368, true, (50621/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (32673/250000)⟩, ⟨679, true, (135047/1000000)⟩, ⟨569, true, (166823/1000000)⟩, ⟨579, true, (34889/200000)⟩, ⟨567, true, (165037/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨57, true, (374909/1000000)⟩, ⟨368, true, (50621/500000)⟩, ⟨457, true, (94851/1000000)⟩, ⟨356, false, (9481/15625)⟩, ⟨267, true, (65731/500000)⟩, ⟨678, true, (25907/250000)⟩, ⟨469, true, (185369/1000000)⟩, ⟨157, true, (250063/1000000)⟩, ⟨169, true, (304/3125)⟩, ⟨135, false, (43803/50000)⟩, ⟨123, true, (76123/200000)⟩, ⟨258, true, (232213/500000)⟩, ⟨234, true, (76123/200000)⟩, ⟨45, true, (24763/62500)⟩, ⟨47, true, (72303/500000)⟩, ⟨246, true, (181403/1000000)⟩, ⟨347, true, (56227/500000)⟩, ⟨479, true, (79503/500000)⟩, ⟨147, true, (190131/1000000)⟩, ⟨78, true, (6737/40000)⟩, ⟨156, true, (39663/250000)⟩, ⟨146, true, (165723/1000000)⟩, ⟨137, true, (30017/200000)⟩, ⟨358, true, (101061/1000000)⟩, ⟨578, true, (61129/500000)⟩, ⟨345, true, (6197/50000)⟩, ⟨38, true, (25927/250000)⟩, ⟨36, true, (10939/62500)⟩, ⟨468, true, (337299/1000000)⟩, ⟨356, true, (383471/1000000)⟩, ⟨35, true, (738881/1000000)⟩, ⟨367, true, (31919/250000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 23, 25, 27, 30, 31, 32, 34, 35, 36, 37, 38, 40, 42, 43, 45, 47, 48, 49, 51, 58, 60, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [43, 26, 72, 73, 74, 8, 24], ⟨467, true, (104181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 24, 64, 23, 66, 28, 15], ⟨167, true, (101853/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [17, 15, 30, 68, 57, 52], ⟨17, false, (589927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [12, 7, 40, 69, 87, 86, 84], ⟨27, true, (132137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 41, 70, 72, 66, 38], ⟨478, true, (65221/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [45, 63, 0, 29, 23, 21, 81], ⟨237, true, (89173/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 64, 36, 19, 41, 71, 13], ⟨367, true, (128391/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [45, 18, 37, 11, 43, 40, 39], ⟨37, true, (56387/250000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (56387/250000)⟩, ⟨367, true, (128391/1000000)⟩, ⟨237, true, (89173/500000)⟩, ⟨478, true, (65221/500000)⟩, ⟨27, true, (132137/1000000)⟩, ⟨17, false, (589927/1000000)⟩, ⟨167, true, (101853/1000000)⟩, ⟨467, true, (104181/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [13, 1], ⟨35, true, (739799/1000000)⟩⟩, ⟨.polynomial 43, [14, 20], ⟨58, true, (178759/250000)⟩⟩, ⟨.polynomial 44, [2, 30, 32], ⟨34, true, (30163/62500)⟩⟩, ⟨.polynomial 45, [67, 17, 77], ⟨37, false, (204293/500000)⟩⟩, ⟨.polynomial 45, [68, 4, 78], ⟨57, false, (557947/1000000)⟩⟩, ⟨.polynomial 46, [46, 13, 78], ⟨13, true, (99679/250000)⟩⟩, ⟨.polynomial 47, [34, 39, 9], ⟨48, true, (443473/1000000)⟩⟩, ⟨.polynomial 48, [95, 92, 27], ⟨49, true, (371369/1000000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (371369/1000000)⟩, ⟨48, true, (443473/1000000)⟩, ⟨13, true, (99679/250000)⟩, ⟨57, false, (557947/1000000)⟩, ⟨37, false, (204293/500000)⟩, ⟨34, true, (30163/62500)⟩, ⟨58, true, (178759/250000)⟩, ⟨35, true, (739799/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [16, 21, 14], ⟨17, true, (337103/1000000)⟩⟩, ⟨.polynomial 50, [11, 91, 39], ⟨234, true, (1919/5000)⟩⟩, ⟨.polynomial 52, [39, 88, 30], ⟨249, true, (114943/250000)⟩⟩, ⟨.polynomial 54, [92, 89, 21], ⟨259, true, (352823/1000000)⟩⟩, ⟨.polynomial 55, [92, 30, 18], ⟨127, true, (65263/200000)⟩⟩, ⟨.polynomial 56, [31, 91, 22], ⟨279, true, (359509/1000000)⟩⟩, ⟨.polynomial 69, [44, 15, 21], ⟨346, true, (172513/500000)⟩⟩, ⟨.polynomial 57, [89, 16, 27], ⟨356, true, (96607/250000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (96607/250000)⟩, ⟨346, true, (172513/500000)⟩, ⟨279, true, (359509/1000000)⟩, ⟨127, true, (65263/200000)⟩, ⟨259, true, (352823/1000000)⟩, ⟨249, true, (114943/250000)⟩, ⟨234, true, (1919/5000)⟩, ⟨17, true, (337103/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 58, [90, 87, 27], ⟨359, true, (72089/200000)⟩⟩, ⟨.polynomial 59, [24, 20, 36], ⟨468, true, (338251/1000000)⟩⟩, ⟨.polynomial 1, [110, 16, 109, 58, 82], ⟨28, true, (1361/12500)⟩⟩, ⟨.polynomial 70, [18, 32, 19, 106, 14], ⟨36, true, (176231/1000000)⟩⟩, ⟨.polynomial 3, [108, 18, 13, 107, 82], ⟨68, true, (1329/8000)⟩⟩, ⟨.polynomial 4, [113, 58, 20, 105, 76], ⟨38, true, (25963/250000)⟩⟩, ⟨.polynomial 5, [46, 98, 106, 99, 78], ⟨138, true, (32653/250000)⟩⟩, ⟨.polynomial 66, [50, 97, 37, 62, 87], ⟨457, true, (95053/1000000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (95053/1000000)⟩, ⟨138, true, (32653/250000)⟩, ⟨38, true, (25963/250000)⟩, ⟨68, true, (1329/8000)⟩, ⟨36, true, (176231/1000000)⟩, ⟨28, true, (1361/12500)⟩, ⟨468, true, (338251/1000000)⟩, ⟨359, true, (72089/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 71, [23, 94, 51, 61, 81], ⟨345, true, (124179/1000000)⟩⟩, ⟨.polynomial 6, [19, 92, 111, 100, 83], ⟨139, true, (66809/500000)⟩⟩, ⟨.polynomial 67, [40, 98, 59, 100, 22], ⟨578, true, (12367/100000)⟩⟩, ⟨.polynomial 9, [5, 97, 25, 103, 87], ⟨358, true, (101139/1000000)⟩⟩, ⟨.polynomial 11, [101, 20, 50, 25, 2, 116, 89], ⟨369, true, (62359/500000)⟩⟩, ⟨.polynomial 12, [95, 19, 101, 112, 6, 111, 81], ⟨137, true, (30201/200000)⟩⟩, ⟨.polynomial 60, [5, 34, 57, 32, 29, 112, 95], ⟨257, true, (189733/1000000)⟩⟩, ⟨.polynomial 72, [108, 109, 104, 20, 16, 110, 84], ⟨146, true, (16687/100000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (16687/100000)⟩, ⟨257, true, (189733/1000000)⟩, ⟨137, true, (30201/200000)⟩, ⟨369, true, (62359/500000)⟩, ⟨358, true, (101139/1000000)⟩, ⟨578, true, (12367/100000)⟩, ⟨139, true, (66809/500000)⟩, ⟨345, true, (124179/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, true, (16687/100000)⟩, ⟨257, true, (189733/1000000)⟩, ⟨137, true, (30201/200000)⟩, ⟨369, true, (62359/500000)⟩, ⟨358, true, (101139/1000000)⟩, ⟨578, true, (12367/100000)⟩, ⟨139, true, (66809/500000)⟩, ⟨345, true, (124179/1000000)⟩, ⟨457, true, (95053/1000000)⟩, ⟨138, true, (32653/250000)⟩, ⟨38, true, (25963/250000)⟩, ⟨68, true, (1329/8000)⟩, ⟨36, true, (176231/1000000)⟩, ⟨28, true, (1361/12500)⟩, ⟨468, true, (338251/1000000)⟩, ⟨359, true, (72089/200000)⟩, ⟨356, true, (96607/250000)⟩, ⟨279, true, (359509/1000000)⟩, ⟨127, true, (65263/200000)⟩, ⟨259, true, (352823/1000000)⟩, ⟨249, true, (114943/250000)⟩, ⟨234, true, (1919/5000)⟩, ⟨17, true, (337103/1000000)⟩, ⟨49, true, (371369/1000000)⟩, ⟨48, true, (443473/1000000)⟩, ⟨57, false, (557947/1000000)⟩, ⟨58, true, (178759/250000)⟩, ⟨35, true, (739799/1000000)⟩, ⟨37, true, (56387/250000)⟩, ⟨367, true, (128391/1000000)⟩, ⟨237, true, (89173/500000)⟩, ⟨478, true, (65221/500000)⟩, ⟨27, true, (132137/1000000)⟩, ⟨17, false, (589927/1000000)⟩, ⟨167, true, (101853/1000000)⟩, ⟨16, true, (32673/250000)⟩, ⟨567, true, (165037/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨57, true, (374909/1000000)⟩, ⟨356, false, (9481/15625)⟩, ⟨678, true, (25907/250000)⟩, ⟨123, true, (76123/200000)⟩, ⟨258, true, (232213/500000)⟩, ⟨45, true, (24763/62500)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 44, 45, 46, 49, 51, 56, 57, 59, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 15, [73, 76, 71, 19, 16, 77, 51], ⟨156, true, (79587/500000)⟩⟩, ⟨.polynomial 61, [38, 5, 41, 28, 12, 73, 40], ⟨78, true, (169233/1000000)⟩⟩, ⟨.polynomial 17, [83, 74, 20, 9, 82, 75, 55], ⟨147, true, (95253/500000)⟩⟩, ⟨.polynomial 18, [83, 18, 20, 10, 23, 75, 56], ⟨479, true, (160591/1000000)⟩⟩, ⟨.polynomial 20, [47, 75, 89, 79, 90, 77, 65], ⟨456, true, (210243/1000000)⟩⟩, ⟨.polynomial 62, [48, 75, 73, 33, 29, 77, 60], ⟨347, true, (4521/40000)⟩⟩, ⟨.polynomial 24, [95, 20, 48, 92, 19, 1, 61], ⟨246, true, (22883/125000)⟩⟩, ⟨.polynomial 25, [97, 15, 34, 87, 96, 1, 60], ⟨47, true, (144989/1000000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (144989/1000000)⟩, ⟨246, true, (22883/125000)⟩, ⟨347, true, (4521/40000)⟩, ⟨456, true, (210243/1000000)⟩, ⟨479, true, (160591/1000000)⟩, ⟨147, true, (95253/500000)⟩, ⟨78, true, (169233/1000000)⟩, ⟨156, true, (79587/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [29, 72, 89, 78, 49, 39, 56], ⟨278, true, (156491/1000000)⟩⟩, ⟨.polynomial 30, [21, 44, 80], ⟨13, true, (399923/1000000)⟩⟩, ⟨.polynomial 31, [96, 95, 5], ⟨45, true, (396243/1000000)⟩⟩, ⟨.polynomial 32, [3, 9, 42], ⟨48, true, (55583/125000)⟩⟩, ⟨.polynomial 63, [42, 92, 6], ⟨234, true, (384371/1000000)⟩⟩, ⟨.polynomial 34, [43, 14, 85], ⟨235, true, (461079/1000000)⟩⟩, ⟨.polynomial 68, [15, 5, 19], ⟨258, true, (234947/500000)⟩⟩, ⟨.polynomial 38, [9, 84, 11], ⟨349, true, (45827/125000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (45827/125000)⟩, ⟨258, true, (234947/500000)⟩, ⟨235, true, (461079/1000000)⟩, ⟨234, true, (384371/1000000)⟩, ⟨48, true, (55583/125000)⟩, ⟨45, true, (396243/1000000)⟩, ⟨13, true, (399923/1000000)⟩, ⟨278, true, (156491/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [52, 21, 56], ⟨568, true, (78467/200000)⟩⟩, ⟨.polynomial 64, [39, 42], ⟨15, true, (76623/500000)⟩⟩, ⟨.polynomial 65, [5], ⟨123, true, (384371/1000000)⟩⟩, ⟨.polynomial 74, [26], ⟨135, false, (875821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 36, 105, 32, 104, 26, 85], ⟨169, true, (97309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 93, 59, 49, 3, 94], ⟨157, true, (15707/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 94, 60, 50, 106, 28, 87], ⟨179, true, (110373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [84, 94, 58, 35, 46, 7, 89], ⟨469, true, (186407/1000000)⟩⟩]
def state43 : List Endpoint := [⟨469, true, (186407/1000000)⟩, ⟨179, true, (110373/1000000)⟩, ⟨157, true, (15707/62500)⟩, ⟨169, true, (97309/1000000)⟩, ⟨135, false, (875821/1000000)⟩, ⟨123, true, (384371/1000000)⟩, ⟨15, true, (76623/500000)⟩, ⟨568, true, (78467/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [85, 95, 59, 36, 22, 94, 88], ⟨678, true, (51871/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [85, 20, 110, 111, 13, 51], ⟨68, true, (20787/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [86, 21, 111, 112, 116, 13, 12], ⟨236, true, (93781/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [84, 3, 110, 113, 59, 107, 44], ⟨267, true, (131901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [83, 11, 2, 113, 90, 32], ⟨356, false, (606467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [84, 34, 27, 67, 18, 97], ⟨457, true, (95687/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [63, 64, 67, 65, 40, 39, 100], ⟨368, true, (101539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [85, 25, 111, 61, 120, 58, 20], ⟨57, true, (375613/1000000)⟩⟩]
def state44 : List Endpoint := [⟨57, true, (375613/1000000)⟩, ⟨368, true, (101539/1000000)⟩, ⟨457, true, (95687/1000000)⟩, ⟨356, false, (606467/1000000)⟩, ⟨267, true, (131901/1000000)⟩, ⟨236, true, (93781/500000)⟩, ⟨68, true, (20787/125000)⟩, ⟨678, true, (51871/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨57, true, (375613/1000000)⟩, ⟨368, true, (101539/1000000)⟩, ⟨457, true, (95687/1000000)⟩, ⟨356, false, (606467/1000000)⟩, ⟨267, true, (131901/1000000)⟩, ⟨236, true, (93781/500000)⟩, ⟨678, true, (51871/500000)⟩, ⟨469, true, (186407/1000000)⟩, ⟨179, true, (110373/1000000)⟩, ⟨157, true, (15707/62500)⟩, ⟨169, true, (97309/1000000)⟩, ⟨135, false, (875821/1000000)⟩, ⟨123, true, (384371/1000000)⟩, ⟨258, true, (234947/500000)⟩, ⟨234, true, (384371/1000000)⟩, ⟨45, true, (396243/1000000)⟩, ⟨13, true, (399923/1000000)⟩, ⟨47, true, (144989/1000000)⟩, ⟨246, true, (22883/125000)⟩, ⟨347, true, (4521/40000)⟩, ⟨456, true, (210243/1000000)⟩, ⟨479, true, (160591/1000000)⟩, ⟨147, true, (95253/500000)⟩, ⟨78, true, (169233/1000000)⟩, ⟨156, true, (79587/500000)⟩, ⟨146, true, (16687/100000)⟩, ⟨137, true, (30201/200000)⟩, ⟨369, true, (62359/500000)⟩, ⟨358, true, (101139/1000000)⟩, ⟨578, true, (12367/100000)⟩, ⟨38, true, (25963/250000)⟩, ⟨36, true, (176231/1000000)⟩, ⟨468, true, (338251/1000000)⟩, ⟨359, true, (72089/200000)⟩, ⟨356, true, (96607/250000)⟩, ⟨279, true, (359509/1000000)⟩, ⟨259, true, (352823/1000000)⟩, ⟨35, true, (739799/1000000)⟩, ⟨367, true, (128391/1000000)⟩, ⟨237, true, (89173/500000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 42, 44, 46, 47, 48, 49, 51, 59, 61, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [50, 19, 76, 39, 83, 31, 82], ⟨67, true, (13091/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [51, 20, 77, 40, 76, 35, 21], ⟨567, true, (166029/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [52, 21, 78, 41, 38, 35, 65], ⟨579, true, (175181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [51, 70, 77, 8, 39, 36, 64], ⟨569, true, (83649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 71, 78, 9, 39, 69, 12], ⟨679, true, (135491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 32, 77, 10, 89, 21, 85], ⟨16, true, (130907/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [51, 30, 80, 81, 82, 8, 28], ⟨467, true, (52159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 28, 72, 26, 74, 32, 17], ⟨167, true, (10199/100000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (10199/100000)⟩, ⟨467, true, (52159/500000)⟩, ⟨16, true, (130907/1000000)⟩, ⟨679, true, (135491/1000000)⟩, ⟨569, true, (83649/500000)⟩, ⟨579, true, (175181/1000000)⟩, ⟨567, true, (166029/1000000)⟩, ⟨67, true, (13091/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [19, 17, 34, 76, 65, 60], ⟨17, false, (147477/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [12, 7, 47, 77, 95, 94, 92], ⟨27, true, (16547/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 48, 78, 80, 74, 42], ⟨478, true, (8163/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 71, 0, 33, 25, 23, 89], ⟨237, true, (7181/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 72, 41, 21, 46, 79, 13], ⟨367, true, (128829/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 19, 42, 11, 50, 44, 43], ⟨37, true, (226321/1000000)⟩⟩, ⟨.polynomial 42, [13, 1], ⟨35, true, (740407/1000000)⟩⟩, ⟨.polynomial 43, [14, 21], ⟨58, true, (17883/25000)⟩⟩]
def state46 : List Endpoint := [⟨58, true, (17883/25000)⟩, ⟨35, true, (740407/1000000)⟩, ⟨37, true, (226321/1000000)⟩, ⟨367, true, (128829/1000000)⟩, ⟨237, true, (7181/40000)⟩, ⟨478, true, (8163/62500)⟩, ⟨27, true, (16547/125000)⟩, ⟨17, false, (147477/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 44, [2, 33, 35], ⟨34, true, (96867/200000)⟩⟩, ⟨.polynomial 45, [75, 17, 85], ⟨37, false, (203941/500000)⟩⟩, ⟨.polynomial 45, [76, 4, 86], ⟨57, false, (278587/500000)⟩⟩, ⟨.polynomial 46, [50, 13, 86], ⟨13, true, (200069/500000)⟩⟩, ⟨.polynomial 47, [37, 43, 9], ⟨48, true, (44483/100000)⟩⟩, ⟨.polynomial 48, [103, 100, 28], ⟨49, true, (372407/1000000)⟩⟩, ⟨.polynomial 49, [16, 21, 14], ⟨17, true, (2701/8000)⟩⟩, ⟨.polynomial 50, [11, 99, 42], ⟨234, true, (7711/20000)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (7711/20000)⟩, ⟨17, true, (2701/8000)⟩, ⟨49, true, (372407/1000000)⟩, ⟨48, true, (44483/100000)⟩, ⟨13, true, (200069/500000)⟩, ⟨57, false, (278587/500000)⟩, ⟨37, false, (203941/500000)⟩, ⟨34, true, (96867/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [42, 96, 31], ⟨249, true, (462471/1000000)⟩⟩, ⟨.polynomial 54, [100, 97, 21], ⟨259, true, (176649/500000)⟩⟩, ⟨.polynomial 55, [100, 30, 18], ⟨127, true, (326891/1000000)⟩⟩, ⟨.polynomial 56, [31, 99, 22], ⟨279, true, (45049/125000)⟩⟩, ⟨.polynomial 69, [47, 15, 21], ⟨346, true, (86543/250000)⟩⟩, ⟨.polynomial 57, [97, 16, 27], ⟨356, true, (193929/500000)⟩⟩, ⟨.polynomial 58, [98, 95, 27], ⟨359, true, (361181/1000000)⟩⟩, ⟨.polynomial 59, [24, 20, 37], ⟨468, true, (84667/250000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (84667/250000)⟩, ⟨359, true, (361181/1000000)⟩, ⟨356, true, (193929/500000)⟩, ⟨346, true, (86543/250000)⟩, ⟨279, true, (45049/125000)⟩, ⟨127, true, (326891/1000000)⟩, ⟨259, true, (176649/500000)⟩, ⟨249, true, (462471/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨468, true, (84667/250000)⟩, ⟨359, true, (361181/1000000)⟩, ⟨356, true, (193929/500000)⟩, ⟨346, true, (86543/250000)⟩, ⟨279, true, (45049/125000)⟩, ⟨127, true, (326891/1000000)⟩, ⟨259, true, (176649/500000)⟩, ⟨249, true, (462471/1000000)⟩, ⟨234, true, (7711/20000)⟩, ⟨17, true, (2701/8000)⟩, ⟨49, true, (372407/1000000)⟩, ⟨48, true, (44483/100000)⟩, ⟨13, true, (200069/500000)⟩, ⟨57, false, (278587/500000)⟩, ⟨37, false, (203941/500000)⟩, ⟨34, true, (96867/200000)⟩, ⟨58, true, (17883/25000)⟩, ⟨35, true, (740407/1000000)⟩, ⟨37, true, (226321/1000000)⟩, ⟨367, true, (128829/1000000)⟩, ⟨237, true, (7181/40000)⟩, ⟨478, true, (8163/62500)⟩, ⟨27, true, (16547/125000)⟩, ⟨17, false, (147477/250000)⟩, ⟨167, true, (10199/100000)⟩, ⟨16, true, (130907/1000000)⟩, ⟨567, true, (166029/1000000)⟩, ⟨67, true, (13091/125000)⟩, ⟨57, true, (375613/1000000)⟩, ⟨356, false, (606467/1000000)⟩, ⟨678, true, (51871/500000)⟩, ⟨169, true, (97309/1000000)⟩, ⟨123, true, (384371/1000000)⟩, ⟨258, true, (234947/500000)⟩, ⟨45, true, (396243/1000000)⟩, ⟨78, true, (169233/1000000)⟩, ⟨358, true, (101139/1000000)⟩, ⟨578, true, (12367/100000)⟩, ⟨38, true, (25963/250000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 31, 32, 35, 38, 42, 44, 45, 47, 55, 60, 61, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [85, 16, 84, 38, 57], ⟨28, true, (27239/250000)⟩⟩, ⟨.polynomial 70, [18, 28, 19, 81, 14], ⟨36, true, (35389/200000)⟩⟩, ⟨.polynomial 3, [83, 18, 13, 82, 57], ⟨68, true, (166361/1000000)⟩⟩, ⟨.polynomial 4, [88, 39, 20, 80, 51], ⟨38, true, (103937/1000000)⟩⟩, ⟨.polynomial 5, [36, 73, 81, 74, 53], ⟨138, true, (131141/1000000)⟩⟩, ⟨.polynomial 71, [22, 68, 39, 41, 55], ⟨345, true, (124283/1000000)⟩⟩, ⟨.polynomial 75, [40, 43, 34, 69, 56], ⟨457, true, (47881/500000)⟩⟩, ⟨.polynomial 6, [19, 67, 86, 75, 58], ⟨139, true, (66909/500000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (66909/500000)⟩, ⟨457, true, (47881/500000)⟩, ⟨345, true, (124283/1000000)⟩, ⟨138, true, (131141/1000000)⟩, ⟨38, true, (103937/1000000)⟩, ⟨68, true, (166361/1000000)⟩, ⟨36, true, (35389/200000)⟩, ⟨28, true, (27239/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 67, [36, 73, 43, 75, 22], ⟨578, true, (31057/250000)⟩⟩, ⟨.polynomial 9, [5, 72, 25, 78, 62], ⟨358, true, (1581/15625)⟩⟩, ⟨.polynomial 11, [76, 20, 41, 25, 2, 91, 64], ⟨369, true, (125113/1000000)⟩⟩, ⟨.polynomial 12, [70, 19, 76, 87, 6, 86, 56], ⟨137, true, (151327/1000000)⟩⟩, ⟨.polynomial 60, [6, 34, 46, 32, 29, 87, 70], ⟨257, true, (190431/1000000)⟩⟩, ⟨.polynomial 72, [83, 84, 79, 20, 16, 85, 59], ⟨146, true, (33469/200000)⟩⟩, ⟨.polynomial 15, [82, 85, 80, 20, 16, 86, 60], ⟨156, true, (159409/1000000)⟩⟩, ⟨.polynomial 61, [42, 5, 45, 32, 12, 82, 44], ⟨78, true, (169637/1000000)⟩⟩]
def state50 : List Endpoint := [⟨78, true, (169637/1000000)⟩, ⟨156, true, (159409/1000000)⟩, ⟨146, true, (33469/200000)⟩, ⟨257, true, (190431/1000000)⟩, ⟨137, true, (151327/1000000)⟩, ⟨369, true, (125113/1000000)⟩, ⟨358, true, (1581/15625)⟩, ⟨578, true, (31057/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 17, [92, 83, 21, 10, 91, 84, 64], ⟨147, true, (95323/500000)⟩⟩, ⟨.polynomial 18, [92, 18, 21, 11, 24, 84, 65], ⟨479, true, (161211/1000000)⟩⟩, ⟨.polynomial 20, [52, 84, 98, 88, 99, 86, 74], ⟨456, true, (26281/125000)⟩⟩, ⟨.polynomial 62, [53, 84, 82, 37, 30, 86, 69], ⟨347, true, (22651/200000)⟩⟩, ⟨.polynomial 24, [104, 20, 53, 101, 19, 1, 70], ⟨246, true, (45949/250000)⟩⟩, ⟨.polynomial 25, [106, 14, 38, 96, 105, 1, 69], ⟨47, true, (145237/1000000)⟩⟩, ⟨.polynomial 28, [30, 81, 98, 87, 54, 43, 65], ⟨278, true, (39327/250000)⟩⟩, ⟨.polynomial 30, [21, 48, 89], ⟨13, true, (100213/250000)⟩⟩]
def state51 : List Endpoint := [⟨13, true, (100213/250000)⟩, ⟨278, true, (39327/250000)⟩, ⟨47, true, (145237/1000000)⟩, ⟨246, true, (45949/250000)⟩, ⟨347, true, (22651/200000)⟩, ⟨456, true, (26281/125000)⟩, ⟨479, true, (161211/1000000)⟩, ⟨147, true, (95323/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [105, 104, 5], ⟨45, true, (49531/125000)⟩⟩, ⟨.polynomial 32, [3, 9, 46], ⟨48, true, (222741/500000)⟩⟩, ⟨.polynomial 63, [46, 101, 6], ⟨234, true, (19289/50000)⟩⟩, ⟨.polynomial 34, [47, 14, 94], ⟨235, true, (115739/250000)⟩⟩, ⟨.polynomial 68, [15, 5, 19], ⟨258, true, (471967/1000000)⟩⟩, ⟨.polynomial 38, [9, 93, 11], ⟨349, true, (183733/500000)⟩⟩, ⟨.polynomial 73, [56, 21, 60], ⟨568, true, (393999/1000000)⟩⟩, ⟨.polynomial 64, [40, 44], ⟨15, true, (76869/500000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (76869/500000)⟩, ⟨568, true, (393999/1000000)⟩, ⟨349, true, (183733/500000)⟩, ⟨258, true, (471967/1000000)⟩, ⟨235, true, (115739/250000)⟩, ⟨234, true, (19289/50000)⟩, ⟨48, true, (222741/500000)⟩, ⟨45, true, (49531/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 65, [5], ⟨123, true, (19289/50000)⟩⟩, ⟨.polynomial 74, [27], ⟨135, false, (875717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 36, 114, 32, 113, 26, 94], ⟨169, true, (9733/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [92, 102, 63, 53, 3, 103], ⟨157, true, (125903/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 103, 64, 54, 115, 28, 96], ⟨179, true, (27623/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [93, 103, 62, 35, 47, 7, 98], ⟨469, true, (186811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 104, 63, 36, 22, 103, 97], ⟨678, true, (103799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [94, 20, 119, 120, 13, 55], ⟨68, true, (83227/500000)⟩⟩]
def state53 : List Endpoint := [⟨68, true, (83227/500000)⟩, ⟨678, true, (103799/1000000)⟩, ⟨469, true, (186811/1000000)⟩, ⟨179, true, (27623/250000)⟩, ⟨157, true, (125903/500000)⟩, ⟨169, true, (9733/100000)⟩, ⟨135, false, (875717/1000000)⟩, ⟨123, true, (19289/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨68, true, (83227/500000)⟩, ⟨678, true, (103799/1000000)⟩, ⟨469, true, (186811/1000000)⟩, ⟨179, true, (27623/250000)⟩, ⟨157, true, (125903/500000)⟩, ⟨169, true, (9733/100000)⟩, ⟨135, false, (875717/1000000)⟩, ⟨123, true, (19289/50000)⟩, ⟨568, true, (393999/1000000)⟩, ⟨258, true, (471967/1000000)⟩, ⟨235, true, (115739/250000)⟩, ⟨234, true, (19289/50000)⟩, ⟨45, true, (49531/125000)⟩, ⟨13, true, (100213/250000)⟩, ⟨47, true, (145237/1000000)⟩, ⟨246, true, (45949/250000)⟩, ⟨347, true, (22651/200000)⟩, ⟨456, true, (26281/125000)⟩, ⟨479, true, (161211/1000000)⟩, ⟨147, true, (95323/500000)⟩, ⟨78, true, (169637/1000000)⟩, ⟨156, true, (159409/1000000)⟩, ⟨146, true, (33469/200000)⟩, ⟨137, true, (151327/1000000)⟩, ⟨369, true, (125113/1000000)⟩, ⟨358, true, (1581/15625)⟩, ⟨578, true, (31057/250000)⟩, ⟨138, true, (131141/1000000)⟩, ⟨38, true, (103937/1000000)⟩, ⟨36, true, (35389/200000)⟩, ⟨468, true, (84667/250000)⟩, ⟨359, true, (361181/1000000)⟩, ⟨356, true, (193929/500000)⟩, ⟨279, true, (45049/125000)⟩, ⟨259, true, (176649/500000)⟩, ⟨35, true, (740407/1000000)⟩, ⟨367, true, (128829/1000000)⟩, ⟨237, true, (7181/40000)⟩, ⟨27, true, (16547/125000)⟩, ⟨17, false, (147477/250000)⟩, ⟨167, true, (10199/100000)⟩, ⟨16, true, (130907/1000000)⟩, ⟨67, true, (13091/125000)⟩, ⟨57, true, (375613/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 35, 36, 38, 40, 41, 42, 44, 46, 57, 59, 60, 62, 63, 64, 65, 67, 68, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 17, 84, 85, 89, 11, 10], ⟨236, true, (188033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [57, 3, 83, 86, 39, 80, 34], ⟨267, true, (66037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [56, 10, 2, 86, 63, 27], ⟨356, false, (18947/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [57, 29, 23, 46, 15, 70], ⟨457, true, (19203/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [43, 44, 46, 45, 32, 31, 73], ⟨368, true, (50831/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 21, 84, 42, 93, 40, 17], ⟨57, true, (37591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [59, 22, 85, 43, 92, 35, 91], ⟨67, true, (26207/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 23, 86, 44, 85, 39, 24], ⟨567, true, (166441/1000000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (166441/1000000)⟩, ⟨67, true, (26207/250000)⟩, ⟨57, true, (37591/100000)⟩, ⟨368, true, (50831/500000)⟩, ⟨457, true, (19203/200000)⟩, ⟨356, false, (18947/31250)⟩, ⟨267, true, (66037/500000)⟩, ⟨236, true, (188033/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [61, 24, 87, 45, 42, 39, 74], ⟨579, true, (175457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 79, 86, 8, 43, 40, 73], ⟨569, true, (41867/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 80, 87, 9, 43, 78, 13], ⟨679, true, (67831/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 35, 86, 10, 98, 24, 94], ⟨16, true, (65511/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 33, 89, 90, 91, 8, 31], ⟨467, true, (104371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 31, 81, 29, 83, 35, 18], ⟨167, true, (3189/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 37, 85, 74, 69], ⟨17, false, (5899/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [12, 7, 51, 86, 104, 103, 101], ⟨27, true, (132521/1000000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (132521/1000000)⟩, ⟨17, false, (5899/10000)⟩, ⟨167, true, (3189/31250)⟩, ⟨467, true, (104371/1000000)⟩, ⟨16, true, (65511/500000)⟩, ⟨679, true, (67831/500000)⟩, ⟨569, true, (41867/250000)⟩, ⟨579, true, (175457/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 52, 87, 89, 83, 46], ⟨478, true, (65341/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [63, 80, 0, 36, 28, 24, 98], ⟨237, true, (44993/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 81, 44, 22, 50, 88, 13], ⟨367, true, (129033/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 20, 45, 11, 54, 48, 47], ⟨37, true, (56687/250000)⟩⟩, ⟨.polynomial 42, [13, 1], ⟨35, true, (740711/1000000)⟩⟩, ⟨.polynomial 43, [14, 22], ⟨58, true, (715477/1000000)⟩⟩, ⟨.polynomial 44, [2, 36, 38], ⟨34, true, (12131/25000)⟩⟩, ⟨.polynomial 45, [84, 17, 94], ⟨37, false, (81517/200000)⟩⟩]
def state56 : List Endpoint := [⟨37, false, (81517/200000)⟩, ⟨34, true, (12131/25000)⟩, ⟨58, true, (715477/1000000)⟩, ⟨35, true, (740711/1000000)⟩, ⟨37, true, (56687/250000)⟩, ⟨367, true, (129033/1000000)⟩, ⟨237, true, (44993/250000)⟩, ⟨478, true, (65341/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨37, false, (81517/200000)⟩, ⟨34, true, (12131/25000)⟩, ⟨58, true, (715477/1000000)⟩, ⟨35, true, (740711/1000000)⟩, ⟨37, true, (56687/250000)⟩, ⟨367, true, (129033/1000000)⟩, ⟨237, true, (44993/250000)⟩, ⟨478, true, (65341/500000)⟩, ⟨27, true, (132521/1000000)⟩, ⟨17, false, (5899/10000)⟩, ⟨167, true, (3189/31250)⟩, ⟨467, true, (104371/1000000)⟩, ⟨16, true, (65511/500000)⟩, ⟨679, true, (67831/500000)⟩, ⟨569, true, (41867/250000)⟩, ⟨579, true, (175457/1000000)⟩, ⟨567, true, (166441/1000000)⟩, ⟨67, true, (26207/250000)⟩, ⟨57, true, (37591/100000)⟩, ⟨356, false, (18947/31250)⟩, ⟨267, true, (66037/500000)⟩, ⟨678, true, (103799/1000000)⟩, ⟨469, true, (186811/1000000)⟩, ⟨169, true, (9733/100000)⟩, ⟨123, true, (19289/50000)⟩, ⟨258, true, (471967/1000000)⟩, ⟨45, true, (49531/125000)⟩, ⟨47, true, (145237/1000000)⟩, ⟨246, true, (45949/250000)⟩, ⟨347, true, (22651/200000)⟩, ⟨78, true, (169637/1000000)⟩, ⟨358, true, (1581/15625)⟩, ⟨578, true, (31057/250000)⟩, ⟨38, true, (103937/1000000)⟩, ⟨36, true, (35389/200000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 29, 31, 33, 36, 38, 39, 40, 44, 49, 50, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [52, 4, 62], ⟨57, false, (556747/1000000)⟩⟩, ⟨.polynomial 46, [35, 13, 62], ⟨13, true, (400967/1000000)⟩⟩, ⟨.polynomial 47, [29, 32, 9], ⟨48, true, (111389/250000)⟩⟩, ⟨.polynomial 48, [79, 76, 25], ⟨49, true, (372811/1000000)⟩⟩, ⟨.polynomial 49, [16, 21, 14], ⟨17, true, (168949/500000)⟩⟩, ⟨.polynomial 50, [11, 75, 34], ⟨234, true, (386227/1000000)⟩⟩, ⟨.polynomial 52, [34, 72, 28], ⟨249, true, (463607/1000000)⟩⟩, ⟨.polynomial 54, [76, 73, 21], ⟨259, true, (88367/250000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (88367/250000)⟩, ⟨249, true, (463607/1000000)⟩, ⟨234, true, (386227/1000000)⟩, ⟨17, true, (168949/500000)⟩, ⟨49, true, (372811/1000000)⟩, ⟨48, true, (111389/250000)⟩, ⟨13, true, (400967/1000000)⟩, ⟨57, false, (556747/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 55, [76, 28, 18], ⟨127, true, (163561/500000)⟩⟩, ⟨.polynomial 56, [29, 75, 22], ⟨279, true, (11273/31250)⟩⟩, ⟨.polynomial 69, [39, 15, 21], ⟨346, true, (346659/1000000)⟩⟩, ⟨.polynomial 57, [73, 16, 27], ⟨356, true, (194237/500000)⟩⟩, ⟨.polynomial 58, [74, 71, 27], ⟨359, true, (361457/1000000)⟩⟩, ⟨.polynomial 59, [24, 20, 34], ⟨468, true, (84713/250000)⟩⟩, ⟨.polynomial 1, [94, 16, 93, 47, 66], ⟨28, true, (108999/1000000)⟩⟩, ⟨.polynomial 70, [18, 32, 19, 90, 14], ⟨36, true, (88671/500000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (88671/500000)⟩, ⟨28, true, (108999/1000000)⟩, ⟨468, true, (84713/250000)⟩, ⟨359, true, (361457/1000000)⟩, ⟨356, true, (194237/500000)⟩, ⟨346, true, (346659/1000000)⟩, ⟨279, true, (11273/31250)⟩, ⟨127, true, (163561/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 3, [92, 18, 13, 91, 66], ⟨68, true, (166487/1000000)⟩⟩, ⟨.polynomial 4, [97, 48, 20, 89, 60], ⟨38, true, (5199/50000)⟩⟩, ⟨.polynomial 5, [42, 82, 90, 83, 62], ⟨138, true, (131339/1000000)⟩⟩, ⟨.polynomial 71, [22, 77, 45, 50, 64], ⟨345, true, (7771/62500)⟩⟩, ⟨.polynomial 75, [46, 52, 38, 78, 65], ⟨457, true, (96047/1000000)⟩⟩, ⟨.polynomial 6, [19, 76, 95, 84, 67], ⟨139, true, (26787/200000)⟩⟩, ⟨.polynomial 67, [40, 82, 52, 84, 22], ⟨578, true, (124479/1000000)⟩⟩, ⟨.polynomial 9, [5, 81, 25, 87, 71], ⟨358, true, (101209/1000000)⟩⟩]
def state59 : List Endpoint := [⟨358, true, (101209/1000000)⟩, ⟨578, true, (124479/1000000)⟩, ⟨139, true, (26787/200000)⟩, ⟨457, true, (96047/1000000)⟩, ⟨345, true, (7771/62500)⟩, ⟨138, true, (131339/1000000)⟩, ⟨38, true, (5199/50000)⟩, ⟨68, true, (166487/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 11, [85, 20, 47, 25, 2, 100, 73], ⟨369, true, (31327/250000)⟩⟩, ⟨.polynomial 12, [79, 19, 85, 96, 6, 95, 65], ⟨137, true, (3029/20000)⟩⟩, ⟨.polynomial 60, [6, 34, 52, 32, 29, 96, 79], ⟨257, true, (190713/1000000)⟩⟩, ⟨.polynomial 72, [92, 93, 88, 20, 16, 94, 68], ⟨146, true, (33509/200000)⟩⟩, ⟨.polynomial 15, [91, 94, 89, 20, 16, 95, 69], ⟨156, true, (79753/500000)⟩⟩, ⟨.polynomial 61, [46, 5, 50, 32, 12, 91, 48], ⟨78, true, (33969/200000)⟩⟩, ⟨.polynomial 17, [101, 92, 21, 10, 100, 93, 73], ⟨147, true, (47677/250000)⟩⟩, ⟨.polynomial 18, [101, 18, 21, 11, 24, 93, 74], ⟨479, true, (161467/1000000)⟩⟩]
def state60 : List Endpoint := [⟨479, true, (161467/1000000)⟩, ⟨147, true, (47677/250000)⟩, ⟨78, true, (33969/200000)⟩, ⟨156, true, (79753/500000)⟩, ⟨146, true, (33509/200000)⟩, ⟨257, true, (190713/1000000)⟩, ⟨137, true, (3029/20000)⟩, ⟨369, true, (31327/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 20, [58, 93, 107, 97, 108, 95, 83], ⟨456, true, (210249/1000000)⟩⟩, ⟨.polynomial 62, [59, 93, 91, 37, 30, 95, 78], ⟨347, true, (56689/500000)⟩⟩, ⟨.polynomial 24, [113, 20, 59, 110, 19, 1, 79], ⟨246, true, (36817/200000)⟩⟩, ⟨.polynomial 25, [115, 14, 38, 105, 114, 1, 78], ⟨47, true, (29071/200000)⟩⟩, ⟨.polynomial 76, [88, 20, 111], ⟨356, false, (606153/1000000)⟩⟩, ⟨.polynomial 30, [21, 49, 98], ⟨13, true, (100341/250000)⟩⟩, ⟨.polynomial 31, [114, 113, 5], ⟨45, true, (396249/1000000)⟩⟩, ⟨.polynomial 63, [45, 109, 5], ⟨234, true, (7727/20000)⟩⟩]
def state61 : List Endpoint := [⟨234, true, (7727/20000)⟩, ⟨45, true, (396249/1000000)⟩, ⟨13, true, (100341/250000)⟩, ⟨356, false, (606153/1000000)⟩, ⟨47, true, (29071/200000)⟩, ⟨246, true, (36817/200000)⟩, ⟨347, true, (56689/500000)⟩, ⟨456, true, (210249/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨234, true, (7727/20000)⟩, ⟨45, true, (396249/1000000)⟩, ⟨13, true, (100341/250000)⟩, ⟨356, false, (606153/1000000)⟩, ⟨47, true, (29071/200000)⟩, ⟨246, true, (36817/200000)⟩, ⟨347, true, (56689/500000)⟩, ⟨456, true, (210249/1000000)⟩, ⟨479, true, (161467/1000000)⟩, ⟨147, true, (47677/250000)⟩, ⟨78, true, (33969/200000)⟩, ⟨156, true, (79753/500000)⟩, ⟨146, true, (33509/200000)⟩, ⟨257, true, (190713/1000000)⟩, ⟨137, true, (3029/20000)⟩, ⟨369, true, (31327/250000)⟩, ⟨358, true, (101209/1000000)⟩, ⟨578, true, (124479/1000000)⟩, ⟨139, true, (26787/200000)⟩, ⟨345, true, (7771/62500)⟩, ⟨138, true, (131339/1000000)⟩, ⟨38, true, (5199/50000)⟩, ⟨36, true, (88671/500000)⟩, ⟨468, true, (84713/250000)⟩, ⟨359, true, (361457/1000000)⟩, ⟨356, true, (194237/500000)⟩, ⟨279, true, (11273/31250)⟩, ⟨259, true, (88367/250000)⟩, ⟨17, true, (168949/500000)⟩, ⟨49, true, (372811/1000000)⟩, ⟨57, false, (556747/1000000)⟩, ⟨35, true, (740711/1000000)⟩, ⟨37, true, (56687/250000)⟩, ⟨367, true, (129033/1000000)⟩, ⟨237, true, (44993/250000)⟩, ⟨27, true, (132521/1000000)⟩, ⟨17, false, (5899/10000)⟩, ⟨167, true, (3189/31250)⟩, ⟨16, true, (65511/500000)⟩, ⟨67, true, (26207/250000)⟩, ⟨57, true, (37591/100000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 35, 36, 39, 43, 44, 45, 46, 48, 49, 50, 52, 57, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 34, [34, 13, 68], ⟨235, true, (92737/200000)⟩⟩, ⟨.polynomial 38, [7, 66, 9], ⟨349, true, (73569/200000)⟩⟩, ⟨.polynomial 64, [30, 32], ⟨15, true, (154003/1000000)⟩⟩, ⟨.polynomial 65, [3], ⟨123, true, (7727/20000)⟩⟩, ⟨.polynomial 74, [23], ⟨135, false, (54729/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 30, 86, 27, 85, 23, 66], ⟨169, true, (97343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 74, 46, 38, 3, 75], ⟨157, true, (12601/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 75, 47, 39, 87, 25, 68], ⟨179, true, (27639/250000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (27639/250000)⟩, ⟨157, true, (12601/50000)⟩, ⟨169, true, (97343/1000000)⟩, ⟨135, false, (54729/62500)⟩, ⟨123, true, (7727/20000)⟩, ⟨15, true, (154003/1000000)⟩, ⟨349, true, (73569/200000)⟩, ⟨235, true, (92737/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [65, 75, 46, 30, 37, 6, 70], ⟨469, true, (186991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 76, 47, 31, 19, 75, 69], ⟨678, true, (25957/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [66, 17, 91, 92, 96, 10, 9], ⟨236, true, (9411/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [64, 2, 90, 93, 46, 87, 37], ⟨267, true, (66077/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [63, 29, 22, 52, 13, 76], ⟨457, true, (601/6250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [49, 50, 52, 51, 34, 33, 79], ⟨368, true, (6357/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [64, 20, 90, 48, 99, 45, 15], ⟨57, true, (11751/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [65, 21, 91, 49, 98, 37, 97], ⟨67, true, (26221/250000)⟩⟩]
def state63 : List Endpoint := [⟨67, true, (26221/250000)⟩, ⟨57, true, (11751/31250)⟩, ⟨368, true, (6357/62500)⟩, ⟨457, true, (601/6250)⟩, ⟨267, true, (66077/500000)⟩, ⟨236, true, (9411/50000)⟩, ⟨678, true, (25957/250000)⟩, ⟨469, true, (186991/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 22, 92, 50, 91, 41, 23], ⟨567, true, (10413/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [67, 23, 93, 51, 44, 41, 80], ⟨579, true, (175573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 85, 92, 7, 45, 42, 79], ⟨569, true, (167531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 86, 93, 8, 45, 84, 11], ⟨679, true, (135733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 35, 92, 9, 104, 22, 100], ⟨16, true, (26217/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [66, 32, 95, 96, 97, 8, 30], ⟨467, true, (52197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 30, 87, 28, 89, 34, 16], ⟨167, true, (102073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [18, 16, 37, 91, 80, 75], ⟨17, false, (73737/125000)⟩⟩]
def state64 : List Endpoint := [⟨17, false, (73737/125000)⟩, ⟨167, true, (102073/1000000)⟩, ⟨467, true, (52197/500000)⟩, ⟨16, true, (26217/200000)⟩, ⟨679, true, (135733/1000000)⟩, ⟨569, true, (167531/1000000)⟩, ⟨579, true, (175573/1000000)⟩, ⟨567, true, (10413/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [27, 7, 57, 92, 110, 109, 107], ⟨27, true, (66297/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [28, 8, 58, 93, 95, 89, 48], ⟨478, true, (817/6250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [69, 86, 0, 35, 26, 22, 104], ⟨237, true, (180157/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 87, 44, 20, 52, 94, 13], ⟨367, true, (129121/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [69, 18, 45, 11, 59, 50, 49], ⟨37, true, (28371/125000)⟩⟩, ⟨.polynomial 42, [13, 1], ⟨35, true, (148171/200000)⟩⟩, ⟨.polynomial 43, [14, 20], ⟨58, true, (357781/500000)⟩⟩, ⟨.polynomial 44, [2, 35, 37], ⟨34, true, (485701/1000000)⟩⟩]
def state65 : List Endpoint := [⟨34, true, (485701/1000000)⟩, ⟨58, true, (357781/500000)⟩, ⟨35, true, (148171/200000)⟩, ⟨37, true, (28371/125000)⟩, ⟨367, true, (129121/1000000)⟩, ⟨237, true, (180157/1000000)⟩, ⟨478, true, (817/6250)⟩, ⟨27, true, (66297/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨34, true, (485701/1000000)⟩, ⟨58, true, (357781/500000)⟩, ⟨35, true, (148171/200000)⟩, ⟨37, true, (28371/125000)⟩, ⟨367, true, (129121/1000000)⟩, ⟨237, true, (180157/1000000)⟩, ⟨478, true, (817/6250)⟩, ⟨27, true, (66297/500000)⟩, ⟨17, false, (73737/125000)⟩, ⟨167, true, (102073/1000000)⟩, ⟨467, true, (52197/500000)⟩, ⟨16, true, (26217/200000)⟩, ⟨679, true, (135733/1000000)⟩, ⟨569, true, (167531/1000000)⟩, ⟨579, true, (175573/1000000)⟩, ⟨567, true, (10413/62500)⟩, ⟨67, true, (26221/250000)⟩, ⟨57, true, (11751/31250)⟩, ⟨267, true, (66077/500000)⟩, ⟨678, true, (25957/250000)⟩, ⟨469, true, (186991/1000000)⟩, ⟨169, true, (97343/1000000)⟩, ⟨123, true, (7727/20000)⟩, ⟨45, true, (396249/1000000)⟩, ⟨356, false, (606153/1000000)⟩, ⟨47, true, (29071/200000)⟩, ⟨246, true, (36817/200000)⟩, ⟨347, true, (56689/500000)⟩, ⟨456, true, (210249/1000000)⟩, ⟨78, true, (33969/200000)⟩, ⟨358, true, (101209/1000000)⟩, ⟨578, true, (124479/1000000)⟩, ⟨36, true, (88671/500000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 26, 28, 33, 35, 36, 37, 38, 39, 42, 48, 49, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 45, [50, 17, 60], ⟨37, false, (407463/1000000)⟩⟩, ⟨.polynomial 45, [51, 4, 61], ⟨57, false, (556527/1000000)⟩⟩, ⟨.polynomial 46, [34, 13, 61], ⟨13, true, (401427/1000000)⟩⟩, ⟨.polynomial 47, [28, 32, 9], ⟨48, true, (2787/6250)⟩⟩, ⟨.polynomial 48, [78, 75, 24], ⟨49, true, (372991/1000000)⟩⟩, ⟨.polynomial 49, [16, 21, 14], ⟨17, true, (169021/500000)⟩⟩, ⟨.polynomial 50, [11, 74, 33], ⟨234, true, (77307/200000)⟩⟩, ⟨.polynomial 52, [33, 71, 27], ⟨249, true, (116019/250000)⟩⟩]
def state66 : List Endpoint := [⟨249, true, (116019/250000)⟩, ⟨234, true, (77307/200000)⟩, ⟨17, true, (169021/500000)⟩, ⟨49, true, (372991/1000000)⟩, ⟨48, true, (2787/6250)⟩, ⟨13, true, (401427/1000000)⟩, ⟨57, false, (556527/1000000)⟩, ⟨37, false, (407463/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 54, [75, 72, 21], ⟨259, true, (353531/1000000)⟩⟩, ⟨.polynomial 55, [75, 27, 18], ⟨127, true, (327227/1000000)⟩⟩, ⟨.polynomial 56, [28, 74, 22], ⟨279, true, (360887/1000000)⟩⟩, ⟨.polynomial 69, [38, 15, 21], ⟨346, true, (346893/1000000)⟩⟩, ⟨.polynomial 57, [72, 16, 27], ⟨356, true, (388729/1000000)⟩⟩, ⟨.polynomial 58, [73, 70, 27], ⟨359, true, (361573/1000000)⟩⟩, ⟨.polynomial 59, [24, 20, 33], ⟨468, true, (169471/500000)⟩⟩, ⟨.polynomial 70, [17, 31, 18, 88, 13], ⟨36, true, (3551/20000)⟩⟩]
def state67 : List Endpoint := [⟨36, true, (3551/20000)⟩, ⟨468, true, (169471/500000)⟩, ⟨359, true, (361573/1000000)⟩, ⟨356, true, (388729/1000000)⟩, ⟨346, true, (346893/1000000)⟩, ⟨279, true, (360887/1000000)⟩, ⟨127, true, (327227/1000000)⟩, ⟨259, true, (353531/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 3, [90, 17, 12, 89, 64], ⟨68, true, (20819/125000)⟩⟩, ⟨.polynomial 4, [95, 47, 19, 87, 58], ⟨38, true, (104001/1000000)⟩⟩, ⟨.polynomial 5, [40, 80, 88, 81, 60], ⟨138, true, (6571/50000)⟩⟩, ⟨.polynomial 71, [21, 75, 42, 49, 62], ⟨345, true, (124363/1000000)⟩⟩, ⟨.polynomial 75, [43, 51, 37, 76, 63], ⟨457, true, (96173/1000000)⟩⟩, ⟨.polynomial 6, [18, 74, 93, 82, 65], ⟨139, true, (67/500)⟩⟩, ⟨.polynomial 67, [39, 80, 51, 82, 21], ⟨578, true, (124591/1000000)⟩⟩, ⟨.polynomial 9, [5, 79, 24, 85, 69], ⟨358, true, (50611/500000)⟩⟩]
def state68 : List Endpoint := [⟨358, true, (50611/500000)⟩, ⟨578, true, (124591/1000000)⟩, ⟨139, true, (67/500)⟩, ⟨457, true, (96173/1000000)⟩, ⟨345, true, (124363/1000000)⟩, ⟨138, true, (6571/50000)⟩, ⟨38, true, (104001/1000000)⟩, ⟨68, true, (20819/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 11, [83, 19, 45, 24, 2, 98, 71], ⟨369, true, (62703/500000)⟩⟩, ⟨.polynomial 12, [77, 18, 83, 94, 6, 93, 63], ⟨137, true, (30301/200000)⟩⟩, ⟨.polynomial 60, [6, 33, 49, 31, 28, 94, 77], ⟨257, true, (95417/500000)⟩⟩, ⟨.polynomial 72, [90, 91, 86, 19, 15, 92, 66], ⟨146, true, (10477/62500)⟩⟩, ⟨.polynomial 15, [89, 92, 87, 19, 15, 93, 67], ⟨156, true, (31909/200000)⟩⟩, ⟨.polynomial 61, [45, 5, 48, 31, 12, 89, 53], ⟨78, true, (169969/1000000)⟩⟩, ⟨.polynomial 17, [99, 90, 20, 10, 98, 91, 71], ⟨147, true, (190737/1000000)⟩⟩, ⟨.polynomial 18, [99, 17, 20, 11, 23, 91, 72], ⟨479, true, (80789/500000)⟩⟩]
def state69 : List Endpoint := [⟨479, true, (80789/500000)⟩, ⟨147, true, (190737/1000000)⟩, ⟨78, true, (169969/1000000)⟩, ⟨156, true, (31909/200000)⟩, ⟨146, true, (10477/62500)⟩, ⟨257, true, (95417/500000)⟩, ⟨137, true, (30301/200000)⟩, ⟨369, true, (62703/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 62, [55, 90, 88, 35, 28, 92, 75], ⟨347, true, (709/6250)⟩⟩, ⟨.polynomial 25, [111, 12, 35, 101, 110, 0, 74], ⟨47, true, (145411/1000000)⟩⟩, ⟨.polynomial 76, [84, 18, 107], ⟨356, false, (121189/200000)⟩⟩, ⟨.polynomial 30, [19, 46, 94], ⟨13, true, (80327/200000)⟩⟩, ⟨.polynomial 63, [41, 104, 3], ⟨234, true, (386597/1000000)⟩⟩, ⟨.polynomial 34, [42, 10, 97], ⟨235, true, (463991/1000000)⟩⟩, ⟨.polynomial 38, [5, 95, 6], ⟨349, true, (184009/500000)⟩⟩, ⟨.polynomial 64, [33, 37], ⟨15, true, (77071/500000)⟩⟩]
def state70 : List Endpoint := [⟨15, true, (77071/500000)⟩, ⟨349, true, (184009/500000)⟩, ⟨235, true, (463991/1000000)⟩, ⟨234, true, (386597/1000000)⟩, ⟨13, true, (80327/200000)⟩, ⟨356, false, (121189/200000)⟩, ⟨47, true, (145411/1000000)⟩, ⟨347, true, (709/6250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨15, true, (77071/500000)⟩, ⟨349, true, (184009/500000)⟩, ⟨235, true, (463991/1000000)⟩, ⟨234, true, (386597/1000000)⟩, ⟨13, true, (80327/200000)⟩, ⟨356, false, (121189/200000)⟩, ⟨47, true, (145411/1000000)⟩, ⟨347, true, (709/6250)⟩, ⟨479, true, (80789/500000)⟩, ⟨147, true, (190737/1000000)⟩, ⟨78, true, (169969/1000000)⟩, ⟨156, true, (31909/200000)⟩, ⟨146, true, (10477/62500)⟩, ⟨137, true, (30301/200000)⟩, ⟨369, true, (62703/500000)⟩, ⟨358, true, (50611/500000)⟩, ⟨578, true, (124591/1000000)⟩, ⟨139, true, (67/500)⟩, ⟨345, true, (124363/1000000)⟩, ⟨138, true, (6571/50000)⟩, ⟨38, true, (104001/1000000)⟩, ⟨36, true, (3551/20000)⟩, ⟨468, true, (169471/500000)⟩, ⟨359, true, (361573/1000000)⟩, ⟨356, true, (388729/1000000)⟩, ⟨279, true, (360887/1000000)⟩, ⟨259, true, (353531/1000000)⟩, ⟨49, true, (372991/1000000)⟩, ⟨35, true, (148171/200000)⟩, ⟨37, true, (28371/125000)⟩, ⟨367, true, (129121/1000000)⟩, ⟨237, true, (180157/1000000)⟩, ⟨27, true, (66297/500000)⟩, ⟨17, false, (73737/125000)⟩, ⟨167, true, (102073/1000000)⟩, ⟨16, true, (26217/200000)⟩, ⟨67, true, (26221/250000)⟩, ⟨57, true, (11751/31250)⟩, ⟨45, true, (396249/1000000)⟩, ⟨456, true, (210249/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51553724891/63001000000)⟩, ⟨125, false, (51866412157/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25977328239/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 31, 35, 42, 43, 44, 45, 47, 48, 49, 51, 56, 57, 63, 68, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 65, [3], ⟨123, true, (386597/1000000)⟩⟩, ⟨.polynomial 74, [19], ⟨135, false, (875637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 26, 80, 23, 79, 19, 61], ⟨169, true, (1947/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [59, 69, 40, 32, 3, 70], ⟨157, true, (252111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [59, 69, 39, 25, 31, 5, 64], ⟨469, true, (187077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 70, 40, 26, 15, 69, 63], ⟨678, true, (20769/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 45, 84, 85, 89, 9, 8], ⟨236, true, (188299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [58, 2, 83, 86, 39, 80, 32], ⟨267, true, (4131/31250)⟩⟩]
def state71 : List Endpoint := [⟨267, true, (4131/31250)⟩, ⟨236, true, (188299/1000000)⟩, ⟨678, true, (20769/200000)⟩, ⟨469, true, (187077/1000000)⟩, ⟨157, true, (252111/1000000)⟩, ⟨169, true, (1947/20000)⟩, ⟨135, false, (875637/1000000)⟩, ⟨123, true, (386597/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [57, 24, 18, 45, 46, 70], ⟨457, true, (3007/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [42, 43, 45, 44, 29, 28, 73], ⟨368, true, (50867/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 17, 83, 41, 92, 38, 48], ⟨57, true, (188043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [59, 18, 84, 42, 91, 32, 90], ⟨67, true, (52457/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 19, 85, 43, 84, 36, 51], ⟨567, true, (41669/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [61, 20, 86, 44, 39, 36, 74], ⟨579, true, (281/1600)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 79, 85, 7, 40, 37, 73], ⟨569, true, (41889/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 29, 85, 8, 96, 19, 92], ⟨16, true, (65559/500000)⟩⟩]
def state72 : List Endpoint := [⟨16, true, (65559/500000)⟩, ⟨569, true, (41889/250000)⟩, ⟨579, true, (281/1600)⟩, ⟨567, true, (41669/250000)⟩, ⟨67, true, (52457/500000)⟩, ⟨57, true, (188043/500000)⟩, ⟨368, true, (50867/500000)⟩, ⟨457, true, (3007/31250)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 27, 87, 88, 89, 7, 25], ⟨467, true, (20881/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 25, 80, 24, 82, 29, 14], ⟨167, true, (25521/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [16, 14, 31, 84, 73, 68], ⟨17, false, (294947/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [24, 6, 49, 85, 102, 101, 99], ⟨27, true, (66317/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [25, 7, 50, 86, 88, 82, 42], ⟨478, true, (130747/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [63, 79, 0, 30, 24, 20, 96], ⟨237, true, (180241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 80, 38, 18, 46, 87, 12], ⟨367, true, (129157/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 17, 39, 10, 51, 44, 43], ⟨37, true, (227079/1000000)⟩⟩]
def state73 : List Endpoint := [⟨37, true, (227079/1000000)⟩, ⟨367, true, (129157/1000000)⟩, ⟨237, true, (180241/1000000)⟩, ⟨478, true, (130747/1000000)⟩, ⟨27, true, (66317/500000)⟩, ⟨17, false, (294947/500000)⟩, ⟨167, true, (25521/250000)⟩, ⟨467, true, (20881/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨37, true, (227079/1000000)⟩, ⟨367, true, (129157/1000000)⟩, ⟨237, true, (180241/1000000)⟩, ⟨478, true, (130747/1000000)⟩, ⟨27, true, (66317/500000)⟩, ⟨17, false, (294947/500000)⟩, ⟨167, true, (25521/250000)⟩, ⟨467, true, (20881/200000)⟩, ⟨16, true, (65559/500000)⟩, ⟨569, true, (41889/250000)⟩, ⟨579, true, (281/1600)⟩, ⟨567, true, (41669/250000)⟩, ⟨67, true, (52457/500000)⟩, ⟨57, true, (188043/500000)⟩, ⟨267, true, (4131/31250)⟩, ⟨678, true, (20769/200000)⟩, ⟨469, true, (187077/1000000)⟩, ⟨169, true, (1947/20000)⟩, ⟨123, true, (386597/1000000)⟩, ⟨356, false, (121189/200000)⟩, ⟨47, true, (145411/1000000)⟩, ⟨347, true, (709/6250)⟩, ⟨78, true, (169969/1000000)⟩, ⟨358, true, (50611/500000)⟩, ⟨578, true, (124591/1000000)⟩, ⟨36, true, (3551/20000)⟩, ⟨45, true, (396249/1000000)⟩, ⟨456, true, (210249/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27423983/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (557225859589/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 21, 23, 29, 30, 31, 34, 39, 40, 45, 62, 63, 64, 65, 66, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 42, [12, 1], ⟨35, true, (740921/1000000)⟩⟩, ⟨.polynomial 43, [13, 16], ⟨58, true, (715609/1000000)⟩⟩, ⟨.polynomial 44, [2, 22, 23], ⟨34, true, (48593/100000)⟩⟩, ⟨.polynomial 45, [43, 16, 52], ⟨37, false, (407409/1000000)⟩⟩, ⟨.polynomial 45, [44, 4, 53], ⟨57, false, (8694/15625)⟩⟩, ⟨.polynomial 46, [30, 13, 53], ⟨13, true, (100417/250000)⟩⟩, ⟨.polynomial 47, [26, 28, 9], ⟨48, true, (446127/1000000)⟩⟩, ⟨.polynomial 48, [69, 66, 23], ⟨49, true, (373077/1000000)⟩⟩]
def state74 : List Endpoint := [⟨49, true, (373077/1000000)⟩, ⟨48, true, (446127/1000000)⟩, ⟨13, true, (100417/250000)⟩, ⟨57, false, (8694/15625)⟩, ⟨37, false, (407409/1000000)⟩, ⟨34, true, (48593/100000)⟩, ⟨58, true, (715609/1000000)⟩, ⟨35, true, (740921/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 49, [16, 20, 14], ⟨17, true, (84529/250000)⟩⟩, ⟨.polynomial 54, [64, 62, 18], ⟨259, true, (88389/250000)⟩⟩, ⟨.polynomial 55, [64, 24, 16], ⟨127, true, (81819/250000)⟩⟩, ⟨.polynomial 57, [60, 12, 22], ⟨356, true, (388833/1000000)⟩⟩, ⟨.polynomial 58, [61, 58, 22], ⟨359, true, (2893/8000)⟩⟩, ⟨.polynomial 59, [20, 16, 28], ⟨468, true, (338997/1000000)⟩⟩, ⟨.polynomial 70, [13, 26, 14, 75, 9], ⟨36, true, (177657/1000000)⟩⟩, ⟨.polynomial 3, [77, 13, 8, 76, 53], ⟨68, true, (41647/250000)⟩⟩]
def state75 : List Endpoint := [⟨68, true, (41647/250000)⟩, ⟨36, true, (177657/1000000)⟩, ⟨468, true, (338997/1000000)⟩, ⟨359, true, (2893/8000)⟩, ⟨356, true, (388833/1000000)⟩, ⟨127, true, (81819/250000)⟩, ⟨259, true, (88389/250000)⟩, ⟨17, true, (84529/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 4, [82, 39, 15, 74, 48], ⟨38, true, (104011/1000000)⟩⟩, ⟨.polynomial 5, [35, 68, 75, 69, 50], ⟨138, true, (65727/500000)⟩⟩, ⟨.polynomial 71, [17, 63, 44, 41, 52], ⟨345, true, (199/1600)⟩⟩, ⟨.polynomial 75, [45, 43, 32, 64, 53], ⟨457, true, (9623/100000)⟩⟩, ⟨.polynomial 6, [14, 63, 80, 70, 55], ⟨139, true, (134033/1000000)⟩⟩, ⟨.polynomial 67, [34, 68, 43, 70, 17], ⟨578, true, (15581/125000)⟩⟩, ⟨.polynomial 9, [5, 67, 20, 73, 58], ⟨358, true, (101229/1000000)⟩⟩, ⟨.polynomial 11, [71, 15, 40, 20, 2, 85, 60], ⟨369, true, (25091/200000)⟩⟩]
def state76 : List Endpoint := [⟨369, true, (25091/200000)⟩, ⟨358, true, (101229/1000000)⟩, ⟨578, true, (15581/125000)⟩, ⟨139, true, (134033/1000000)⟩, ⟨457, true, (9623/100000)⟩, ⟨345, true, (199/1600)⟩, ⟨138, true, (65727/500000)⟩, ⟨38, true, (104011/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 60, [5, 28, 50, 26, 23, 80, 65], ⟨257, true, (19089/100000)⟩⟩, ⟨.polynomial 61, [37, 2, 40, 24, 9, 74, 44], ⟨78, true, (170071/1000000)⟩⟩, ⟨.polynomial 17, [83, 75, 15, 7, 82, 76, 58], ⟨147, true, (763/4000)⟩⟩, ⟨.polynomial 62, [53, 74, 72, 27, 20, 76, 61], ⟨347, true, (56737/500000)⟩⟩, ⟨.polynomial 25, [94, 8, 27, 84, 93, 0, 60], ⟨47, true, (145439/1000000)⟩⟩, ⟨.polynomial 76, [69, 14, 90], ⟨356, false, (302919/500000)⟩⟩, ⟨.polynomial 30, [15, 38, 78], ⟨13, true, (16071/40000)⟩⟩, ⟨.polynomial 63, [33, 87, 3], ⟨234, true, (77343/200000)⟩⟩]
def state77 : List Endpoint := [⟨234, true, (77343/200000)⟩, ⟨13, true, (16071/40000)⟩, ⟨356, false, (302919/500000)⟩, ⟨47, true, (145439/1000000)⟩, ⟨347, true, (56737/500000)⟩, ⟨147, true, (763/4000)⟩, ⟨78, true, (170071/1000000)⟩, ⟨257, true, (19089/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨234, true, (77343/200000)⟩, ⟨13, true, (16071/40000)⟩, ⟨356, false, (302919/500000)⟩, ⟨47, true, (145439/1000000)⟩, ⟨347, true, (56737/500000)⟩, ⟨147, true, (763/4000)⟩, ⟨78, true, (170071/1000000)⟩, ⟨257, true, (19089/100000)⟩, ⟨369, true, (25091/200000)⟩, ⟨358, true, (101229/1000000)⟩, ⟨578, true, (15581/125000)⟩, ⟨138, true, (65727/500000)⟩, ⟨38, true, (104011/1000000)⟩, ⟨36, true, (177657/1000000)⟩, ⟨468, true, (338997/1000000)⟩, ⟨359, true, (2893/8000)⟩, ⟨356, true, (388833/1000000)⟩, ⟨259, true, (88389/250000)⟩, ⟨17, true, (84529/250000)⟩, ⟨57, false, (8694/15625)⟩, ⟨35, true, (740921/1000000)⟩, ⟨37, true, (227079/1000000)⟩, ⟨367, true, (129157/1000000)⟩, ⟨237, true, (180241/1000000)⟩, ⟨17, false, (294947/500000)⟩, ⟨167, true, (25521/250000)⟩, ⟨16, true, (65559/500000)⟩, ⟨67, true, (52457/500000)⟩, ⟨57, true, (188043/500000)⟩, ⟨45, true, (396249/1000000)⟩, ⟨456, true, (210249/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨158, false, (2070292279/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (137930999/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 17, 18, 19, 20, 22, 23, 27, 31, 32, 33, 34, 37, 38, 40, 44, 45, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 34, [23, 7, 50], ⟨235, true, (464131/1000000)⟩⟩, ⟨.polynomial 64, [19, 20], ⟨15, true, (38553/250000)⟩⟩, ⟨.polynomial 65, [2], ⟨123, true, (77343/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [44, 53, 31, 24, 1, 54], ⟨157, true, (252153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [44, 53, 30, 17, 10, 52, 47], ⟨678, true, (5193/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 35, 63, 64, 68, 5, 4], ⟨236, true, (11771/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [30, 31, 33, 32, 18, 17, 54], ⟨368, true, (6359/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [43, 11, 62, 30, 69, 27, 36], ⟨57, true, (37611/100000)⟩⟩]
def state78 : List Endpoint := [⟨57, true, (37611/100000)⟩, ⟨368, true, (6359/62500)⟩, ⟨236, true, (11771/62500)⟩, ⟨678, true, (5193/50000)⟩, ⟨157, true, (252153/1000000)⟩, ⟨123, true, (77343/200000)⟩, ⟨15, true, (38553/250000)⟩, ⟨235, true, (464131/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [44, 12, 63, 31, 68, 21, 67], ⟨67, true, (104929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [45, 13, 64, 32, 63, 25, 39], ⟨567, true, (83353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [46, 14, 65, 33, 27, 25, 55], ⟨579, true, (3513/20000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 19, 64, 5, 72, 12, 68], ⟨16, true, (2049/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [14, 2, 34, 62, 75, 74, 72], ⟨27, true, (33163/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [15, 3, 35, 63, 65, 59, 27], ⟨478, true, (65381/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [47, 57, 0, 19, 14, 11, 70], ⟨237, true, (180281/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 58, 25, 11, 31, 64, 8], ⟨367, true, (129173/1000000)⟩⟩]
def state79 : List Endpoint := [⟨367, true, (129173/1000000)⟩, ⟨237, true, (180281/1000000)⟩, ⟨478, true, (65381/500000)⟩, ⟨27, true, (33163/250000)⟩, ⟨16, true, (2049/15625)⟩, ⟨579, true, (3513/20000)⟩, ⟨567, true, (83353/500000)⟩, ⟨67, true, (104929/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨367, true, (129173/1000000)⟩, ⟨237, true, (180281/1000000)⟩, ⟨478, true, (65381/500000)⟩, ⟨27, true, (33163/250000)⟩, ⟨16, true, (2049/15625)⟩, ⟨579, true, (3513/20000)⟩, ⟨567, true, (83353/500000)⟩, ⟨67, true, (104929/1000000)⟩, ⟨57, true, (37611/100000)⟩, ⟨678, true, (5193/50000)⟩, ⟨356, false, (302919/500000)⟩, ⟨47, true, (145439/1000000)⟩, ⟨78, true, (170071/1000000)⟩, ⟨358, true, (101229/1000000)⟩, ⟨578, true, (15581/125000)⟩, ⟨38, true, (104011/1000000)⟩, ⟨36, true, (177657/1000000)⟩, ⟨35, true, (740921/1000000)⟩, ⟨45, true, (396249/1000000)⟩, ⟨568, false, (611787/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (40696689370189/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2070292279/2520040000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 18, 19, 22, 25, 26, 28, 29, 36, 45, 47, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 71, 72, 74, 75, 78, 79] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [19, 9, 14, 6, 17, 16, 15], ⟨37, true, (11357/50000)⟩⟩, ⟨.polynomial 42, [8, 1], ⟨35, true, (92619/125000)⟩⟩, ⟨.polynomial 43, [9, 11], ⟨58, true, (715639/1000000)⟩⟩, ⟨.polynomial 45, [28, 2, 36], ⟨57, false, (111271/200000)⟩⟩, ⟨.polynomial 47, [15, 16, 6], ⟨48, true, (6973/15625)⟩⟩, ⟨.polynomial 58, [38, 35, 10], ⟨359, true, (7233/20000)⟩⟩, ⟨.polynomial 70, [4, 13, 5, 43, 2], ⟨36, true, (11107/62500)⟩⟩, ⟨.polynomial 3, [45, 4, 2, 44, 30], ⟨68, true, (166613/1000000)⟩⟩]
def state80 : List Endpoint := [⟨68, true, (166613/1000000)⟩, ⟨36, true, (11107/62500)⟩, ⟨359, true, (7233/20000)⟩, ⟨48, true, (6973/15625)⟩, ⟨57, false, (111271/200000)⟩, ⟨58, true, (715639/1000000)⟩, ⟨35, true, (92619/125000)⟩, ⟨37, true, (11357/50000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 4, [48, 21, 6, 44, 28], ⟨38, true, (6501/62500)⟩⟩, ⟨.polynomial 71, [7, 38, 27, 22, 30], ⟨345, true, (62191/500000)⟩⟩, ⟨.polynomial 75, [28, 24, 18, 39, 31], ⟨457, true, (48129/500000)⟩⟩, ⟨.polynomial 9, [2, 40, 8, 45, 33], ⟨358, true, (101233/1000000)⟩⟩, ⟨.polynomial 60, [2, 15, 30, 13, 10, 47, 38], ⟨257, true, (47729/250000)⟩⟩, ⟨.polynomial 61, [20, 1, 22, 11, 5, 46, 23], ⟨78, true, (42533/250000)⟩⟩, ⟨.polynomial 62, [32, 45, 43, 13, 9, 47, 35], ⟨347, true, (22699/200000)⟩⟩, ⟨.polynomial 25, [55, 4, 13, 50, 54, 0, 35], ⟨47, true, (72727/500000)⟩⟩]
def state81 : List Endpoint := [⟨47, true, (72727/500000)⟩, ⟨347, true, (22699/200000)⟩, ⟨78, true, (42533/250000)⟩, ⟨257, true, (47729/250000)⟩, ⟨358, true, (101233/1000000)⟩, ⟨457, true, (48129/500000)⟩, ⟨345, true, (62191/500000)⟩, ⟨38, true, (6501/62500)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨47, true, (72727/500000)⟩, ⟨347, true, (22699/200000)⟩, ⟨78, true, (42533/250000)⟩, ⟨257, true, (47729/250000)⟩, ⟨36, true, (11107/62500)⟩, ⟨359, true, (7233/20000)⟩, ⟨58, true, (715639/1000000)⟩, ⟨35, true, (92619/125000)⟩, ⟨237, true, (180281/1000000)⟩, ⟨478, true, (65381/500000)⟩, ⟨16, true, (2049/15625)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 9, 10, 13, 14, 17, 18, 20, 40, 43, 44, 47, 48, 49, 50, 51, 54] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 30, [4, 10, 15], ⟨13, true, (50231/125000)⟩⟩, ⟨.polynomial 32, [1, 3, 10], ⟨48, true, (111587/250000)⟩⟩, ⟨.polynomial 63, [10, 20, 3], ⟨234, true, (48347/125000)⟩⟩, ⟨.polynomial 34, [11, 6, 19], ⟨235, true, (464197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [15, 19, 14, 8, 6, 18, 16], ⟨678, true, (25967/250000)⟩⟩]
def state82 : List Endpoint := [⟨678, true, (25967/250000)⟩, ⟨235, true, (464197/1000000)⟩, ⟨234, true, (48347/125000)⟩, ⟨48, true, (111587/250000)⟩, ⟨13, true, (50231/125000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-92619/125000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-50231/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-111587/250000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-715639/1000000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-48347/125000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-464197/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-7233/20000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-42533/250000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-25967/250000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (92619/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((92619/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (50231/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((50231/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (111587/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((111587/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (715639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((715639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (48347/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((48347/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (464197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((464197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨359, true, (7233/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((7233/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨78, true, (42533/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((42533/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (25967/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((25967/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(209011/500000)), ((31/251),(206149/500000)), ((128719/200000),(220/251)), ((569853/1000000),(220/251)), ((569853/1000000),(220/251)), ((290989/500000),(220/251)), ((43301/200000),(14289/31250)), ((156571/500000),(110777/200000)), ((536489/1000000),(156699/200000)), ((306879/1000000),(110777/200000)), ((9999/12500),1), ((31/251),(405781/1000000)), ((31/251),(102969/200000)), ((149397/200000),1)]

def box0 : Box := [((31/251),(209011/500000)), ((31/251),(217609/500000)), ((159521/250000),(220/251)), ((569853/1000000),(220/251)), ((271581/500000),(220/251)), ((290989/500000),(220/251)), ((43301/200000),(463027/1000000)), ((307363/1000000),(110777/200000)), ((126701/250000),(156699/200000)), ((138597/500000),(110777/200000)), ((786107/1000000),1), ((31/251),(104913/250000)), ((31/251),(517239/1000000)), ((183857/250000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(159521/250000)⟩, ⟨1,0,false,(209011/500000)⟩, ⟨1,5,true,(290989/500000)⟩, ⟨2,3,true,(569853/1000000)⟩, ⟨2,11,false,(430147/1000000)⟩, ⟨3,10,true,(786107/1000000)⟩, ⟨3,11,false,(104913/250000)⟩, ⟨4,1,false,(217609/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(209011/500000)), ((31/251),(206149/500000)), ((159521/250000),(220/251)), ((569853/1000000),(220/251)), ((271581/500000),(220/251)), ((290989/500000),(220/251)), ((43301/200000),(463027/1000000)), ((156571/500000),(110777/200000)), ((536321/1000000),(156699/200000)), ((306711/1000000),(110777/200000)), ((159037/200000),1), ((31/251),(104913/250000)), ((31/251),(102969/200000)), ((149397/200000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(206149/500000)⟩, ⟨6,10,true,(159037/200000)⟩, ⟨7,12,false,(102969/200000)⟩, ⟨8,13,true,(149397/200000)⟩, ⟨9,9,true,(293637/1000000)⟩, ⟨10,9,true,(306711/1000000)⟩, ⟨11,7,true,(156571/500000)⟩, ⟨12,8,true,(536321/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨13,4,true,(569853/1000000)⟩, ⟨0,2,true,(128719/200000)⟩, ⟨3,11,false,(405781/1000000)⟩, ⟨6,10,true,(9999/12500)⟩, ⟨14,6,false,(14289/31250)⟩, ⟨10,9,true,(306879/1000000)⟩, ⟨12,8,true,(536489/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  exact coordinate_bounds p hbox hs hstate82


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,7,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15919427697129/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-73242411/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((108673163927/1255000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1664635073/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((28438333/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-9940101387/50000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-299582101343/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3023734092733/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-449619613/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-14550241233/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-69082363927/1255000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-460969187/10000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-847741851/5000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4247903746809/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((30502565453033/393756250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (20894517999/31500500000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨37, false, (5972380859/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240273085087/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6733374127/63001000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (49096927/157502500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (20620788985057/50200000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (11254026193/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (20894517999/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((20894517999/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25826314591/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25826314591/31500500000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,9) true (10234637461/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10234637461/12600200000))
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
    cap_seed hs (2,5,1) true (25804045369/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25804045369/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (51746973807/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51746973807/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (156157600156141/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((156157600156141/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((5972380859/12600200000))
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
    cap_seed hs (0,3,4) true (25826314591/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25826314591/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (240273085087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-240273085087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6733374127/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6733374127/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (29063821/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-29063821/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (71704489/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-71704489/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (49096927/157502500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-49096927/157502500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2307915547/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2307915547/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (20620788985057/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-20620788985057/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (11254026193/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11254026193/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (-1,[57, 458]), (1,[58, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C68.terms (by simpa [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C78.terms (by
      have h := p.upper_area.2
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 72, 34], ⟨45, true, (292877/1000000)⟩⟩, ⟨.polynomial 1, [86, 71, 84, 77, 22], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [81, 74, 80, 77, 20], ⟨36, true, (33029/200000)⟩⟩, ⟨.polynomial 3, [78, 73, 77, 75, 21], ⟨68, true, (145447/1000000)⟩⟩, ⟨.polynomial 4, [89, 44, 82, 63, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [83, 49, 0, 52, 27], ⟨358, true, (23341/250000)⟩⟩, ⟨.polynomial 6, [66, 50, 65, 52, 18], ⟨138, true, (7489/62500)⟩⟩, ⟨.polynomial 7, [78, 1, 77, 48, 28], ⟨578, true, (20671/200000)⟩⟩]
def state0 : List Endpoint := [⟨578, true, (20671/200000)⟩, ⟨138, true, (7489/62500)⟩, ⟨358, true, (23341/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (145447/1000000)⟩, ⟨36, true, (33029/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨45, true, (292877/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 35, 74, 51, 22], ⟨139, true, (1889/15625)⟩⟩, ⟨.polynomial 9, [67, 47, 62, 55, 19], ⟨146, true, (40453/250000)⟩⟩, ⟨.polynomial 10, [81, 45, 73, 51, 29], ⟨579, true, (109483/1000000)⟩⟩, ⟨.polynomial 11, [6, 43, 81, 55, 27], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [72, 87, 50, 96, 65, 91, 29], ⟨236, true, (53627/500000)⟩⟩, ⟨.polynomial 13, [51, 86, 38, 92, 4, 88, 30], ⟨369, true, (25031/250000)⟩⟩, ⟨.polynomial 14, [42, 73, 38, 75, 6, 74, 15], ⟨237, true, (94073/1000000)⟩⟩, ⟨.polynomial 15, [39, 77, 51, 73, 8, 72, 23], ⟨137, true, (137501/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (137501/1000000)⟩, ⟨237, true, (94073/1000000)⟩, ⟨369, true, (25031/250000)⟩, ⟨236, true, (53627/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (109483/1000000)⟩, ⟨146, true, (40453/250000)⟩, ⟨139, true, (1889/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 65, 48, 96, 86, 73, 32], ⟨257, true, (133373/1000000)⟩⟩, ⟨.polynomial 17, [60, 67, 55, 71, 59, 68, 26], ⟨156, true, (140423/1000000)⟩⟩, ⟨.polynomial 18, [86, 6, 42, 96, 85, 59, 22], ⟨78, true, (26869/200000)⟩⟩, ⟨.polynomial 19, [77, 60, 71, 66, 76, 62, 30], ⟨147, true, (188529/1000000)⟩⟩, ⟨.polynomial 20, [77, 59, 68, 67, 76, 61, 31], ⟨479, true, (371/3125)⟩⟩, ⟨.polynomial 21, [105, 59, 96, 81, 102, 67, 41], ⟨246, true, (28999/200000)⟩⟩, ⟨.polynomial 22, [21, 60, 94, 68, 97, 65, 42], ⟨456, true, (203361/1000000)⟩⟩, ⟨.polynomial 23, [95, 7, 88, 66, 94, 61, 43], ⟨567, true, (140271/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (140271/1000000)⟩, ⟨456, true, (203361/1000000)⟩, ⟨246, true, (28999/200000)⟩, ⟨479, true, (371/3125)⟩, ⟨147, true, (188529/1000000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (140423/1000000)⟩, ⟨257, true, (133373/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [2, 15, 74, 70, 80, 62, 34], ⟨469, true, (75497/500000)⟩⟩, ⟨.polynomial 25, [80, 16, 75, 68, 79, 63, 35], ⟨569, true, (137931/1000000)⟩⟩, ⟨.polynomial 26, [111, 59, 104, 83, 109, 71, 37], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 27, [105, 50, 15, 92, 22, 3, 40], ⟨367, true, (2489/25000)⟩⟩, ⟨.polynomial 28, [106, 51, 69, 24, 99, 65, 28], ⟨37, true, (156813/1000000)⟩⟩, ⟨.polynomial 29, [91, 53, 87, 65, 89, 58, 35], ⟨278, true, (60213/500000)⟩⟩, ⟨.polynomial 30, [27, 99, 68], ⟨13, true, (70229/200000)⟩⟩, ⟨.polynomial 31, [106, 103, 8], ⟨45, true, (389361/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (389361/1000000)⟩, ⟨13, true, (70229/200000)⟩, ⟨278, true, (60213/500000)⟩, ⟨37, true, (156813/1000000)⟩, ⟨367, true, (2489/25000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨569, true, (137931/1000000)⟩, ⟨469, true, (75497/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 13, 61], ⟨48, true, (89751/250000)⟩⟩, ⟨.polynomial 33, [105, 98, 9], ⟨57, true, (326271/1000000)⟩⟩, ⟨.polynomial 34, [19, 91, 79], ⟨234, true, (280073/1000000)⟩⟩, ⟨.polynomial 35, [20, 18, 76], ⟨235, true, (160223/500000)⟩⟩, ⟨.polynomial 36, [23, 89, 74], ⟨123, true, (146627/500000)⟩⟩, ⟨.polynomial 37, [15, 87, 12], ⟨249, true, (388989/1000000)⟩⟩, ⟨.polynomial 38, [93, 88, 12], ⟨259, true, (323931/1000000)⟩⟩, ⟨.polynomial 39, [84, 74, 18], ⟨349, true, (3809/12500)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (3809/12500)⟩, ⟨259, true, (323931/1000000)⟩, ⟨249, true, (388989/1000000)⟩, ⟨123, true, (146627/500000)⟩, ⟨235, true, (160223/500000)⟩, ⟨234, true, (280073/1000000)⟩, ⟨57, true, (326271/1000000)⟩, ⟨48, true, (89751/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨349, true, (3809/12500)⟩, ⟨259, true, (323931/1000000)⟩, ⟨249, true, (388989/1000000)⟩, ⟨123, true, (146627/500000)⟩, ⟨235, true, (160223/500000)⟩, ⟨234, true, (280073/1000000)⟩, ⟨57, true, (326271/1000000)⟩, ⟨48, true, (89751/250000)⟩, ⟨45, true, (389361/1000000)⟩, ⟨13, true, (70229/200000)⟩, ⟨278, true, (60213/500000)⟩, ⟨37, true, (156813/1000000)⟩, ⟨367, true, (2489/25000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨567, true, (140271/1000000)⟩, ⟨456, true, (203361/1000000)⟩, ⟨246, true, (28999/200000)⟩, ⟨479, true, (371/3125)⟩, ⟨147, true, (188529/1000000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (140423/1000000)⟩, ⟨257, true, (133373/1000000)⟩, ⟨137, true, (137501/1000000)⟩, ⟨369, true, (25031/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (109483/1000000)⟩, ⟨146, true, (40453/250000)⟩, ⟨139, true, (1889/15625)⟩, ⟨138, true, (7489/62500)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (33029/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240273085087/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 35, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 81, 83, 84, 85, 86, 87, 90, 91, 92, 93, 95, 97, 98, 99, 103, 104, 105, 106, 109, 110, 112, 115, 118, 120, 121, 122, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [65, 12, 14], ⟨356, true, (332831/1000000)⟩⟩, ⟨.polynomial 41, [66, 63, 26], ⟨359, true, (295483/1000000)⟩⟩, ⟨.polynomial 42, [20, 59, 55], ⟨148, true, (374529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 2, 88, 33, 85, 30, 58], ⟨169, true, (95959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, false⟩, [55, 69, 10, 15, 54, 49], ⟨17, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [56, 70, 11, 16, 89, 29], ⟨578, true, (27503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 71, 12, 17, 88, 33, 61], ⟨179, true, (12923/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 71, 90, 37, 26, 70, 60], ⟨678, true, (3953/40000)⟩⟩]
def state5 : List Endpoint := [⟨678, true, (3953/40000)⟩, ⟨179, true, (12923/125000)⟩, ⟨578, true, (27503/250000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (95959/1000000)⟩, ⟨148, true, (374529/1000000)⟩, ⟨359, true, (295483/1000000)⟩, ⟨356, true, (332831/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 72, 91, 38, 87, 70, 1], ⟨679, true, (121807/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 24, 94, 95, 16, 93], ⟨68, true, (78703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 25, 95, 96, 102, 15, 14], ⟨236, true, (154963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [60, 26, 96, 97, 62, 81], ⟨356, false, (595989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [61, 27, 97, 98, 56, 72], ⟨568, false, (12011/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [61, 39, 96, 99, 101, 89, 86], ⟨267, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 8, 33, 20, 106, 18, 92], ⟨237, true, (127861/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [10, 69, 96, 98, 44, 43, 78], ⟨368, true, (9789/100000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (9789/100000)⟩, ⟨237, true, (127861/1000000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (12011/20000)⟩, ⟨356, false, (595989/1000000)⟩, ⟨236, true, (154963/1000000)⟩, ⟨68, true, (78703/500000)⟩, ⟨679, true, (121807/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [59, 84, 92, 1, 107, 103, 24], ⟨57, true, (179429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [60, 85, 93, 2, 106, 47, 103], ⟨67, true, (51583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 86, 94, 3, 93, 17, 33], ⟨567, true, (5927/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [62, 87, 95, 4, 20, 17, 78], ⟨579, true, (19259/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 84, 94, 9, 22, 20, 78], ⟨469, true, (164541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 85, 95, 10, 22, 19, 76], ⟨569, true, (19259/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 45, 93, 11, 112, 31, 104], ⟨16, true, (62441/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [61, 43, 97, 98, 99, 84, 41], ⟨467, true, (20769/200000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (20769/200000)⟩, ⟨16, true, (62441/500000)⟩, ⟨569, true, (19259/125000)⟩, ⟨469, true, (164541/1000000)⟩, ⟨579, true, (19259/125000)⟩, ⟨567, true, (5927/40000)⟩, ⟨67, true, (51583/500000)⟩, ⟨57, true, (179429/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 41, 86, 92, 88, 50, 20], ⟨167, true, (101217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 81, 47, 90, 92, 85, 22], ⟨478, true, (122871/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [59, 79, 0, 44, 31, 29, 104], ⟨237, true, (74391/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 80, 21, 83, 26, 91, 11], ⟨367, true, (121637/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [15, 20, 22, 9, 119, 117, 59], ⟨27, true, (126133/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [16, 21, 23, 10, 116, 59, 58], ⟨37, true, (103927/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [17, 22, 24, 11, 114, 20], ⟨78, true, (143037/1000000)⟩⟩, ⟨.polynomial 43, [13, 3], ⟨35, true, (731653/1000000)⟩⟩]
def state8 : List Endpoint := [⟨35, true, (731653/1000000)⟩, ⟨78, true, (143037/1000000)⟩, ⟨37, true, (103927/500000)⟩, ⟨27, true, (126133/1000000)⟩, ⟨367, true, (121637/1000000)⟩, ⟨237, true, (74391/500000)⟩, ⟨478, true, (122871/1000000)⟩, ⟨167, true, (101217/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨35, true, (731653/1000000)⟩, ⟨78, true, (143037/1000000)⟩, ⟨37, true, (103927/500000)⟩, ⟨27, true, (126133/1000000)⟩, ⟨367, true, (121637/1000000)⟩, ⟨237, true, (74391/500000)⟩, ⟨478, true, (122871/1000000)⟩, ⟨167, true, (101217/1000000)⟩, ⟨467, true, (20769/200000)⟩, ⟨16, true, (62441/500000)⟩, ⟨569, true, (19259/125000)⟩, ⟨469, true, (164541/1000000)⟩, ⟨579, true, (19259/125000)⟩, ⟨567, true, (5927/40000)⟩, ⟨67, true, (51583/500000)⟩, ⟨57, true, (179429/500000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (12011/20000)⟩, ⟨356, false, (595989/1000000)⟩, ⟨236, true, (154963/1000000)⟩, ⟨679, true, (121807/1000000)⟩, ⟨678, true, (3953/40000)⟩, ⟨578, true, (27503/250000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (95959/1000000)⟩, ⟨45, true, (389361/1000000)⟩, ⟨278, true, (60213/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (28999/200000)⟩, ⟨257, true, (133373/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (40453/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (33029/200000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 26, 27, 28, 40, 42, 45, 48, 53, 56, 58, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 114, 117, 118, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [14, 21], ⟨58, true, (708841/1000000)⟩⟩, ⟨.polynomial 45, [3, 28, 67], ⟨34, true, (432513/1000000)⟩⟩, ⟨.polynomial 46, [35, 11, 64], ⟨13, true, (383027/1000000)⟩⟩, ⟨.polynomial 47, [82, 12, 34], ⟨14, true, (189847/500000)⟩⟩, ⟨.polynomial 48, [31, 5, 10], ⟨48, true, (397567/1000000)⟩⟩, ⟨.polynomial 49, [84, 81, 16], ⟨49, true, (350541/1000000)⟩⟩, ⟨.polynomial 50, [11, 79, 72], ⟨234, true, (167391/500000)⟩⟩, ⟨.polynomial 51, [26, 78, 69], ⟨123, true, (340963/1000000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (340963/1000000)⟩, ⟨234, true, (167391/500000)⟩, ⟨49, true, (350541/1000000)⟩, ⟨48, true, (397567/1000000)⟩, ⟨14, true, (189847/500000)⟩, ⟨13, true, (383027/1000000)⟩, ⟨34, true, (432513/1000000)⟩, ⟨58, true, (708841/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [36, 77, 19], ⟨249, true, (50317/125000)⟩⟩, ⟨.polynomial 53, [38, 35, 31], ⟨258, true, (363811/1000000)⟩⟩, ⟨.polynomial 54, [82, 79, 20], ⟨259, true, (42509/125000)⟩⟩, ⟨.polynomial 55, [82, 27, 18], ⟨127, true, (310189/1000000)⟩⟩, ⟨.polynomial 56, [28, 81, 32], ⟨279, true, (330779/1000000)⟩⟩, ⟨.polynomial 57, [76, 17, 26], ⟨356, true, (90703/250000)⟩⟩, ⟨.polynomial 58, [77, 74, 26], ⟨359, true, (42509/125000)⟩⟩, ⟨.polynomial 59, [23, 21, 36], ⟨468, true, (325541/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (325541/1000000)⟩, ⟨359, true, (42509/125000)⟩, ⟨356, true, (90703/250000)⟩, ⟨279, true, (330779/1000000)⟩, ⟨127, true, (310189/1000000)⟩, ⟨259, true, (42509/125000)⟩, ⟨258, true, (363811/1000000)⟩, ⟨249, true, (50317/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [99, 41, 98, 14, 68], ⟨24, true, (178987/1000000)⟩⟩, ⟨.polynomial 1, [100, 16, 99, 49, 69], ⟨28, true, (106151/1000000)⟩⟩, ⟨.polynomial 2, [16, 96, 18, 97, 68], ⟨36, true, (174023/1000000)⟩⟩, ⟨.polynomial 3, [98, 18, 14, 97, 69], ⟨68, true, (165389/1000000)⟩⟩, ⟨.polynomial 4, [103, 50, 20, 95, 63], ⟨38, true, (51217/500000)⟩⟩, ⟨.polynomial 6, [13, 86, 96, 88, 65], ⟨138, true, (25711/200000)⟩⟩, ⟨.polynomial 8, [19, 77, 99, 86, 68], ⟨139, true, (67777/500000)⟩⟩, ⟨.polynomial 11, [2, 81, 22, 88, 71], ⟨358, true, (50099/500000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (50099/500000)⟩, ⟨139, true, (67777/500000)⟩, ⟨138, true, (25711/200000)⟩, ⟨38, true, (51217/500000)⟩, ⟨68, true, (165389/1000000)⟩, ⟨36, true, (174023/1000000)⟩, ⟨28, true, (106151/1000000)⟩, ⟨24, true, (178987/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [86, 18, 48, 22, 1, 103, 73], ⟨369, true, (23031/200000)⟩⟩, ⟨.polynomial 15, [79, 18, 86, 99, 3, 98, 65], ⟨137, true, (4581/31250)⟩⟩, ⟨.polynomial 61, [94, 29, 51, 31, 26, 99, 79], ⟨257, true, (172651/1000000)⟩⟩, ⟨.polynomial 17, [91, 96, 89, 16, 13, 97, 68], ⟨156, true, (158317/1000000)⟩⟩, ⟨.polynomial 62, [42, 4, 49, 28, 8, 91, 46], ⟨78, true, (20559/125000)⟩⟩, ⟨.polynomial 19, [103, 92, 17, 97, 102, 93, 72], ⟨147, true, (38729/200000)⟩⟩, ⟨.polynomial 20, [103, 15, 17, 98, 21, 93, 73], ⟨479, true, (36493/250000)⟩⟩, ⟨.polynomial 21, [14, 93, 110, 23, 111, 98, 82], ⟨246, true, (9611/62500)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (9611/62500)⟩, ⟨479, true, (36493/250000)⟩, ⟨147, true, (38729/200000)⟩, ⟨78, true, (20559/125000)⟩, ⟨156, true, (158317/1000000)⟩, ⟨257, true, (172651/1000000)⟩, ⟨137, true, (4581/31250)⟩, ⟨369, true, (23031/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [57, 94, 110, 99, 111, 96, 83], ⟨456, true, (216957/1000000)⟩⟩, ⟨.polynomial 23, [111, 7, 47, 97, 48, 95, 84], ⟨567, true, (161723/1000000)⟩⟩, ⟨.polynomial 24, [2, 11, 103, 101, 25, 96, 76], ⟨469, true, (33763/200000)⟩⟩, ⟨.polynomial 63, [60, 96, 93, 37, 30, 98, 80], ⟨347, true, (2111/20000)⟩⟩, ⟨.polynomial 64, [118, 20, 26, 115, 18, 3, 81], ⟨246, true, (168501/1000000)⟩⟩, ⟨.polynomial 26, [120, 96, 37, 110, 119, 1, 80], ⟨47, true, (140959/1000000)⟩⟩, ⟨.polynomial 29, [31, 92, 112, 99, 30, 44, 76], ⟨278, true, (144539/1000000)⟩⟩, ⟨.polynomial 65, [41, 1, 3], ⟨34, true, (454363/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (454363/1000000)⟩, ⟨278, true, (144539/1000000)⟩, ⟨47, true, (140959/1000000)⟩, ⟨246, true, (168501/1000000)⟩, ⟨347, true, (2111/20000)⟩, ⟨469, true, (33763/200000)⟩, ⟨567, true, (161723/1000000)⟩, ⟨456, true, (216957/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (454363/1000000)⟩, ⟨278, true, (144539/1000000)⟩, ⟨47, true, (140959/1000000)⟩, ⟨246, true, (168501/1000000)⟩, ⟨347, true, (2111/20000)⟩, ⟨469, true, (33763/200000)⟩, ⟨567, true, (161723/1000000)⟩, ⟨456, true, (216957/1000000)⟩, ⟨479, true, (36493/250000)⟩, ⟨147, true, (38729/200000)⟩, ⟨78, true, (20559/125000)⟩, ⟨156, true, (158317/1000000)⟩, ⟨257, true, (172651/1000000)⟩, ⟨369, true, (23031/200000)⟩, ⟨358, true, (50099/500000)⟩, ⟨139, true, (67777/500000)⟩, ⟨138, true, (25711/200000)⟩, ⟨38, true, (51217/500000)⟩, ⟨36, true, (174023/1000000)⟩, ⟨468, true, (325541/1000000)⟩, ⟨359, true, (42509/125000)⟩, ⟨279, true, (330779/1000000)⟩, ⟨259, true, (42509/125000)⟩, ⟨14, true, (189847/500000)⟩, ⟨58, true, (708841/1000000)⟩, ⟨35, true, (731653/1000000)⟩, ⟨37, true, (103927/500000)⟩, ⟨27, true, (126133/1000000)⟩, ⟨367, true, (121637/1000000)⟩, ⟨237, true, (74391/500000)⟩, ⟨167, true, (101217/1000000)⟩, ⟨16, true, (62441/500000)⟩, ⟨67, true, (51583/500000)⟩, ⟨57, true, (179429/500000)⟩, ⟨568, false, (12011/20000)⟩, ⟨356, false, (595989/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨146, true, (40453/250000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 27, 29, 36, 39, 40, 42, 43, 44, 45, 47, 49, 54, 55, 57, 58, 63, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [18, 31, 65], ⟨13, true, (78381/200000)⟩⟩, ⟨.polynomial 31, [82, 81, 8], ⟨45, true, (402957/1000000)⟩⟩, ⟨.polynomial 66, [83, 80, 7], ⟨49, true, (70963/200000)⟩⟩, ⟨.polynomial 34, [32, 78, 7], ⟨234, true, (86833/250000)⟩⟩, ⟨.polynomial 35, [33, 16, 70], ⟨235, true, (414433/1000000)⟩⟩, ⟨.polynomial 39, [9, 68, 13], ⟨349, true, (172261/500000)⟩⟩, ⟨.polynomial 40, [72, 34, 12], ⟨356, true, (9409/25000)⟩⟩, ⟨.polynomial 67, [30, 61], ⟨15, true, (148781/1000000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (148781/1000000)⟩, ⟨356, true, (9409/25000)⟩, ⟨349, true, (172261/500000)⟩, ⟨235, true, (414433/1000000)⟩, ⟨234, true, (86833/250000)⟩, ⟨49, true, (70963/200000)⟩, ⟨45, true, (402957/1000000)⟩, ⟨13, true, (78381/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 68, [4], ⟨123, true, (86833/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 2, 89, 27, 88, 24, 68], ⟨169, true, (19503/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [66, 76, 43, 36, 8, 80], ⟨457, true, (93321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 77, 44, 37, 3, 78], ⟨157, true, (126413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [68, 78, 45, 38, 36, 26], ⟨578, true, (58117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 79, 46, 39, 92, 28, 72], ⟨179, true, (55211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [69, 79, 45, 32, 11, 8, 74], ⟨469, true, (35497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 80, 46, 33, 25, 79, 73], ⟨678, true, (103071/1000000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (103071/1000000)⟩, ⟨469, true, (35497/200000)⟩, ⟨179, true, (55211/500000)⟩, ⟨578, true, (58117/500000)⟩, ⟨157, true, (126413/500000)⟩, ⟨457, true, (93321/1000000)⟩, ⟨169, true, (19503/200000)⟩, ⟨123, true, (86833/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 23, 96, 97, 16, 41], ⟨36, true, (177289/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [71, 24, 97, 98, 102, 13, 12], ⟨236, true, (179067/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [69, 3, 96, 99, 45, 93, 39], ⟨267, true, (63541/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 6, 29, 52, 104, 14, 96], ⟨237, true, (38329/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [56, 50, 52, 51, 37, 36, 84], ⟨368, true, (25209/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 25, 96, 1, 105, 46, 19], ⟨57, true, (371579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [70, 26, 97, 2, 104, 5, 103], ⟨67, true, (104877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [71, 27, 98, 3, 45, 43, 84], ⟨579, true, (5229/31250)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (5229/31250)⟩, ⟨67, true, (104877/1000000)⟩, ⟨57, true, (371579/1000000)⟩, ⟨368, true, (25209/250000)⟩, ⟨237, true, (38329/250000)⟩, ⟨267, true, (63541/500000)⟩, ⟨236, true, (179067/1000000)⟩, ⟨36, true, (177289/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [70, 89, 97, 6, 46, 44, 83], ⟨569, true, (16263/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 90, 98, 7, 46, 88, 11], ⟨679, true, (4101/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 39, 97, 8, 109, 25, 105], ⟨16, true, (129917/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [70, 38, 100, 101, 102, 16, 36], ⟨467, true, (52231/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [63, 34, 56, 94, 113, 112, 110], ⟨27, true, (130961/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 35, 57, 95, 97, 91, 48], ⟨478, true, (64643/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [70, 6, 93, 96, 95, 41, 20], ⟨167, true, (12703/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [70, 89, 1, 40, 27, 22, 108], ⟨237, true, (2101/12500)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (2101/12500)⟩, ⟨167, true, (12703/125000)⟩, ⟨478, true, (64643/500000)⟩, ⟨27, true, (130961/1000000)⟩, ⟨467, true, (52231/500000)⟩, ⟨16, true, (129917/1000000)⟩, ⟨679, true, (4101/31250)⟩, ⟨569, true, (16263/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨237, true, (2101/12500)⟩, ⟨167, true, (12703/125000)⟩, ⟨478, true, (64643/500000)⟩, ⟨27, true, (130961/1000000)⟩, ⟨467, true, (52231/500000)⟩, ⟨16, true, (129917/1000000)⟩, ⟨679, true, (4101/31250)⟩, ⟨569, true, (16263/100000)⟩, ⟨579, true, (5229/31250)⟩, ⟨67, true, (104877/1000000)⟩, ⟨57, true, (371579/1000000)⟩, ⟨368, true, (25209/250000)⟩, ⟨267, true, (63541/500000)⟩, ⟨236, true, (179067/1000000)⟩, ⟨36, true, (177289/1000000)⟩, ⟨678, true, (103071/1000000)⟩, ⟨469, true, (35497/200000)⟩, ⟨578, true, (58117/500000)⟩, ⟨157, true, (126413/500000)⟩, ⟨169, true, (19503/200000)⟩, ⟨356, true, (9409/25000)⟩, ⟨45, true, (402957/1000000)⟩, ⟨278, true, (144539/1000000)⟩, ⟨47, true, (140959/1000000)⟩, ⟨246, true, (168501/1000000)⟩, ⟨347, true, (2111/20000)⟩, ⟨567, true, (161723/1000000)⟩, ⟨78, true, (20559/125000)⟩, ⟨257, true, (172651/1000000)⟩, ⟨358, true, (50099/500000)⟩, ⟨38, true, (51217/500000)⟩, ⟨35, true, (731653/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨356, false, (595989/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨146, true, (40453/250000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 25, 30, 33, 34, 35, 36, 38, 42, 44, 46, 49, 57, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 55, 17, 18, 20, 62, 11], ⟨367, true, (63779/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [33, 16, 18, 27, 32, 15, 31], ⟨37, true, (224913/1000000)⟩⟩, ⟨.polynomial 43, [11, 1], ⟨35, true, (147857/200000)⟩⟩, ⟨.polynomial 44, [12, 18], ⟨58, true, (357399/500000)⟩⟩, ⟨.polynomial 45, [2, 27, 29], ⟨34, true, (235711/500000)⟩⟩, ⟨.polynomial 69, [58, 15, 68], ⟨37, false, (102979/250000)⟩⟩, ⟨.polynomial 69, [59, 4, 69], ⟨57, false, (279291/500000)⟩⟩, ⟨.polynomial 46, [21, 12, 69], ⟨13, true, (200103/500000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (200103/500000)⟩, ⟨57, false, (279291/500000)⟩, ⟨37, false, (102979/250000)⟩, ⟨34, true, (235711/500000)⟩, ⟨58, true, (357399/500000)⟩, ⟨35, true, (147857/200000)⟩, ⟨37, true, (224913/1000000)⟩, ⟨367, true, (63779/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [86, 13, 43], ⟨14, true, (384729/1000000)⟩⟩, ⟨.polynomial 48, [32, 36, 11], ⟨48, true, (434717/1000000)⟩⟩, ⟨.polynomial 49, [88, 85, 26], ⟨49, true, (72697/200000)⟩⟩, ⟨.polynomial 70, [16, 20, 12], ⟨17, true, (168209/500000)⟩⟩, ⟨.polynomial 50, [12, 84, 37], ⟨234, true, (36663/100000)⟩⟩, ⟨.polynomial 51, [26, 83, 75], ⟨123, true, (365067/1000000)⟩⟩, ⟨.polynomial 52, [38, 82, 30], ⟨249, true, (219493/500000)⟩⟩, ⟨.polynomial 53, [43, 37, 32], ⟨258, true, (27089/62500)⟩⟩]
def state19 : List Endpoint := [⟨258, true, (27089/62500)⟩, ⟨249, true, (219493/500000)⟩, ⟨123, true, (365067/1000000)⟩, ⟨234, true, (36663/100000)⟩, ⟨17, true, (168209/500000)⟩, ⟨49, true, (72697/200000)⟩, ⟨48, true, (434717/1000000)⟩, ⟨14, true, (384729/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [87, 84, 23], ⟨259, true, (34863/100000)⟩⟩, ⟨.polynomial 55, [87, 29, 18], ⟨127, true, (160853/500000)⟩⟩, ⟨.polynomial 56, [30, 86, 24], ⟨279, true, (175657/500000)⟩⟩, ⟨.polynomial 57, [82, 18, 45], ⟨356, true, (382281/1000000)⟩⟩, ⟨.polynomial 58, [83, 80, 28], ⟨359, true, (22083/62500)⟩⟩, ⟨.polynomial 59, [25, 23, 36], ⟨468, true, (336819/1000000)⟩⟩, ⟨.polynomial 1, [104, 18, 103, 52, 75], ⟨28, true, (108449/1000000)⟩⟩, ⟨.polynomial 2, [18, 100, 20, 101, 74], ⟨36, true, (9049/50000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (9049/50000)⟩, ⟨28, true, (108449/1000000)⟩, ⟨468, true, (336819/1000000)⟩, ⟨359, true, (22083/62500)⟩, ⟨356, true, (382281/1000000)⟩, ⟨279, true, (175657/500000)⟩, ⟨127, true, (160853/500000)⟩, ⟨259, true, (34863/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [102, 20, 14, 101, 75], ⟨68, true, (171833/1000000)⟩⟩, ⟨.polynomial 4, [107, 54, 22, 99, 69], ⟨38, true, (51841/500000)⟩⟩, ⟨.polynomial 6, [12, 91, 100, 92, 71], ⟨138, true, (131951/1000000)⟩⟩, ⟨.polynomial 71, [48, 90, 37, 94, 80], ⟨457, true, (47557/500000)⟩⟩, ⟨.polynomial 72, [25, 87, 49, 57, 74], ⟨345, true, (62253/500000)⟩⟩, ⟨.polynomial 73, [20, 91, 34, 95, 81], ⟨146, true, (166681/1000000)⟩⟩, ⟨.polynomial 8, [22, 86, 106, 94, 77], ⟨139, true, (5519/40000)⟩⟩, ⟨.polynomial 74, [41, 92, 58, 94, 25], ⟨578, true, (60513/500000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (60513/500000)⟩, ⟨139, true, (5519/40000)⟩, ⟨146, true, (166681/1000000)⟩, ⟨345, true, (62253/500000)⟩, ⟨457, true, (47557/500000)⟩, ⟨138, true, (131951/1000000)⟩, ⟨38, true, (51841/500000)⟩, ⟨68, true, (171833/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [6, 91, 28, 97, 81], ⟨358, true, (3159/31250)⟩⟩, ⟨.polynomial 13, [95, 22, 52, 28, 2, 111, 83], ⟨369, true, (24597/200000)⟩⟩, ⟨.polynomial 15, [89, 21, 95, 107, 7, 106, 75], ⟨137, true, (75779/500000)⟩⟩, ⟨.polynomial 61, [6, 38, 56, 35, 32, 107, 89], ⟨257, true, (46589/250000)⟩⟩, ⟨.polynomial 17, [100, 104, 98, 19, 16, 105, 78], ⟨156, true, (161779/1000000)⟩⟩, ⟨.polynomial 62, [46, 4, 52, 34, 12, 100, 70], ⟨78, true, (86227/500000)⟩⟩, ⟨.polynomial 19, [111, 101, 20, 9, 110, 102, 82], ⟨147, true, (195961/1000000)⟩⟩, ⟨.polynomial 20, [111, 18, 20, 10, 24, 102, 83], ⟨479, true, (77973/500000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (77973/500000)⟩, ⟨147, true, (195961/1000000)⟩, ⟨78, true, (86227/500000)⟩, ⟨156, true, (161779/1000000)⟩, ⟨257, true, (46589/250000)⟩, ⟨137, true, (75779/500000)⟩, ⟨369, true, (24597/200000)⟩, ⟨358, true, (3159/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (77973/500000)⟩, ⟨147, true, (195961/1000000)⟩, ⟨78, true, (86227/500000)⟩, ⟨156, true, (161779/1000000)⟩, ⟨257, true, (46589/250000)⟩, ⟨137, true, (75779/500000)⟩, ⟨369, true, (24597/200000)⟩, ⟨358, true, (3159/31250)⟩, ⟨578, true, (60513/500000)⟩, ⟨139, true, (5519/40000)⟩, ⟨146, true, (166681/1000000)⟩, ⟨345, true, (62253/500000)⟩, ⟨457, true, (47557/500000)⟩, ⟨138, true, (131951/1000000)⟩, ⟨38, true, (51841/500000)⟩, ⟨36, true, (9049/50000)⟩, ⟨28, true, (108449/1000000)⟩, ⟨468, true, (336819/1000000)⟩, ⟨359, true, (22083/62500)⟩, ⟨279, true, (175657/500000)⟩, ⟨259, true, (34863/100000)⟩, ⟨258, true, (27089/62500)⟩, ⟨249, true, (219493/500000)⟩, ⟨123, true, (365067/1000000)⟩, ⟨234, true, (36663/100000)⟩, ⟨17, true, (168209/500000)⟩, ⟨48, true, (434717/1000000)⟩, ⟨57, false, (279291/500000)⟩, ⟨35, true, (147857/200000)⟩, ⟨37, true, (224913/1000000)⟩, ⟨367, true, (63779/500000)⟩, ⟨237, true, (2101/12500)⟩, ⟨167, true, (12703/125000)⟩, ⟨478, true, (64643/500000)⟩, ⟨27, true, (130961/1000000)⟩, ⟨16, true, (129917/1000000)⟩, ⟨67, true, (104877/1000000)⟩, ⟨57, true, (371579/1000000)⟩, ⟨45, true, (402957/1000000)⟩, ⟨246, true, (168501/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 30, 33, 37, 38, 39, 40, 41, 42, 43, 45, 49, 50, 61, 64, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [38, 68, 82, 72, 83, 70, 58], ⟨456, true, (218873/1000000)⟩⟩, ⟨.polynomial 23, [83, 6, 37, 71, 38, 69, 59], ⟨567, true, (41429/250000)⟩⟩, ⟨.polynomial 24, [41, 11, 75, 74, 24, 70, 51], ⟨469, true, (88797/500000)⟩⟩, ⟨.polynomial 63, [41, 70, 68, 32, 29, 72, 55], ⟨347, true, (22549/200000)⟩⟩, ⟨.polynomial 64, [90, 21, 25, 87, 20, 3, 56], ⟨246, true, (180283/1000000)⟩⟩, ⟨.polynomial 26, [92, 17, 33, 82, 91, 1, 55], ⟨47, true, (144829/1000000)⟩⟩, ⟨.polynomial 29, [30, 67, 84, 73, 29, 39, 51], ⟨278, true, (153969/1000000)⟩⟩, ⟨.polynomial 65, [36, 1, 3], ⟨34, true, (482487/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (482487/1000000)⟩, ⟨278, true, (153969/1000000)⟩, ⟨47, true, (144829/1000000)⟩, ⟨246, true, (180283/1000000)⟩, ⟨347, true, (22549/200000)⟩, ⟨469, true, (88797/500000)⟩, ⟨567, true, (41429/250000)⟩, ⟨456, true, (218873/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [23, 43, 76], ⟨13, true, (403897/1000000)⟩⟩, ⟨.polynomial 31, [92, 91, 8], ⟨45, true, (404873/1000000)⟩⟩, ⟨.polynomial 75, [93, 45, 20], ⟨14, true, (194799/500000)⟩⟩, ⟨.polynomial 66, [94, 91, 8], ⟨49, true, (181797/500000)⟩⟩, ⟨.polynomial 34, [43, 89, 8], ⟨234, true, (14953/40000)⟩⟩, ⟨.polynomial 35, [44, 17, 82], ⟨235, true, (111859/250000)⟩⟩, ⟨.polynomial 76, [18, 7, 22], ⟨258, true, (461351/1000000)⟩⟩, ⟨.polynomial 39, [11, 81, 15], ⟨349, true, (361691/1000000)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (361691/1000000)⟩, ⟨258, true, (461351/1000000)⟩, ⟨235, true, (111859/250000)⟩, ⟨234, true, (14953/40000)⟩, ⟨49, true, (181797/500000)⟩, ⟨14, true, (194799/500000)⟩, ⟨45, true, (404873/1000000)⟩, ⟨13, true, (403897/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [85, 46, 14], ⟨356, true, (193137/500000)⟩⟩, ⟨.polynomial 77, [42, 44], ⟨15, true, (6109/40000)⟩⟩, ⟨.polynomial 68, [5], ⟨123, true, (14953/40000)⟩⟩, ⟨.polynomial 78, [30], ⟨135, false, (437747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 3, 102, 35, 101, 29, 82], ⟨169, true, (24443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [80, 90, 58, 50, 11, 32], ⟨457, true, (95741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 91, 59, 51, 4, 92], ⟨157, true, (16353/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 92, 60, 52, 104, 32, 85], ⟨179, true, (56033/500000)⟩⟩]
def state25 : List Endpoint := [⟨179, true, (56033/500000)⟩, ⟨157, true, (16353/62500)⟩, ⟨457, true, (95741/1000000)⟩, ⟨169, true, (24443/250000)⟩, ⟨135, false, (437747/500000)⟩, ⟨123, true, (14953/40000)⟩, ⟨15, true, (6109/40000)⟩, ⟨356, true, (193137/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [82, 92, 59, 39, 13, 96], ⟨146, true, (167367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [83, 93, 60, 40, 13, 9, 88], ⟨469, true, (9201/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 94, 61, 41, 28, 93, 87], ⟨678, true, (20839/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [84, 26, 109, 110, 19, 55], ⟨36, true, (91317/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [85, 27, 110, 111, 115, 15, 14], ⟨236, true, (187961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [86, 28, 111, 112, 88, 40], ⟨356, false, (1862/3125)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [84, 4, 110, 113, 64, 107, 49], ⟨267, true, (2043/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [72, 63, 67, 66, 45, 44, 98], ⟨368, true, (25441/250000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (25441/250000)⟩, ⟨267, true, (2043/15625)⟩, ⟨356, false, (1862/3125)⟩, ⟨236, true, (187961/1000000)⟩, ⟨36, true, (91317/500000)⟩, ⟨678, true, (20839/200000)⟩, ⟨469, true, (9201/50000)⟩, ⟨146, true, (167367/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨368, true, (25441/250000)⟩, ⟨267, true, (2043/15625)⟩, ⟨356, false, (1862/3125)⟩, ⟨236, true, (187961/1000000)⟩, ⟨36, true, (91317/500000)⟩, ⟨678, true, (20839/200000)⟩, ⟨469, true, (9201/50000)⟩, ⟨146, true, (167367/1000000)⟩, ⟨179, true, (56033/500000)⟩, ⟨157, true, (16353/62500)⟩, ⟨457, true, (95741/1000000)⟩, ⟨169, true, (24443/250000)⟩, ⟨135, false, (437747/500000)⟩, ⟨123, true, (14953/40000)⟩, ⟨356, true, (193137/500000)⟩, ⟨258, true, (461351/1000000)⟩, ⟨234, true, (14953/40000)⟩, ⟨45, true, (404873/1000000)⟩, ⟨13, true, (403897/1000000)⟩, ⟨47, true, (144829/1000000)⟩, ⟨246, true, (180283/1000000)⟩, ⟨347, true, (22549/200000)⟩, ⟨456, true, (218873/1000000)⟩, ⟨479, true, (77973/500000)⟩, ⟨147, true, (195961/1000000)⟩, ⟨78, true, (86227/500000)⟩, ⟨156, true, (161779/1000000)⟩, ⟨137, true, (75779/500000)⟩, ⟨369, true, (24597/200000)⟩, ⟨358, true, (3159/31250)⟩, ⟨578, true, (60513/500000)⟩, ⟨345, true, (62253/500000)⟩, ⟨38, true, (51841/500000)⟩, ⟨468, true, (336819/1000000)⟩, ⟨359, true, (22083/62500)⟩, ⟨279, true, (175657/500000)⟩, ⟨259, true, (34863/100000)⟩, ⟨35, true, (147857/200000)⟩, ⟨367, true, (63779/500000)⟩, ⟨237, true, (2101/12500)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 22, 23, 26, 27, 28, 31, 32, 33, 34, 35, 37, 38, 39, 40, 43, 46, 49, 50, 51, 52, 60, 62, 63, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 21, 76, 39, 85, 37, 17], ⟨57, true, (75183/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 22, 77, 40, 84, 5, 83], ⟨67, true, (10563/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 23, 78, 41, 77, 16, 24], ⟨567, true, (166381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [53, 24, 79, 42, 39, 37, 66], ⟨579, true, (21669/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 71, 78, 7, 40, 38, 65], ⟨569, true, (20713/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 72, 79, 8, 40, 70, 13], ⟨679, true, (134829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 34, 78, 9, 90, 24, 86], ⟨16, true, (65699/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [52, 33, 81, 82, 83, 17, 31], ⟨467, true, (21/200)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (21/200)⟩, ⟨16, true, (65699/500000)⟩, ⟨679, true, (134829/1000000)⟩, ⟨569, true, (20713/125000)⟩, ⟨579, true, (21669/125000)⟩, ⟨567, true, (166381/1000000)⟩, ⟨67, true, (10563/100000)⟩, ⟨57, true, (75183/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 31, 73, 29, 75, 15, 19], ⟨167, true, (102177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [21, 18, 36, 77, 66, 61], ⟨17, false, (294941/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [12, 7, 48, 78, 96, 95, 93], ⟨27, true, (132819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 49, 79, 81, 75, 44], ⟨478, true, (26211/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [54, 72, 0, 36, 28, 25, 90], ⟨237, true, (2207/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [54, 73, 43, 22, 27, 80, 13], ⟨367, true, (129063/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [54, 19, 44, 11, 51, 18, 46], ⟨37, true, (229869/1000000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (741543/1000000)⟩⟩]
def state28 : List Endpoint := [⟨35, true, (741543/1000000)⟩, ⟨37, true, (229869/1000000)⟩, ⟨367, true, (129063/1000000)⟩, ⟨237, true, (2207/12500)⟩, ⟨478, true, (26211/200000)⟩, ⟨27, true, (132819/1000000)⟩, ⟨17, false, (294941/500000)⟩, ⟨167, true, (102177/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [14, 21], ⟨58, true, (28667/40000)⟩⟩, ⟨.polynomial 45, [2, 36, 38], ⟨34, true, (487443/1000000)⟩⟩, ⟨.polynomial 69, [76, 17, 86], ⟨37, false, (20379/50000)⟩⟩, ⟨.polynomial 69, [77, 4, 87], ⟨57, false, (276813/500000)⟩⟩, ⟨.polynomial 46, [24, 13, 87], ⟨13, true, (50879/125000)⟩⟩, ⟨.polynomial 48, [40, 46, 9], ⟨48, true, (224169/500000)⟩⟩, ⟨.polynomial 49, [104, 101, 28], ⟨49, true, (18501/50000)⟩⟩, ⟨.polynomial 70, [16, 21, 14], ⟨17, true, (67841/200000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (67841/200000)⟩, ⟨49, true, (18501/50000)⟩, ⟨48, true, (224169/500000)⟩, ⟨13, true, (50879/125000)⟩, ⟨57, false, (276813/500000)⟩, ⟨37, false, (20379/50000)⟩, ⟨34, true, (487443/1000000)⟩, ⟨58, true, (28667/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [11, 100, 45], ⟨234, true, (76461/200000)⟩⟩, ⟨.polynomial 51, [28, 99, 92], ⟨123, true, (373961/1000000)⟩⟩, ⟨.polynomial 52, [46, 98, 32], ⟨249, true, (457303/1000000)⟩⟩, ⟨.polynomial 54, [102, 99, 22], ⟨259, true, (43963/125000)⟩⟩, ⟨.polynomial 55, [102, 29, 19], ⟨127, true, (325929/1000000)⟩⟩, ⟨.polynomial 56, [30, 101, 23], ⟨279, true, (358581/1000000)⟩⟩, ⟨.polynomial 79, [51, 16, 22], ⟨346, true, (43351/125000)⟩⟩, ⟨.polynomial 57, [99, 17, 28], ⟨356, true, (97111/250000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (97111/250000)⟩, ⟨346, true, (43351/125000)⟩, ⟨279, true, (358581/1000000)⟩, ⟨127, true, (325929/1000000)⟩, ⟨259, true, (43963/125000)⟩, ⟨249, true, (457303/1000000)⟩, ⟨123, true, (373961/1000000)⟩, ⟨234, true, (76461/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨356, true, (97111/250000)⟩, ⟨346, true, (43351/125000)⟩, ⟨279, true, (358581/1000000)⟩, ⟨127, true, (325929/1000000)⟩, ⟨259, true, (43963/125000)⟩, ⟨249, true, (457303/1000000)⟩, ⟨123, true, (373961/1000000)⟩, ⟨234, true, (76461/200000)⟩, ⟨17, true, (67841/200000)⟩, ⟨49, true, (18501/50000)⟩, ⟨48, true, (224169/500000)⟩, ⟨13, true, (50879/125000)⟩, ⟨57, false, (276813/500000)⟩, ⟨37, false, (20379/50000)⟩, ⟨34, true, (487443/1000000)⟩, ⟨58, true, (28667/40000)⟩, ⟨35, true, (741543/1000000)⟩, ⟨37, true, (229869/1000000)⟩, ⟨367, true, (129063/1000000)⟩, ⟨237, true, (2207/12500)⟩, ⟨478, true, (26211/200000)⟩, ⟨27, true, (132819/1000000)⟩, ⟨17, false, (294941/500000)⟩, ⟨167, true, (102177/1000000)⟩, ⟨467, true, (21/200)⟩, ⟨16, true, (65699/500000)⟩, ⟨579, true, (21669/125000)⟩, ⟨67, true, (10563/100000)⟩, ⟨57, true, (75183/200000)⟩, ⟨356, false, (1862/3125)⟩, ⟨678, true, (20839/200000)⟩, ⟨169, true, (24443/250000)⟩, ⟨258, true, (461351/1000000)⟩, ⟨45, true, (404873/1000000)⟩, ⟨78, true, (86227/500000)⟩, ⟨358, true, (3159/31250)⟩, ⟨345, true, (62253/500000)⟩, ⟨38, true, (51841/500000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 34, 37, 43, 47, 49, 57, 61, 63, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [66, 63, 26], ⟨359, true, (44919/125000)⟩⟩, ⟨.polynomial 59, [25, 21, 31], ⟨468, true, (1361/4000)⟩⟩, ⟨.polynomial 1, [86, 17, 85, 39, 58], ⟨28, true, (21809/200000)⟩⟩, ⟨.polynomial 2, [17, 82, 19, 83, 57], ⟨36, true, (183713/1000000)⟩⟩, ⟨.polynomial 3, [84, 19, 14, 83, 58], ⟨68, true, (3483/20000)⟩⟩, ⟨.polynomial 4, [89, 40, 21, 81, 52], ⟨38, true, (104071/1000000)⟩⟩, ⟨.polynomial 6, [12, 74, 82, 75, 54], ⟨138, true, (26641/200000)⟩⟩, ⟨.polynomial 71, [40, 73, 35, 43, 63], ⟨457, true, (96357/1000000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (96357/1000000)⟩, ⟨138, true, (26641/200000)⟩, ⟨38, true, (104071/1000000)⟩, ⟨68, true, (3483/20000)⟩, ⟨36, true, (183713/1000000)⟩, ⟨28, true, (21809/200000)⟩, ⟨468, true, (1361/4000)⟩, ⟨359, true, (44919/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 72, [24, 70, 41, 43, 57], ⟨345, true, (1003/8000)⟩⟩, ⟨.polynomial 8, [20, 68, 87, 76, 59], ⟨139, true, (138937/1000000)⟩⟩, ⟨.polynomial 74, [38, 74, 44, 76, 23], ⟨578, true, (31281/250000)⟩⟩, ⟨.polynomial 11, [5, 73, 26, 79, 63], ⟨358, true, (12671/125000)⟩⟩, ⟨.polynomial 13, [77, 21, 43, 26, 2, 92, 65], ⟨369, true, (15769/125000)⟩⟩, ⟨.polynomial 15, [71, 20, 77, 88, 6, 87, 57], ⟨137, true, (19243/125000)⟩⟩, ⟨.polynomial 61, [5, 35, 47, 33, 30, 88, 71], ⟨257, true, (38323/200000)⟩⟩, ⟨.polynomial 80, [84, 85, 80, 20, 16, 86, 60], ⟨146, true, (4247/25000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (4247/25000)⟩, ⟨257, true, (38323/200000)⟩, ⟨137, true, (19243/125000)⟩, ⟨369, true, (15769/125000)⟩, ⟨358, true, (12671/125000)⟩, ⟨578, true, (31281/250000)⟩, ⟨139, true, (138937/1000000)⟩, ⟨345, true, (1003/8000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 17, [83, 86, 81, 20, 16, 87, 61], ⟨156, true, (4073/25000)⟩⟩, ⟨.polynomial 62, [44, 5, 47, 33, 12, 83, 46], ⟨78, true, (87413/500000)⟩⟩, ⟨.polynomial 19, [93, 84, 21, 9, 92, 85, 65], ⟨147, true, (39407/200000)⟩⟩, ⟨.polynomial 20, [93, 18, 21, 10, 24, 85, 66], ⟨479, true, (20071/125000)⟩⟩, ⟨.polynomial 22, [53, 85, 99, 89, 100, 87, 75], ⟨456, true, (219143/1000000)⟩⟩, ⟨.polynomial 23, [100, 7, 48, 88, 49, 86, 76], ⟨567, true, (41831/250000)⟩⟩, ⟨.polynomial 63, [55, 86, 84, 39, 32, 88, 71], ⟨347, true, (114919/1000000)⟩⟩, ⟨.polynomial 64, [106, 21, 55, 103, 20, 2, 72], ⟨246, true, (184521/1000000)⟩⟩]
def state33 : List Endpoint := [⟨246, true, (184521/1000000)⟩, ⟨347, true, (114919/1000000)⟩, ⟨567, true, (41831/250000)⟩, ⟨456, true, (219143/1000000)⟩, ⟨479, true, (20071/125000)⟩, ⟨147, true, (39407/200000)⟩, ⟨78, true, (87413/500000)⟩, ⟨156, true, (4073/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [108, 16, 40, 98, 107, 1, 71], ⟨47, true, (146067/1000000)⟩⟩, ⟨.polynomial 29, [32, 83, 100, 89, 31, 45, 67], ⟨278, true, (157699/1000000)⟩⟩, ⟨.polynomial 65, [43, 1, 3], ⟨34, true, (98171/200000)⟩⟩, ⟨.polynomial 30, [23, 52, 92], ⟨13, true, (408111/1000000)⟩⟩, ⟨.polynomial 31, [108, 107, 7], ⟨45, true, (405143/1000000)⟩⟩, ⟨.polynomial 34, [48, 103, 6], ⟨234, true, (384479/1000000)⟩⟩, ⟨.polynomial 35, [49, 15, 96], ⟨235, true, (18447/40000)⟩⟩, ⟨.polynomial 76, [16, 5, 20], ⟨258, true, (237219/500000)⟩⟩]
def state34 : List Endpoint := [⟨258, true, (237219/500000)⟩, ⟨235, true, (18447/40000)⟩, ⟨234, true, (384479/1000000)⟩, ⟨45, true, (405143/1000000)⟩, ⟨13, true, (408111/1000000)⟩, ⟨34, true, (98171/200000)⟩, ⟨278, true, (157699/1000000)⟩, ⟨47, true, (146067/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 39, [9, 95, 12], ⟨349, true, (368487/1000000)⟩⟩, ⟨.polynomial 40, [99, 51, 11], ⟨356, true, (389387/1000000)⟩⟩, ⟨.polynomial 77, [42, 46], ⟨15, true, (77817/500000)⟩⟩, ⟨.polynomial 68, [5], ⟨123, true, (384479/1000000)⟩⟩, ⟨.polynomial 78, [27], ⟨135, false, (6997/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 3, 116, 33, 115, 27, 96], ⟨169, true, (48937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [94, 104, 66, 55, 3, 105], ⟨157, true, (13241/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 105, 67, 56, 117, 29, 98], ⟨179, true, (112701/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (112701/1000000)⟩, ⟨157, true, (13241/50000)⟩, ⟨169, true, (48937/500000)⟩, ⟨135, false, (6997/8000)⟩, ⟨123, true, (384479/1000000)⟩, ⟨15, true, (77817/500000)⟩, ⟨356, true, (389387/1000000)⟩, ⟨349, true, (368487/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨179, true, (112701/1000000)⟩, ⟨157, true, (13241/50000)⟩, ⟨169, true, (48937/500000)⟩, ⟨135, false, (6997/8000)⟩, ⟨123, true, (384479/1000000)⟩, ⟨356, true, (389387/1000000)⟩, ⟨349, true, (368487/1000000)⟩, ⟨258, true, (237219/500000)⟩, ⟨235, true, (18447/40000)⟩, ⟨234, true, (384479/1000000)⟩, ⟨45, true, (405143/1000000)⟩, ⟨13, true, (408111/1000000)⟩, ⟨34, true, (98171/200000)⟩, ⟨47, true, (146067/1000000)⟩, ⟨246, true, (184521/1000000)⟩, ⟨347, true, (114919/1000000)⟩, ⟨456, true, (219143/1000000)⟩, ⟨479, true, (20071/125000)⟩, ⟨147, true, (39407/200000)⟩, ⟨78, true, (87413/500000)⟩, ⟨156, true, (4073/25000)⟩, ⟨146, true, (4247/25000)⟩, ⟨137, true, (19243/125000)⟩, ⟨369, true, (15769/125000)⟩, ⟨358, true, (12671/125000)⟩, ⟨578, true, (31281/250000)⟩, ⟨345, true, (1003/8000)⟩, ⟨138, true, (26641/200000)⟩, ⟨38, true, (104071/1000000)⟩, ⟨36, true, (183713/1000000)⟩, ⟨468, true, (1361/4000)⟩, ⟨359, true, (44919/125000)⟩, ⟨279, true, (358581/1000000)⟩, ⟨259, true, (43963/125000)⟩, ⟨49, true, (18501/50000)⟩, ⟨35, true, (741543/1000000)⟩, ⟨367, true, (129063/1000000)⟩, ⟨237, true, (2207/12500)⟩, ⟨27, true, (132819/1000000)⟩, ⟨17, false, (294941/500000)⟩, ⟨167, true, (102177/1000000)⟩, ⟨16, true, (65699/500000)⟩, ⟨67, true, (10563/100000)⟩, ⟨57, true, (75183/200000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 36, 38, 39, 42, 44, 49, 56, 58, 59, 61, 62, 63, 65, 67, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [61, 71, 41, 29, 34, 6, 66], ⟨469, true, (93441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 72, 42, 30, 20, 71, 65], ⟨678, true, (10453/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 18, 87, 88, 14, 37], ⟨36, true, (184223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 19, 88, 89, 93, 12, 11], ⟨236, true, (191607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [64, 20, 89, 90, 66, 30], ⟨356, false, (59571/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [62, 4, 88, 91, 43, 85, 37], ⟨267, true, (13213/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [61, 31, 25, 49, 16, 74], ⟨457, true, (48861/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [46, 47, 49, 48, 35, 34, 77], ⟨368, true, (102117/1000000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (102117/1000000)⟩, ⟨457, true, (48861/500000)⟩, ⟨267, true, (13213/100000)⟩, ⟨356, false, (59571/100000)⟩, ⟨236, true, (191607/1000000)⟩, ⟨36, true, (184223/1000000)⟩, ⟨678, true, (10453/100000)⟩, ⟨469, true, (93441/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [62, 23, 88, 45, 97, 43, 18], ⟨57, true, (377923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [63, 24, 89, 46, 96, 6, 95], ⟨67, true, (52927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [64, 25, 90, 47, 89, 15, 26], ⟨567, true, (168509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [65, 26, 91, 48, 44, 42, 78], ⟨579, true, (87789/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 83, 90, 8, 45, 43, 77], ⟨569, true, (83493/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 84, 91, 9, 45, 82, 13], ⟨679, true, (68071/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 37, 90, 10, 102, 25, 98], ⟨16, true, (65959/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [64, 35, 93, 94, 95, 8, 33], ⟨467, true, (105347/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (105347/1000000)⟩, ⟨16, true, (65959/500000)⟩, ⟨679, true, (68071/500000)⟩, ⟨569, true, (83493/500000)⟩, ⟨579, true, (87789/500000)⟩, ⟨567, true, (168509/1000000)⟩, ⟨67, true, (52927/500000)⟩, ⟨57, true, (377923/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 33, 85, 31, 87, 37, 18], ⟨167, true, (102491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 39, 89, 78, 73], ⟨17, false, (147453/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 54, 90, 108, 107, 105], ⟨27, true, (133297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 8, 55, 91, 93, 87, 49], ⟨478, true, (131599/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [66, 84, 0, 38, 29, 24, 102], ⟨237, true, (179941/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 85, 46, 22, 26, 92, 13], ⟨367, true, (32391/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [66, 20, 47, 11, 57, 19, 50], ⟨37, true, (231727/1000000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (185567/250000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (185567/250000)⟩, ⟨37, true, (231727/1000000)⟩, ⟨367, true, (32391/250000)⟩, ⟨237, true, (179941/1000000)⟩, ⟨478, true, (131599/1000000)⟩, ⟨27, true, (133297/1000000)⟩, ⟨17, false, (147453/250000)⟩, ⟨167, true, (102491/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨35, true, (185567/250000)⟩, ⟨37, true, (231727/1000000)⟩, ⟨367, true, (32391/250000)⟩, ⟨237, true, (179941/1000000)⟩, ⟨478, true, (131599/1000000)⟩, ⟨27, true, (133297/1000000)⟩, ⟨17, false, (147453/250000)⟩, ⟨167, true, (102491/1000000)⟩, ⟨467, true, (105347/1000000)⟩, ⟨16, true, (65959/500000)⟩, ⟨679, true, (68071/500000)⟩, ⟨569, true, (83493/500000)⟩, ⟨579, true, (87789/500000)⟩, ⟨567, true, (168509/1000000)⟩, ⟨67, true, (52927/500000)⟩, ⟨57, true, (377923/1000000)⟩, ⟨267, true, (13213/100000)⟩, ⟨356, false, (59571/100000)⟩, ⟨36, true, (184223/1000000)⟩, ⟨678, true, (10453/100000)⟩, ⟨469, true, (93441/500000)⟩, ⟨169, true, (48937/500000)⟩, ⟨123, true, (384479/1000000)⟩, ⟨258, true, (237219/500000)⟩, ⟨45, true, (405143/1000000)⟩, ⟨47, true, (146067/1000000)⟩, ⟨246, true, (184521/1000000)⟩, ⟨347, true, (114919/1000000)⟩, ⟨78, true, (87413/500000)⟩, ⟨358, true, (12671/125000)⟩, ⟨578, true, (31281/250000)⟩, ⟨38, true, (104071/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 26, 28, 31, 34, 37, 38, 39, 43, 48, 49, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [14, 19], ⟨58, true, (358617/500000)⟩⟩, ⟨.polynomial 45, [2, 26, 28], ⟨34, true, (492713/1000000)⟩⟩, ⟨.polynomial 69, [52, 17, 62], ⟨37, false, (101393/250000)⟩⟩, ⟨.polynomial 69, [53, 4, 63], ⟨57, false, (68971/125000)⟩⟩, ⟨.polynomial 46, [22, 13, 63], ⟨13, true, (409141/1000000)⟩⟩, ⟨.polynomial 48, [30, 33, 9], ⟨48, true, (113123/250000)⟩⟩, ⟨.polynomial 49, [80, 77, 26], ⟨49, true, (186441/500000)⟩⟩, ⟨.polynomial 70, [16, 21, 14], ⟨17, true, (340263/1000000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (340263/1000000)⟩, ⟨49, true, (186441/500000)⟩, ⟨48, true, (113123/250000)⟩, ⟨13, true, (409141/1000000)⟩, ⟨57, false, (68971/125000)⟩, ⟨37, false, (101393/250000)⟩, ⟨34, true, (492713/1000000)⟩, ⟨58, true, (358617/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [11, 76, 35], ⟨234, true, (19393/50000)⟩⟩, ⟨.polynomial 52, [35, 73, 29], ⟨249, true, (464403/1000000)⟩⟩, ⟨.polynomial 54, [77, 74, 21], ⟨259, true, (176493/500000)⟩⟩, ⟨.polynomial 55, [77, 27, 18], ⟨127, true, (327621/1000000)⟩⟩, ⟨.polynomial 56, [28, 76, 22], ⟨279, true, (45159/125000)⟩⟩, ⟨.polynomial 79, [40, 15, 21], ⟨346, true, (34983/100000)⟩⟩, ⟨.polynomial 57, [74, 16, 27], ⟨356, true, (391073/1000000)⟩⟩, ⟨.polynomial 58, [75, 72, 27], ⟨359, true, (180789/500000)⟩⟩]
def state40 : List Endpoint := [⟨359, true, (180789/500000)⟩, ⟨356, true, (391073/1000000)⟩, ⟨346, true, (34983/100000)⟩, ⟨279, true, (45159/125000)⟩, ⟨127, true, (327621/1000000)⟩, ⟨259, true, (176493/500000)⟩, ⟨249, true, (464403/1000000)⟩, ⟨234, true, (19393/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [24, 20, 35], ⟨468, true, (85369/250000)⟩⟩, ⟨.polynomial 1, [95, 16, 94, 48, 67], ⟨28, true, (109229/1000000)⟩⟩, ⟨.polynomial 2, [16, 91, 18, 92, 66], ⟨36, true, (184609/1000000)⟩⟩, ⟨.polynomial 3, [93, 18, 13, 92, 67], ⟨68, true, (87427/500000)⟩⟩, ⟨.polynomial 4, [98, 49, 20, 90, 61], ⟨38, true, (20839/200000)⟩⟩, ⟨.polynomial 6, [43, 83, 91, 84, 63], ⟨138, true, (134687/1000000)⟩⟩, ⟨.polynomial 72, [22, 78, 46, 51, 65], ⟨345, true, (125613/1000000)⟩⟩, ⟨.polynomial 81, [47, 53, 38, 79, 66], ⟨457, true, (19587/200000)⟩⟩]
def state41 : List Endpoint := [⟨457, true, (19587/200000)⟩, ⟨345, true, (125613/1000000)⟩, ⟨138, true, (134687/1000000)⟩, ⟨38, true, (20839/200000)⟩, ⟨68, true, (87427/500000)⟩, ⟨36, true, (184609/1000000)⟩, ⟨28, true, (109229/1000000)⟩, ⟨468, true, (85369/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 8, [19, 77, 96, 85, 68], ⟨139, true, (69617/500000)⟩⟩, ⟨.polynomial 74, [40, 83, 53, 85, 22], ⟨578, true, (31687/250000)⟩⟩, ⟨.polynomial 11, [5, 82, 25, 88, 72], ⟨358, true, (101453/1000000)⟩⟩, ⟨.polynomial 13, [86, 20, 48, 25, 2, 101, 74], ⟨369, true, (127293/1000000)⟩⟩, ⟨.polynomial 15, [80, 19, 86, 97, 6, 96, 66], ⟨137, true, (30987/200000)⟩⟩, ⟨.polynomial 61, [6, 34, 53, 32, 29, 97, 80], ⟨257, true, (96769/500000)⟩⟩, ⟨.polynomial 80, [93, 94, 89, 20, 16, 95, 69], ⟨146, true, (17113/100000)⟩⟩, ⟨.polynomial 17, [92, 95, 90, 20, 16, 96, 70], ⟨156, true, (163403/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (163403/1000000)⟩, ⟨146, true, (17113/100000)⟩, ⟨257, true, (96769/500000)⟩, ⟨137, true, (30987/200000)⟩, ⟨369, true, (127293/1000000)⟩, ⟨358, true, (101453/1000000)⟩, ⟨578, true, (31687/250000)⟩, ⟨139, true, (69617/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 62, [46, 5, 51, 32, 12, 92, 49], ⟨78, true, (175571/1000000)⟩⟩, ⟨.polynomial 19, [102, 93, 21, 10, 101, 94, 74], ⟨147, true, (197421/1000000)⟩⟩, ⟨.polynomial 20, [102, 18, 21, 11, 24, 94, 75], ⟨479, true, (81141/500000)⟩⟩, ⟨.polynomial 22, [59, 94, 108, 98, 109, 96, 84], ⟨456, true, (219181/1000000)⟩⟩, ⟨.polynomial 63, [60, 94, 92, 37, 30, 96, 79], ⟨347, true, (57793/500000)⟩⟩, ⟨.polynomial 64, [114, 20, 60, 111, 19, 1, 80], ⟨246, true, (3727/20000)⟩⟩, ⟨.polynomial 26, [116, 14, 38, 106, 115, 1, 79], ⟨47, true, (146599/1000000)⟩⟩, ⟨.polynomial 29, [30, 91, 108, 97, 61, 43, 75], ⟨278, true, (1601/10000)⟩⟩]
def state43 : List Endpoint := [⟨278, true, (1601/10000)⟩, ⟨47, true, (146599/1000000)⟩, ⟨246, true, (3727/20000)⟩, ⟨347, true, (57793/500000)⟩, ⟨456, true, (219181/1000000)⟩, ⟨479, true, (81141/500000)⟩, ⟨147, true, (197421/1000000)⟩, ⟨78, true, (175571/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨278, true, (1601/10000)⟩, ⟨47, true, (146599/1000000)⟩, ⟨246, true, (3727/20000)⟩, ⟨347, true, (57793/500000)⟩, ⟨456, true, (219181/1000000)⟩, ⟨479, true, (81141/500000)⟩, ⟨147, true, (197421/1000000)⟩, ⟨78, true, (175571/1000000)⟩, ⟨156, true, (163403/1000000)⟩, ⟨146, true, (17113/100000)⟩, ⟨257, true, (96769/500000)⟩, ⟨137, true, (30987/200000)⟩, ⟨369, true, (127293/1000000)⟩, ⟨358, true, (101453/1000000)⟩, ⟨578, true, (31687/250000)⟩, ⟨139, true, (69617/500000)⟩, ⟨345, true, (125613/1000000)⟩, ⟨138, true, (134687/1000000)⟩, ⟨38, true, (20839/200000)⟩, ⟨36, true, (184609/1000000)⟩, ⟨468, true, (85369/250000)⟩, ⟨359, true, (180789/500000)⟩, ⟨356, true, (391073/1000000)⟩, ⟨279, true, (45159/125000)⟩, ⟨259, true, (176493/500000)⟩, ⟨17, true, (340263/1000000)⟩, ⟨49, true, (186441/500000)⟩, ⟨57, false, (68971/125000)⟩, ⟨35, true, (185567/250000)⟩, ⟨37, true, (231727/1000000)⟩, ⟨367, true, (32391/250000)⟩, ⟨237, true, (179941/1000000)⟩, ⟨27, true, (133297/1000000)⟩, ⟨17, false, (147453/250000)⟩, ⟨167, true, (102491/1000000)⟩, ⟨16, true, (65959/500000)⟩, ⟨67, true, (52927/500000)⟩, ⟨57, true, (377923/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 27, 29, 32, 33, 36, 40, 41, 42, 43, 45, 46, 47, 49, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 65, [29, 1, 3], ⟨34, true, (61739/125000)⟩⟩, ⟨.polynomial 30, [20, 36, 66], ⟨13, true, (409527/1000000)⟩⟩, ⟨.polynomial 31, [82, 81, 6], ⟨45, true, (405181/1000000)⟩⟩, ⟨.polynomial 34, [34, 77, 6], ⟨234, true, (388527/1000000)⟩⟩, ⟨.polynomial 35, [35, 14, 70], ⟨235, true, (466479/1000000)⟩⟩, ⟨.polynomial 76, [15, 5, 19], ⟨258, true, (240193/500000)⟩⟩, ⟨.polynomial 39, [9, 69, 11], ⟨349, true, (92717/250000)⟩⟩, ⟨.polynomial 77, [32, 34], ⟨15, true, (156737/1000000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (156737/1000000)⟩, ⟨349, true, (92717/250000)⟩, ⟨258, true, (240193/500000)⟩, ⟨235, true, (466479/1000000)⟩, ⟨234, true, (388527/1000000)⟩, ⟨45, true, (405181/1000000)⟩, ⟨13, true, (409527/1000000)⟩, ⟨34, true, (61739/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 68, [4], ⟨123, true, (388527/1000000)⟩⟩, ⟨.polynomial 78, [25], ⟨135, false, (874387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 32, 89, 29, 88, 25, 69], ⟨169, true, (19581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 77, 48, 40, 3, 78], ⟨157, true, (33283/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 78, 49, 41, 90, 27, 71], ⟨179, true, (56467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 78, 48, 32, 39, 6, 73], ⟨469, true, (93989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 79, 49, 33, 21, 78, 72], ⟨678, true, (20927/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [69, 19, 94, 95, 14, 43], ⟨36, true, (46197/250000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (46197/250000)⟩, ⟨678, true, (20927/200000)⟩, ⟨469, true, (93989/500000)⟩, ⟨179, true, (56467/500000)⟩, ⟨157, true, (33283/125000)⟩, ⟨169, true, (19581/200000)⟩, ⟨135, false, (874387/1000000)⟩, ⟨123, true, (388527/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [70, 20, 95, 96, 100, 12, 11], ⟨236, true, (38601/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [71, 21, 96, 97, 73, 33], ⟨356, false, (297837/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [69, 4, 95, 98, 50, 92, 41], ⟨267, true, (132597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [68, 33, 26, 56, 16, 81], ⟨457, true, (98691/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [53, 54, 56, 55, 38, 37, 84], ⟨368, true, (51213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 24, 95, 52, 104, 49, 18], ⟨57, true, (378681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [70, 25, 96, 53, 103, 6, 102], ⟨67, true, (105933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [71, 26, 97, 54, 96, 45, 27], ⟨567, true, (42351/250000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (42351/250000)⟩, ⟨67, true, (105933/1000000)⟩, ⟨57, true, (378681/1000000)⟩, ⟨368, true, (51213/500000)⟩, ⟨457, true, (98691/1000000)⟩, ⟨267, true, (132597/1000000)⟩, ⟨356, false, (297837/500000)⟩, ⟨236, true, (38601/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [72, 27, 98, 55, 48, 45, 85], ⟨579, true, (176377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 90, 97, 8, 49, 46, 84], ⟨569, true, (4187/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 91, 98, 9, 49, 89, 13], ⟨679, true, (136631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [72, 39, 97, 10, 109, 25, 105], ⟨16, true, (132093/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [71, 36, 100, 101, 102, 8, 34], ⟨467, true, (105501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 34, 92, 32, 94, 38, 18], ⟨167, true, (102643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 41, 96, 85, 80], ⟨17, false, (589793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 61, 97, 115, 114, 112], ⟨27, true, (8341/62500)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (8341/62500)⟩, ⟨17, false, (589793/1000000)⟩, ⟨167, true, (102643/1000000)⟩, ⟨467, true, (105501/1000000)⟩, ⟨16, true, (132093/1000000)⟩, ⟨679, true, (136631/1000000)⟩, ⟨569, true, (4187/25000)⟩, ⟨579, true, (176377/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨27, true, (8341/62500)⟩, ⟨17, false, (589793/1000000)⟩, ⟨167, true, (102643/1000000)⟩, ⟨467, true, (105501/1000000)⟩, ⟨16, true, (132093/1000000)⟩, ⟨679, true, (136631/1000000)⟩, ⟨569, true, (4187/25000)⟩, ⟨579, true, (176377/1000000)⟩, ⟨567, true, (42351/250000)⟩, ⟨67, true, (105933/1000000)⟩, ⟨57, true, (378681/1000000)⟩, ⟨368, true, (51213/500000)⟩, ⟨267, true, (132597/1000000)⟩, ⟨356, false, (297837/500000)⟩, ⟨36, true, (46197/250000)⟩, ⟨678, true, (20927/200000)⟩, ⟨469, true, (93989/500000)⟩, ⟨157, true, (33283/125000)⟩, ⟨169, true, (19581/200000)⟩, ⟨123, true, (388527/1000000)⟩, ⟨258, true, (240193/500000)⟩, ⟨234, true, (388527/1000000)⟩, ⟨45, true, (405181/1000000)⟩, ⟨47, true, (146599/1000000)⟩, ⟨246, true, (3727/20000)⟩, ⟨347, true, (57793/500000)⟩, ⟨147, true, (197421/1000000)⟩, ⟨78, true, (175571/1000000)⟩, ⟨358, true, (101453/1000000)⟩, ⟨578, true, (31687/250000)⟩, ⟨38, true, (20839/200000)⟩, ⟨468, true, (85369/250000)⟩, ⟨356, true, (391073/1000000)⟩, ⟨35, true, (185567/250000)⟩, ⟨367, true, (32391/250000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 23, 26, 28, 29, 33, 34, 35, 38, 39, 45, 46, 50, 52, 54, 60, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 34, 63, 65, 59, 31], ⟨478, true, (131793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 56, 0, 27, 22, 20, 74], ⟨237, true, (7249/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 57, 31, 19, 34, 64, 13], ⟨367, true, (8117/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [38, 18, 32, 11, 36, 17, 33], ⟨37, true, (232377/1000000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (148531/200000)⟩⟩, ⟨.polynomial 44, [14, 20], ⟨58, true, (358709/500000)⟩⟩, ⟨.polynomial 45, [2, 29, 31], ⟨34, true, (247281/500000)⟩⟩, ⟨.polynomial 69, [60, 17, 70], ⟨37, false, (202407/500000)⟩⟩]
def state48 : List Endpoint := [⟨37, false, (202407/500000)⟩, ⟨34, true, (247281/500000)⟩, ⟨58, true, (358709/500000)⟩, ⟨35, true, (148531/200000)⟩, ⟨37, true, (232377/1000000)⟩, ⟨367, true, (8117/62500)⟩, ⟨237, true, (7249/40000)⟩, ⟨478, true, (131793/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [61, 4, 71], ⟨57, false, (275559/500000)⟩⟩, ⟨.polynomial 46, [23, 13, 71], ⟨13, true, (409881/1000000)⟩⟩, ⟨.polynomial 48, [33, 37, 9], ⟨48, true, (453963/1000000)⟩⟩, ⟨.polynomial 49, [88, 85, 27], ⟨49, true, (186989/500000)⟩⟩, ⟨.polynomial 70, [16, 21, 14], ⟨17, true, (340669/1000000)⟩⟩, ⟨.polynomial 50, [11, 84, 38], ⟨234, true, (389811/1000000)⟩⟩, ⟨.polynomial 52, [38, 81, 30], ⟨249, true, (7302/15625)⟩⟩, ⟨.polynomial 54, [85, 82, 21], ⟨259, true, (8837/25000)⟩⟩]
def state49 : List Endpoint := [⟨259, true, (8837/25000)⟩, ⟨249, true, (7302/15625)⟩, ⟨234, true, (389811/1000000)⟩, ⟨17, true, (340669/1000000)⟩, ⟨49, true, (186989/500000)⟩, ⟨48, true, (453963/1000000)⟩, ⟨13, true, (409881/1000000)⟩, ⟨57, false, (275559/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 55, [85, 28, 18], ⟨127, true, (4103/12500)⟩⟩, ⟨.polynomial 56, [29, 84, 22], ⟨279, true, (90557/250000)⟩⟩, ⟨.polynomial 79, [43, 15, 21], ⟨346, true, (350959/1000000)⟩⟩, ⟨.polynomial 57, [82, 16, 27], ⟨356, true, (98069/250000)⟩⟩, ⟨.polynomial 58, [83, 80, 27], ⟨359, true, (362377/1000000)⟩⟩, ⟨.polynomial 59, [24, 20, 36], ⟨468, true, (341929/1000000)⟩⟩, ⟨.polynomial 1, [103, 16, 102, 52, 75], ⟨28, true, (13661/125000)⟩⟩, ⟨.polynomial 2, [16, 99, 18, 100, 74], ⟨36, true, (184943/1000000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (184943/1000000)⟩, ⟨28, true, (13661/125000)⟩, ⟨468, true, (341929/1000000)⟩, ⟨359, true, (362377/1000000)⟩, ⟨356, true, (98069/250000)⟩, ⟨346, true, (350959/1000000)⟩, ⟨279, true, (90557/250000)⟩, ⟨127, true, (4103/12500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 3, [101, 18, 13, 100, 75], ⟨68, true, (87551/500000)⟩⟩, ⟨.polynomial 4, [106, 53, 20, 98, 69], ⟨38, true, (52127/500000)⟩⟩, ⟨.polynomial 6, [45, 91, 99, 92, 71], ⟨138, true, (135257/1000000)⟩⟩, ⟨.polynomial 72, [22, 86, 49, 55, 73], ⟨345, true, (62849/500000)⟩⟩, ⟨.polynomial 81, [50, 57, 38, 87, 74], ⟨457, true, (24693/250000)⟩⟩, ⟨.polynomial 8, [19, 85, 104, 93, 76], ⟨139, true, (69669/500000)⟩⟩, ⟨.polynomial 74, [40, 91, 57, 93, 22], ⟨578, true, (127331/1000000)⟩⟩, ⟨.polynomial 11, [5, 90, 25, 96, 80], ⟨358, true, (101483/1000000)⟩⟩]
def state51 : List Endpoint := [⟨358, true, (101483/1000000)⟩, ⟨578, true, (127331/1000000)⟩, ⟨139, true, (69669/500000)⟩, ⟨457, true, (24693/250000)⟩, ⟨345, true, (62849/500000)⟩, ⟨138, true, (135257/1000000)⟩, ⟨38, true, (52127/500000)⟩, ⟨68, true, (87551/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 13, [94, 20, 50, 25, 2, 109, 82], ⟨369, true, (63851/500000)⟩⟩, ⟨.polynomial 15, [88, 19, 94, 105, 6, 104, 74], ⟨137, true, (15529/100000)⟩⟩, ⟨.polynomial 61, [6, 34, 56, 32, 29, 105, 88], ⟨257, true, (194263/1000000)⟩⟩, ⟨.polynomial 80, [101, 102, 97, 20, 16, 103, 77], ⟨146, true, (171631/1000000)⟩⟩, ⟨.polynomial 17, [100, 103, 98, 20, 16, 104, 78], ⟨156, true, (163613/1000000)⟩⟩, ⟨.polynomial 62, [46, 5, 52, 32, 12, 100, 50], ⟨78, true, (87919/500000)⟩⟩, ⟨.polynomial 19, [110, 101, 21, 10, 109, 102, 82], ⟨147, true, (197561/1000000)⟩⟩, ⟨.polynomial 20, [110, 18, 21, 11, 24, 102, 83], ⟨479, true, (81471/500000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (81471/500000)⟩, ⟨147, true, (197561/1000000)⟩, ⟨78, true, (87919/500000)⟩, ⟨156, true, (163613/1000000)⟩, ⟨146, true, (171631/1000000)⟩, ⟨257, true, (194263/1000000)⟩, ⟨137, true, (15529/100000)⟩, ⟨369, true, (63851/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨479, true, (81471/500000)⟩, ⟨147, true, (197561/1000000)⟩, ⟨78, true, (87919/500000)⟩, ⟨156, true, (163613/1000000)⟩, ⟨146, true, (171631/1000000)⟩, ⟨257, true, (194263/1000000)⟩, ⟨137, true, (15529/100000)⟩, ⟨369, true, (63851/500000)⟩, ⟨358, true, (101483/1000000)⟩, ⟨578, true, (127331/1000000)⟩, ⟨139, true, (69669/500000)⟩, ⟨457, true, (24693/250000)⟩, ⟨345, true, (62849/500000)⟩, ⟨138, true, (135257/1000000)⟩, ⟨38, true, (52127/500000)⟩, ⟨36, true, (184943/1000000)⟩, ⟨28, true, (13661/125000)⟩, ⟨468, true, (341929/1000000)⟩, ⟨359, true, (362377/1000000)⟩, ⟨356, true, (98069/250000)⟩, ⟨279, true, (90557/250000)⟩, ⟨259, true, (8837/25000)⟩, ⟨234, true, (389811/1000000)⟩, ⟨17, true, (340669/1000000)⟩, ⟨49, true, (186989/500000)⟩, ⟨48, true, (453963/1000000)⟩, ⟨57, false, (275559/500000)⟩, ⟨35, true, (148531/200000)⟩, ⟨37, true, (232377/1000000)⟩, ⟨367, true, (8117/62500)⟩, ⟨237, true, (7249/40000)⟩, ⟨478, true, (131793/1000000)⟩, ⟨27, true, (8341/62500)⟩, ⟨17, false, (589793/1000000)⟩, ⟨167, true, (102643/1000000)⟩, ⟨16, true, (132093/1000000)⟩, ⟨67, true, (105933/1000000)⟩, ⟨57, true, (378681/1000000)⟩, ⟨123, true, (388527/1000000)⟩, ⟨258, true, (240193/500000)⟩, ⟨45, true, (405181/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 31, 35, 36, 37, 38, 39, 40, 41, 42, 44, 49, 50, 59, 60, 62, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 22, [40, 67, 81, 71, 82, 69, 57], ⟨456, true, (109593/500000)⟩⟩, ⟨.polynomial 63, [41, 67, 65, 29, 26, 69, 52], ⟨347, true, (23163/200000)⟩⟩, ⟨.polynomial 64, [87, 19, 41, 84, 18, 1, 53], ⟨246, true, (187141/1000000)⟩⟩, ⟨.polynomial 26, [89, 14, 30, 79, 88, 1, 52], ⟨47, true, (29367/200000)⟩⟩, ⟨.polynomial 29, [26, 64, 81, 70, 42, 35, 48], ⟨278, true, (161001/1000000)⟩⟩, ⟨.polynomial 65, [33, 1, 3], ⟨34, true, (495027/1000000)⟩⟩, ⟨.polynomial 30, [21, 41, 73], ⟨13, true, (102509/250000)⟩⟩, ⟨.polynomial 31, [89, 88, 6], ⟨45, true, (202593/500000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (202593/500000)⟩, ⟨13, true, (102509/250000)⟩, ⟨34, true, (495027/1000000)⟩, ⟨278, true, (161001/1000000)⟩, ⟨47, true, (29367/200000)⟩, ⟨246, true, (187141/1000000)⟩, ⟨347, true, (23163/200000)⟩, ⟨456, true, (109593/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [38, 84, 6], ⟨234, true, (9751/25000)⟩⟩, ⟨.polynomial 35, [39, 14, 77], ⟨235, true, (58561/125000)⟩⟩, ⟨.polynomial 76, [15, 5, 19], ⟨258, true, (96519/200000)⟩⟩, ⟨.polynomial 39, [9, 76, 11], ⟨349, true, (371757/1000000)⟩⟩, ⟨.polynomial 77, [35, 38], ⟨15, true, (157141/1000000)⟩⟩, ⟨.polynomial 68, [4], ⟨123, true, (9751/25000)⟩⟩, ⟨.polynomial 78, [26], ⟨135, false, (437151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 34, 96, 30, 95, 25, 76], ⟨169, true, (24479/250000)⟩⟩]
def state54 : List Endpoint := [⟨169, true, (24479/250000)⟩, ⟨135, false, (437151/500000)⟩, ⟨123, true, (9751/25000)⟩, ⟨15, true, (157141/1000000)⟩, ⟨349, true, (371757/1000000)⟩, ⟨258, true, (96519/200000)⟩, ⟨235, true, (58561/125000)⟩, ⟨234, true, (9751/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 84, 53, 44, 3, 85], ⟨157, true, (266807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 85, 54, 45, 97, 27, 78], ⟨179, true, (113019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [75, 85, 53, 33, 42, 6, 80], ⟨469, true, (5887/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 86, 54, 34, 21, 85, 79], ⟨678, true, (3271/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [76, 19, 101, 102, 14, 47], ⟨36, true, (185013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [77, 20, 102, 103, 107, 12, 11], ⟨236, true, (193531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [78, 21, 103, 104, 80, 34], ⟨356, false, (297831/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [76, 4, 102, 105, 55, 99, 43], ⟨267, true, (66381/500000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (66381/500000)⟩, ⟨356, false, (297831/500000)⟩, ⟨236, true, (193531/1000000)⟩, ⟨36, true, (185013/1000000)⟩, ⟨678, true, (3271/31250)⟩, ⟨469, true, (5887/31250)⟩, ⟨179, true, (113019/1000000)⟩, ⟨157, true, (266807/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [75, 33, 26, 61, 16, 88], ⟨457, true, (49521/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [58, 59, 61, 60, 39, 38, 91], ⟨368, true, (25637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 24, 102, 56, 111, 53, 18], ⟨57, true, (378983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [77, 25, 103, 57, 110, 6, 109], ⟨67, true, (21193/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [78, 26, 104, 58, 103, 47, 27], ⟨567, true, (8491/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [79, 27, 105, 59, 50, 47, 92], ⟨579, true, (176667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 97, 104, 8, 51, 48, 91], ⟨569, true, (83831/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 98, 105, 9, 51, 96, 13], ⟨679, true, (136807/1000000)⟩⟩]
def state56 : List Endpoint := [⟨679, true, (136807/1000000)⟩, ⟨569, true, (83831/500000)⟩, ⟨579, true, (176667/1000000)⟩, ⟨567, true, (8491/50000)⟩, ⟨67, true, (21193/200000)⟩, ⟨57, true, (378983/1000000)⟩, ⟨368, true, (25637/250000)⟩, ⟨457, true, (49521/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨679, true, (136807/1000000)⟩, ⟨569, true, (83831/500000)⟩, ⟨579, true, (176667/1000000)⟩, ⟨567, true, (8491/50000)⟩, ⟨67, true, (21193/200000)⟩, ⟨57, true, (378983/1000000)⟩, ⟨368, true, (25637/250000)⟩, ⟨457, true, (49521/500000)⟩, ⟨267, true, (66381/500000)⟩, ⟨356, false, (297831/500000)⟩, ⟨236, true, (193531/1000000)⟩, ⟨36, true, (185013/1000000)⟩, ⟨678, true, (3271/31250)⟩, ⟨469, true, (5887/31250)⟩, ⟨157, true, (266807/1000000)⟩, ⟨169, true, (24479/250000)⟩, ⟨135, false, (437151/500000)⟩, ⟨123, true, (9751/25000)⟩, ⟨258, true, (96519/200000)⟩, ⟨235, true, (58561/125000)⟩, ⟨45, true, (202593/500000)⟩, ⟨13, true, (102509/250000)⟩, ⟨47, true, (29367/200000)⟩, ⟨246, true, (187141/1000000)⟩, ⟨347, true, (23163/200000)⟩, ⟨479, true, (81471/500000)⟩, ⟨147, true, (197561/1000000)⟩, ⟨78, true, (87919/500000)⟩, ⟨156, true, (163613/1000000)⟩, ⟨146, true, (171631/1000000)⟩, ⟨137, true, (15529/100000)⟩, ⟨369, true, (63851/500000)⟩, ⟨358, true, (101483/1000000)⟩, ⟨578, true, (127331/1000000)⟩, ⟨38, true, (52127/500000)⟩, ⟨468, true, (341929/1000000)⟩, ⟨356, true, (98069/250000)⟩, ⟨35, true, (148531/200000)⟩, ⟨367, true, (8117/62500)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 24, 25, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 46, 49, 51, 59, 61, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 31, 69, 10, 81, 21, 77], ⟨16, true, (33039/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [43, 29, 72, 73, 74, 8, 27], ⟨467, true, (26389/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 27, 64, 26, 66, 31, 17], ⟨167, true, (102703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [19, 17, 33, 68, 57, 52], ⟨17, false, (589787/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 42, 69, 87, 86, 84], ⟨27, true, (133553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 8, 43, 70, 72, 66, 40], ⟨478, true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [46, 63, 39, 20, 25, 23, 81], ⟨237, true, (45431/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 64, 40, 21, 43, 71, 13], ⟨367, true, (65027/500000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (65027/500000)⟩, ⟨237, true, (45431/250000)⟩, ⟨478, true, (16483/125000)⟩, ⟨27, true, (133553/1000000)⟩, ⟨17, false, (589787/1000000)⟩, ⟨167, true, (102703/1000000)⟩, ⟨467, true, (26389/250000)⟩, ⟨16, true, (33039/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [47, 20, 41, 11, 45, 19, 42], ⟨37, true, (116323/500000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (742869/1000000)⟩⟩, ⟨.polynomial 44, [14, 22], ⟨58, true, (717487/1000000)⟩⟩, ⟨.polynomial 45, [2, 33, 35], ⟨34, true, (7739/15625)⟩⟩, ⟨.polynomial 69, [67, 17, 77], ⟨37, false, (12641/31250)⟩⟩, ⟨.polynomial 69, [68, 4, 78], ⟨57, false, (550849/1000000)⟩⟩, ⟨.polynomial 46, [25, 13, 78], ⟨13, true, (410169/1000000)⟩⟩, ⟨.polynomial 48, [37, 42, 9], ⟨48, true, (454537/1000000)⟩⟩]
def state58 : List Endpoint := [⟨48, true, (454537/1000000)⟩, ⟨13, true, (410169/1000000)⟩, ⟨57, false, (550849/1000000)⟩, ⟨37, false, (12641/31250)⟩, ⟨34, true, (7739/15625)⟩, ⟨58, true, (717487/1000000)⟩, ⟨35, true, (742869/1000000)⟩, ⟨37, true, (116323/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 49, [95, 92, 29], ⟨49, true, (23399/62500)⟩⟩, ⟨.polynomial 70, [16, 21, 14], ⟨17, true, (42603/125000)⟩⟩, ⟨.polynomial 50, [11, 91, 42], ⟨234, true, (390539/1000000)⟩⟩, ⟨.polynomial 52, [42, 88, 32], ⟨249, true, (18741/40000)⟩⟩, ⟨.polynomial 54, [92, 89, 21], ⟨259, true, (176831/500000)⟩⟩, ⟨.polynomial 55, [92, 29, 18], ⟨127, true, (65693/200000)⟩⟩, ⟨.polynomial 56, [30, 91, 22], ⟨279, true, (362569/1000000)⟩⟩, ⟨.polynomial 79, [47, 15, 21], ⟨346, true, (14057/40000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (14057/40000)⟩, ⟨279, true, (362569/1000000)⟩, ⟨127, true, (65693/200000)⟩, ⟨259, true, (176831/500000)⟩, ⟨249, true, (18741/40000)⟩, ⟨234, true, (390539/1000000)⟩, ⟨17, true, (42603/125000)⟩, ⟨49, true, (23399/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [89, 16, 27], ⟨356, true, (196437/500000)⟩⟩, ⟨.polynomial 58, [90, 87, 27], ⟨359, true, (362667/1000000)⟩⟩, ⟨.polynomial 59, [24, 20, 38], ⟨468, true, (85523/250000)⟩⟩, ⟨.polynomial 1, [110, 16, 109, 61, 82], ⟨28, true, (54657/500000)⟩⟩, ⟨.polynomial 2, [16, 106, 18, 107, 81], ⟨36, true, (37017/200000)⟩⟩, ⟨.polynomial 3, [108, 18, 13, 107, 82], ⟨68, true, (87599/500000)⟩⟩, ⟨.polynomial 4, [113, 62, 20, 105, 76], ⟨38, true, (26071/250000)⟩⟩, ⟨.polynomial 6, [48, 98, 106, 99, 78], ⟨138, true, (13547/100000)⟩⟩]
def state60 : List Endpoint := [⟨138, true, (13547/100000)⟩, ⟨38, true, (26071/250000)⟩, ⟨68, true, (87599/500000)⟩, ⟨36, true, (37017/200000)⟩, ⟨28, true, (54657/500000)⟩, ⟨468, true, (85523/250000)⟩, ⟨359, true, (362667/1000000)⟩, ⟨356, true, (196437/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [22, 93, 52, 64, 80], ⟨345, true, (25147/200000)⟩⟩, ⟨.polynomial 81, [53, 66, 38, 94, 81], ⟨457, true, (49537/500000)⟩⟩, ⟨.polynomial 8, [19, 92, 111, 100, 83], ⟨139, true, (139379/1000000)⟩⟩, ⟨.polynomial 74, [40, 98, 62, 100, 22], ⟨578, true, (127557/1000000)⟩⟩, ⟨.polynomial 11, [5, 97, 25, 103, 87], ⟨358, true, (20299/200000)⟩⟩, ⟨.polynomial 13, [101, 20, 52, 25, 2, 116, 89], ⟨369, true, (6393/50000)⟩⟩, ⟨.polynomial 15, [95, 19, 101, 112, 6, 111, 81], ⟨137, true, (155423/1000000)⟩⟩, ⟨.polynomial 61, [6, 34, 59, 32, 29, 112, 95], ⟨257, true, (48639/250000)⟩⟩]
def state61 : List Endpoint := [⟨257, true, (48639/250000)⟩, ⟨137, true, (155423/1000000)⟩, ⟨369, true, (6393/50000)⟩, ⟨358, true, (20299/200000)⟩, ⟨578, true, (127557/1000000)⟩, ⟨139, true, (139379/1000000)⟩, ⟨457, true, (49537/500000)⟩, ⟨345, true, (25147/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨257, true, (48639/250000)⟩, ⟨137, true, (155423/1000000)⟩, ⟨369, true, (6393/50000)⟩, ⟨358, true, (20299/200000)⟩, ⟨578, true, (127557/1000000)⟩, ⟨139, true, (139379/1000000)⟩, ⟨457, true, (49537/500000)⟩, ⟨345, true, (25147/200000)⟩, ⟨138, true, (13547/100000)⟩, ⟨38, true, (26071/250000)⟩, ⟨68, true, (87599/500000)⟩, ⟨36, true, (37017/200000)⟩, ⟨28, true, (54657/500000)⟩, ⟨468, true, (85523/250000)⟩, ⟨359, true, (362667/1000000)⟩, ⟨356, true, (196437/500000)⟩, ⟨346, true, (14057/40000)⟩, ⟨279, true, (362569/1000000)⟩, ⟨127, true, (65693/200000)⟩, ⟨259, true, (176831/500000)⟩, ⟨249, true, (18741/40000)⟩, ⟨17, true, (42603/125000)⟩, ⟨49, true, (23399/62500)⟩, ⟨48, true, (454537/1000000)⟩, ⟨57, false, (550849/1000000)⟩, ⟨35, true, (742869/1000000)⟩, ⟨37, true, (116323/500000)⟩, ⟨367, true, (65027/500000)⟩, ⟨237, true, (45431/250000)⟩, ⟨27, true, (133553/1000000)⟩, ⟨17, false, (589787/1000000)⟩, ⟨167, true, (102703/1000000)⟩, ⟨16, true, (33039/250000)⟩, ⟨67, true, (21193/200000)⟩, ⟨57, true, (378983/1000000)⟩, ⟨356, false, (297831/500000)⟩, ⟨678, true, (3271/31250)⟩, ⟨258, true, (96519/200000)⟩, ⟨45, true, (202593/500000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51746973807/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 30, 31, 32, 33, 35, 36, 37, 39, 44, 45, 49, 52, 58, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 80, [68, 69, 64, 20, 16, 70, 44], ⟨146, true, (42959/250000)⟩⟩, ⟨.polynomial 17, [67, 70, 65, 20, 16, 71, 45], ⟨156, true, (163709/1000000)⟩⟩, ⟨.polynomial 62, [35, 5, 38, 27, 12, 67, 37], ⟨78, true, (43987/250000)⟩⟩, ⟨.polynomial 19, [77, 68, 21, 10, 76, 69, 49], ⟨147, true, (39523/200000)⟩⟩, ⟨.polynomial 20, [77, 18, 21, 11, 24, 69, 50], ⟨479, true, (163201/1000000)⟩⟩, ⟨.polynomial 22, [43, 69, 83, 73, 84, 71, 59], ⟨456, true, (219187/1000000)⟩⟩, ⟨.polynomial 63, [44, 69, 67, 32, 29, 71, 54], ⟨347, true, (23181/200000)⟩⟩, ⟨.polynomial 64, [89, 20, 44, 86, 19, 1, 55], ⟨246, true, (93717/500000)⟩⟩]
def state62 : List Endpoint := [⟨246, true, (93717/500000)⟩, ⟨347, true, (23181/200000)⟩, ⟨456, true, (219187/1000000)⟩, ⟨479, true, (163201/1000000)⟩, ⟨147, true, (39523/200000)⟩, ⟨78, true, (43987/250000)⟩, ⟨156, true, (163709/1000000)⟩, ⟨146, true, (42959/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 26, [91, 14, 33, 81, 90, 1, 54], ⟨47, true, (36733/250000)⟩⟩, ⟨.polynomial 65, [35, 0, 2], ⟨34, true, (495483/1000000)⟩⟩, ⟨.polynomial 30, [21, 42, 74], ⟨13, true, (410241/1000000)⟩⟩, ⟨.polynomial 31, [90, 89, 5], ⟨45, true, (405187/1000000)⟩⟩, ⟨.polynomial 34, [40, 85, 5], ⟨234, true, (390629/1000000)⟩⟩, ⟨.polynomial 35, [41, 13, 78], ⟨235, true, (2933/6250)⟩⟩, ⟨.polynomial 39, [7, 76, 9], ⟨349, true, (186053/500000)⟩⟩, ⟨.polynomial 77, [36, 39], ⟨15, true, (78651/500000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (78651/500000)⟩, ⟨349, true, (186053/500000)⟩, ⟨235, true, (2933/6250)⟩, ⟨234, true, (390629/1000000)⟩, ⟨45, true, (405187/1000000)⟩, ⟨13, true, (410241/1000000)⟩, ⟨34, true, (495483/1000000)⟩, ⟨47, true, (36733/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 68, [3], ⟨123, true, (390629/1000000)⟩⟩, ⟨.polynomial 78, [24], ⟨135, false, (174853/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 33, 96, 29, 95, 23, 76], ⟨169, true, (97921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 84, 53, 45, 3, 85], ⟨157, true, (16689/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 85, 54, 46, 97, 25, 78], ⟨179, true, (113053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [75, 85, 53, 32, 43, 6, 80], ⟨469, true, (94269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 86, 54, 33, 19, 85, 79], ⟨678, true, (6543/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [76, 17, 101, 102, 13, 48], ⟨36, true, (185113/1000000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (185113/1000000)⟩, ⟨678, true, (6543/62500)⟩, ⟨469, true, (94269/500000)⟩, ⟨179, true, (113053/1000000)⟩, ⟨157, true, (16689/62500)⟩, ⟨169, true, (97921/1000000)⟩, ⟨135, false, (174853/200000)⟩, ⟨123, true, (390629/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [77, 18, 102, 103, 107, 11, 10], ⟨236, true, (96869/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [78, 19, 103, 104, 80, 32], ⟨356, false, (74457/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [76, 4, 102, 105, 55, 99, 43], ⟨267, true, (13283/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [75, 31, 24, 61, 15, 88], ⟨457, true, (99179/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [58, 59, 61, 60, 37, 36, 91], ⟨368, true, (20519/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 22, 102, 57, 111, 54, 17], ⟨57, true, (379109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [77, 23, 103, 58, 110, 6, 109], ⟨67, true, (105979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [78, 24, 104, 59, 103, 46, 25], ⟨567, true, (17/100)⟩⟩]
def state65 : List Endpoint := [⟨567, true, (17/100)⟩, ⟨67, true, (105979/1000000)⟩, ⟨57, true, (379109/1000000)⟩, ⟨368, true, (20519/200000)⟩, ⟨457, true, (99179/1000000)⟩, ⟨267, true, (13283/100000)⟩, ⟨356, false, (74457/125000)⟩, ⟨236, true, (96869/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [79, 25, 105, 60, 51, 46, 92], ⟨579, true, (7071/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 97, 104, 8, 52, 47, 91], ⟨569, true, (167729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 98, 105, 9, 51, 96, 13], ⟨679, true, (136871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 37, 104, 10, 116, 24, 112], ⟨16, true, (132181/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [78, 34, 107, 108, 109, 8, 32], ⟨467, true, (52789/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [78, 32, 99, 30, 101, 36, 18], ⟨167, true, (12841/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 39, 103, 92, 87], ⟨17, false, (73723/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 66, 104, 122, 121, 119], ⟨27, true, (13361/100000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (13361/100000)⟩, ⟨17, false, (73723/125000)⟩, ⟨167, true, (12841/125000)⟩, ⟨467, true, (52789/500000)⟩, ⟨16, true, (132181/1000000)⟩, ⟨679, true, (136871/1000000)⟩, ⟨569, true, (167729/1000000)⟩, ⟨579, true, (7071/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨27, true, (13361/100000)⟩, ⟨17, false, (73723/125000)⟩, ⟨167, true, (12841/125000)⟩, ⟨467, true, (52789/500000)⟩, ⟨16, true, (132181/1000000)⟩, ⟨679, true, (136871/1000000)⟩, ⟨569, true, (167729/1000000)⟩, ⟨579, true, (7071/40000)⟩, ⟨567, true, (17/100)⟩, ⟨67, true, (105979/1000000)⟩, ⟨57, true, (379109/1000000)⟩, ⟨368, true, (20519/200000)⟩, ⟨267, true, (13283/100000)⟩, ⟨356, false, (74457/125000)⟩, ⟨36, true, (185113/1000000)⟩, ⟨678, true, (6543/62500)⟩, ⟨469, true, (94269/500000)⟩, ⟨157, true, (16689/62500)⟩, ⟨169, true, (97921/1000000)⟩, ⟨123, true, (390629/1000000)⟩, ⟨235, true, (2933/6250)⟩, ⟨45, true, (405187/1000000)⟩, ⟨47, true, (36733/250000)⟩, ⟨246, true, (93717/500000)⟩, ⟨347, true, (23181/200000)⟩, ⟨456, true, (219187/1000000)⟩, ⟨78, true, (43987/250000)⟩, ⟨358, true, (20299/200000)⟩, ⟨578, true, (127557/1000000)⟩, ⟨38, true, (26071/250000)⟩, ⟨468, true, (85523/250000)⟩, ⟨356, true, (196437/500000)⟩, ⟨35, true, (742869/1000000)⟩, ⟨367, true, (65027/500000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (2307915547/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 23, 26, 28, 31, 32, 33, 34, 37, 43, 44, 49, 53, 55, 65, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 33, 59, 61, 55, 30], ⟨478, true, (13189/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [36, 52, 29, 18, 21, 20, 70], ⟨237, true, (45497/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 53, 30, 19, 33, 60, 13], ⟨367, true, (6507/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 18, 31, 11, 35, 17, 32], ⟨37, true, (23277/100000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (742969/1000000)⟩⟩, ⟨.polynomial 44, [14, 20], ⟨58, true, (717517/1000000)⟩⟩, ⟨.polynomial 45, [2, 28, 30], ⟨34, true, (495607/1000000)⟩⟩, ⟨.polynomial 69, [56, 17, 66], ⟨37, false, (202193/500000)⟩⟩]
def state67 : List Endpoint := [⟨37, false, (202193/500000)⟩, ⟨34, true, (495607/1000000)⟩, ⟨58, true, (717517/1000000)⟩, ⟨35, true, (742969/1000000)⟩, ⟨37, true, (23277/100000)⟩, ⟨367, true, (6507/50000)⟩, ⟨237, true, (45497/250000)⟩, ⟨478, true, (13189/100000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 69, [57, 4, 67], ⟨57, false, (22029/40000)⟩⟩, ⟨.polynomial 46, [23, 13, 67], ⟨13, true, (205147/500000)⟩⟩, ⟨.polynomial 48, [32, 36, 9], ⟨48, true, (45477/100000)⟩⟩, ⟨.polynomial 49, [84, 81, 27], ⟨49, true, (187269/500000)⟩⟩, ⟨.polynomial 70, [16, 21, 14], ⟨17, true, (42611/125000)⟩⟩, ⟨.polynomial 50, [11, 80, 37], ⟨234, true, (390893/1000000)⟩⟩, ⟨.polynomial 52, [37, 77, 30], ⟨249, true, (117243/250000)⟩⟩, ⟨.polynomial 54, [81, 78, 21], ⟨259, true, (353729/1000000)⟩⟩]
def state68 : List Endpoint := [⟨259, true, (353729/1000000)⟩, ⟨249, true, (117243/250000)⟩, ⟨234, true, (390893/1000000)⟩, ⟨17, true, (42611/125000)⟩, ⟨49, true, (187269/500000)⟩, ⟨48, true, (45477/100000)⟩, ⟨13, true, (205147/500000)⟩, ⟨57, false, (22029/40000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 55, [81, 28, 18], ⟨127, true, (164279/500000)⟩⟩, ⟨.polynomial 56, [29, 80, 22], ⟨279, true, (362701/1000000)⟩⟩, ⟨.polynomial 79, [42, 15, 21], ⟨346, true, (351623/1000000)⟩⟩, ⟨.polynomial 57, [78, 16, 27], ⟨356, true, (19657/50000)⟩⟩, ⟨.polynomial 58, [79, 76, 27], ⟨359, true, (14511/40000)⟩⟩, ⟨.polynomial 59, [24, 20, 36], ⟨468, true, (85539/250000)⟩⟩, ⟨.polynomial 2, [15, 94, 17, 95, 69], ⟨36, true, (92573/500000)⟩⟩, ⟨.polynomial 3, [96, 17, 12, 95, 70], ⟨68, true, (175237/1000000)⟩⟩]
def state69 : List Endpoint := [⟨68, true, (175237/1000000)⟩, ⟨36, true, (92573/500000)⟩, ⟨468, true, (85539/250000)⟩, ⟨359, true, (14511/40000)⟩, ⟨356, true, (19657/50000)⟩, ⟨346, true, (351623/1000000)⟩, ⟨279, true, (362701/1000000)⟩, ⟨127, true, (164279/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 4, [101, 51, 19, 93, 65], ⟨38, true, (52149/500000)⟩⟩, ⟨.polynomial 6, [44, 86, 94, 87, 67], ⟨138, true, (135553/1000000)⟩⟩, ⟨.polynomial 72, [21, 81, 47, 53, 69], ⟨345, true, (125751/1000000)⟩⟩, ⟨.polynomial 81, [48, 55, 37, 82, 70], ⟨457, true, (12399/125000)⟩⟩, ⟨.polynomial 8, [18, 80, 99, 88, 72], ⟨139, true, (139397/1000000)⟩⟩, ⟨.polynomial 74, [39, 86, 55, 88, 21], ⟨578, true, (127651/1000000)⟩⟩, ⟨.polynomial 11, [5, 85, 24, 91, 75], ⟨358, true, (203/2000)⟩⟩, ⟨.polynomial 13, [89, 19, 49, 24, 2, 104, 77], ⟨369, true, (5117/40000)⟩⟩]
def state70 : List Endpoint := [⟨369, true, (5117/40000)⟩, ⟨358, true, (203/2000)⟩, ⟨578, true, (127651/1000000)⟩, ⟨139, true, (139397/1000000)⟩, ⟨457, true, (12399/125000)⟩, ⟨345, true, (125751/1000000)⟩, ⟨138, true, (135553/1000000)⟩, ⟨38, true, (52149/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 15, [83, 18, 89, 100, 6, 99, 70], ⟨137, true, (31097/200000)⟩⟩, ⟨.polynomial 61, [6, 33, 54, 31, 28, 100, 83], ⟨257, true, (194709/1000000)⟩⟩, ⟨.polynomial 80, [96, 97, 92, 19, 15, 98, 73], ⟨146, true, (42979/250000)⟩⟩, ⟨.polynomial 17, [95, 98, 93, 19, 15, 99, 74], ⟨156, true, (131/800)⟩⟩, ⟨.polynomial 62, [45, 5, 51, 31, 12, 95, 49], ⟨78, true, (175997/1000000)⟩⟩, ⟨.polynomial 19, [105, 96, 20, 10, 104, 97, 78], ⟨147, true, (197637/1000000)⟩⟩, ⟨.polynomial 20, [105, 17, 20, 11, 23, 97, 79], ⟨479, true, (163299/1000000)⟩⟩, ⟨.polynomial 63, [60, 96, 94, 35, 28, 98, 82], ⟨347, true, (115943/1000000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (115943/1000000)⟩, ⟨479, true, (163299/1000000)⟩, ⟨147, true, (197637/1000000)⟩, ⟨78, true, (175997/1000000)⟩, ⟨156, true, (131/800)⟩, ⟨146, true, (42979/250000)⟩, ⟨257, true, (194709/1000000)⟩, ⟨137, true, (31097/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨347, true, (115943/1000000)⟩, ⟨479, true, (163299/1000000)⟩, ⟨147, true, (197637/1000000)⟩, ⟨78, true, (175997/1000000)⟩, ⟨156, true, (131/800)⟩, ⟨146, true, (42979/250000)⟩, ⟨257, true, (194709/1000000)⟩, ⟨137, true, (31097/200000)⟩, ⟨369, true, (5117/40000)⟩, ⟨358, true, (203/2000)⟩, ⟨578, true, (127651/1000000)⟩, ⟨139, true, (139397/1000000)⟩, ⟨457, true, (12399/125000)⟩, ⟨345, true, (125751/1000000)⟩, ⟨138, true, (135553/1000000)⟩, ⟨38, true, (52149/500000)⟩, ⟨36, true, (92573/500000)⟩, ⟨468, true, (85539/250000)⟩, ⟨359, true, (14511/40000)⟩, ⟨356, true, (19657/50000)⟩, ⟨259, true, (353729/1000000)⟩, ⟨17, true, (42611/125000)⟩, ⟨49, true, (187269/500000)⟩, ⟨57, false, (22029/40000)⟩, ⟨35, true, (742969/1000000)⟩, ⟨37, true, (23277/100000)⟩, ⟨367, true, (6507/50000)⟩, ⟨237, true, (45497/250000)⟩, ⟨17, false, (73723/125000)⟩, ⟨167, true, (12841/125000)⟩, ⟨16, true, (132181/1000000)⟩, ⟨67, true, (105979/1000000)⟩, ⟨57, true, (379109/1000000)⟩, ⟨45, true, (405187/1000000)⟩, ⟨456, true, (219187/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨349, false, (10234637461/12600200000)⟩, ⟨125, false, (25804045369/31500500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 27, 28, 31, 35, 36, 37, 38, 41, 42, 44, 49, 50, 61, 65, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 26, [75, 12, 24, 66, 74, 0, 41], ⟨47, true, (146973/1000000)⟩⟩, ⟨.polynomial 65, [26, 0, 1], ⟨34, true, (247843/500000)⟩⟩, ⟨.polynomial 30, [18, 32, 60], ⟨13, true, (410327/1000000)⟩⟩, ⟨.polynomial 34, [30, 69, 3], ⟨234, true, (390931/1000000)⟩⟩, ⟨.polynomial 35, [31, 10, 63], ⟨235, true, (469697/1000000)⟩⟩, ⟨.polynomial 39, [5, 61, 6], ⟨349, true, (186121/500000)⟩⟩, ⟨.polynomial 77, [27, 29], ⟨15, true, (157373/1000000)⟩⟩, ⟨.polynomial 68, [3], ⟨123, true, (390931/1000000)⟩⟩]
def state72 : List Endpoint := [⟨123, true, (390931/1000000)⟩, ⟨15, true, (157373/1000000)⟩, ⟨349, true, (186121/500000)⟩, ⟨235, true, (469697/1000000)⟩, ⟨234, true, (390931/1000000)⟩, ⟨13, true, (410327/1000000)⟩, ⟨34, true, (247843/500000)⟩, ⟨47, true, (146973/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 78, [21], ⟨135, false, (874249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 28, 79, 25, 78, 20, 61], ⟨169, true, (48961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [59, 69, 42, 35, 3, 70], ⟨157, true, (53423/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [59, 69, 41, 27, 33, 5, 64], ⟨469, true, (188597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 70, 42, 28, 15, 69, 63], ⟨678, true, (20939/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 47, 83, 84, 11, 37], ⟨36, true, (92579/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [61, 48, 84, 85, 89, 10, 9], ⟨236, true, (38769/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [62, 49, 85, 86, 64, 28], ⟨356, false, (297827/500000)⟩⟩]
def state73 : List Endpoint := [⟨356, false, (297827/500000)⟩, ⟨236, true, (38769/200000)⟩, ⟨36, true, (92579/500000)⟩, ⟨678, true, (20939/200000)⟩, ⟨469, true, (188597/1000000)⟩, ⟨157, true, (53423/200000)⟩, ⟨169, true, (48961/500000)⟩, ⟨135, false, (874249/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [59, 26, 19, 48, 49, 71], ⟨457, true, (19847/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [45, 46, 48, 47, 32, 31, 74], ⟨368, true, (51307/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 18, 84, 45, 92, 42, 51], ⟨57, true, (379173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [61, 19, 85, 46, 91, 5, 90], ⟨67, true, (52993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [62, 20, 86, 47, 85, 39, 54], ⟨567, true, (21261/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [63, 21, 87, 48, 41, 39, 75], ⟨579, true, (176817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 80, 86, 7, 42, 40, 74], ⟨569, true, (83877/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 31, 86, 8, 96, 20, 92], ⟨16, true, (4131/31250)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (4131/31250)⟩, ⟨569, true, (83877/500000)⟩, ⟨579, true, (176817/1000000)⟩, ⟨567, true, (21261/125000)⟩, ⟨67, true, (52993/500000)⟩, ⟨57, true, (379173/1000000)⟩, ⟨368, true, (51307/500000)⟩, ⟨457, true, (19847/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [62, 28, 88, 89, 90, 7, 26], ⟨467, true, (105587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 26, 81, 25, 83, 30, 15], ⟨167, true, (51369/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [17, 15, 33, 85, 74, 70], ⟨17, false, (294891/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [11, 6, 53, 86, 102, 101, 99], ⟨27, true, (133637/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 7, 54, 87, 89, 83, 45], ⟨478, true, (1319/10000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [65, 80, 39, 18, 24, 21, 96], ⟨237, true, (45529/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 81, 40, 19, 49, 88, 12], ⟨367, true, (130177/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [66, 18, 41, 10, 55, 17, 46], ⟨37, true, (116413/500000)⟩⟩]
def state75 : List Endpoint := [⟨37, true, (116413/500000)⟩, ⟨367, true, (130177/1000000)⟩, ⟨237, true, (45529/250000)⟩, ⟨478, true, (1319/10000)⟩, ⟨27, true, (133637/1000000)⟩, ⟨17, false, (294891/500000)⟩, ⟨167, true, (51369/500000)⟩, ⟨467, true, (105587/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨37, true, (116413/500000)⟩, ⟨367, true, (130177/1000000)⟩, ⟨237, true, (45529/250000)⟩, ⟨478, true, (1319/10000)⟩, ⟨27, true, (133637/1000000)⟩, ⟨17, false, (294891/500000)⟩, ⟨167, true, (51369/500000)⟩, ⟨467, true, (105587/1000000)⟩, ⟨16, true, (4131/31250)⟩, ⟨569, true, (83877/500000)⟩, ⟨579, true, (176817/1000000)⟩, ⟨567, true, (21261/125000)⟩, ⟨67, true, (52993/500000)⟩, ⟨57, true, (379173/1000000)⟩, ⟨356, false, (297827/500000)⟩, ⟨36, true, (92579/500000)⟩, ⟨678, true, (20939/200000)⟩, ⟨469, true, (188597/1000000)⟩, ⟨169, true, (48961/500000)⟩, ⟨123, true, (390931/1000000)⟩, ⟨47, true, (146973/1000000)⟩, ⟨347, true, (115943/1000000)⟩, ⟨78, true, (175997/1000000)⟩, ⟨358, true, (203/2000)⟩, ⟨578, true, (127651/1000000)⟩, ⟨45, true, (405187/1000000)⟩, ⟨456, true, (219187/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (71704489/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 22, 24, 31, 32, 35, 41, 42, 65, 66, 67, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 43, [12, 1], ⟨35, true, (743013/1000000)⟩⟩, ⟨.polynomial 44, [13, 17], ⟨58, true, (717531/1000000)⟩⟩, ⟨.polynomial 45, [2, 22, 23], ⟨34, true, (247871/500000)⟩⟩, ⟨.polynomial 69, [41, 16, 50], ⟨37, false, (202161/500000)⟩⟩, ⟨.polynomial 69, [42, 4, 51], ⟨57, false, (550669/1000000)⟩⟩, ⟨.polynomial 46, [20, 13, 51], ⟨13, true, (8207/20000)⟩⟩, ⟨.polynomial 48, [26, 28, 9], ⟨48, true, (45487/100000)⟩⟩, ⟨.polynomial 49, [65, 62, 24], ⟨49, true, (374597/1000000)⟩⟩]
def state76 : List Endpoint := [⟨49, true, (374597/1000000)⟩, ⟨48, true, (45487/100000)⟩, ⟨13, true, (8207/20000)⟩, ⟨57, false, (550669/1000000)⟩, ⟨37, false, (202161/500000)⟩, ⟨34, true, (247871/500000)⟩, ⟨58, true, (717531/1000000)⟩, ⟨35, true, (743013/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 70, [16, 20, 14], ⟨17, true, (85229/250000)⟩⟩, ⟨.polynomial 54, [61, 60, 18], ⟨259, true, (176877/500000)⟩⟩, ⟨.polynomial 57, [57, 11, 21], ⟨356, true, (78653/200000)⟩⟩, ⟨.polynomial 58, [58, 55, 21], ⟨359, true, (362817/1000000)⟩⟩, ⟨.polynomial 59, [19, 15, 28], ⟨468, true, (171091/500000)⟩⟩, ⟨.polynomial 2, [10, 70, 12, 71, 49], ⟨36, true, (185173/1000000)⟩⟩, ⟨.polynomial 3, [72, 12, 7, 71, 50], ⟨68, true, (87627/500000)⟩⟩, ⟨.polynomial 4, [77, 38, 14, 69, 45], ⟨38, true, (6519/62500)⟩⟩]
def state77 : List Endpoint := [⟨38, true, (6519/62500)⟩, ⟨68, true, (87627/500000)⟩, ⟨36, true, (185173/1000000)⟩, ⟨468, true, (171091/500000)⟩, ⟨359, true, (362817/1000000)⟩, ⟨356, true, (78653/200000)⟩, ⟨259, true, (176877/500000)⟩, ⟨17, true, (85229/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 6, [35, 65, 70, 66, 47], ⟨138, true, (33899/250000)⟩⟩, ⟨.polynomial 72, [16, 60, 42, 40, 49], ⟨345, true, (62879/500000)⟩⟩, ⟨.polynomial 81, [43, 42, 31, 61, 50], ⟨457, true, (49621/500000)⟩⟩, ⟨.polynomial 8, [13, 60, 75, 67, 52], ⟨139, true, (27881/200000)⟩⟩, ⟨.polynomial 74, [33, 65, 42, 67, 16], ⟨578, true, (127697/1000000)⟩⟩, ⟨.polynomial 11, [5, 64, 19, 70, 55], ⟨358, true, (101503/1000000)⟩⟩, ⟨.polynomial 13, [68, 14, 40, 19, 2, 80, 57], ⟨369, true, (127951/1000000)⟩⟩, ⟨.polynomial 61, [5, 27, 48, 25, 22, 76, 62], ⟨257, true, (194783/1000000)⟩⟩]
def state78 : List Endpoint := [⟨257, true, (194783/1000000)⟩, ⟨369, true, (127951/1000000)⟩, ⟨358, true, (101503/1000000)⟩, ⟨578, true, (127697/1000000)⟩, ⟨139, true, (27881/200000)⟩, ⟨457, true, (49621/500000)⟩, ⟨345, true, (62879/500000)⟩, ⟨138, true, (33899/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 62, [36, 2, 40, 23, 9, 71, 38], ⟨78, true, (88009/500000)⟩⟩, ⟨.polynomial 63, [50, 70, 68, 25, 18, 72, 57], ⟨347, true, (115959/1000000)⟩⟩, ⟨.polynomial 26, [88, 7, 25, 79, 87, 0, 56], ⟨47, true, (14699/100000)⟩⟩, ⟨.polynomial 65, [27, 0, 1], ⟨34, true, (19831/40000)⟩⟩, ⟨.polynomial 30, [14, 36, 74], ⟨13, true, (82073/200000)⟩⟩, ⟨.polynomial 34, [31, 82, 3], ⟨234, true, (15643/40000)⟩⟩, ⟨.polynomial 35, [32, 6, 77], ⟨235, true, (469899/1000000)⟩⟩, ⟨.polynomial 77, [22, 26], ⟨15, true, (39351/250000)⟩⟩]
def state79 : List Endpoint := [⟨15, true, (39351/250000)⟩, ⟨235, true, (469899/1000000)⟩, ⟨234, true, (15643/40000)⟩, ⟨13, true, (82073/200000)⟩, ⟨34, true, (19831/40000)⟩, ⟨47, true, (14699/100000)⟩, ⟨347, true, (115959/1000000)⟩, ⟨78, true, (88009/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨15, true, (39351/250000)⟩, ⟨235, true, (469899/1000000)⟩, ⟨234, true, (15643/40000)⟩, ⟨13, true, (82073/200000)⟩, ⟨34, true, (19831/40000)⟩, ⟨47, true, (14699/100000)⟩, ⟨347, true, (115959/1000000)⟩, ⟨78, true, (88009/500000)⟩, ⟨369, true, (127951/1000000)⟩, ⟨358, true, (101503/1000000)⟩, ⟨578, true, (127697/1000000)⟩, ⟨345, true, (62879/500000)⟩, ⟨138, true, (33899/250000)⟩, ⟨38, true, (6519/62500)⟩, ⟨36, true, (185173/1000000)⟩, ⟨468, true, (171091/500000)⟩, ⟨359, true, (362817/1000000)⟩, ⟨356, true, (78653/200000)⟩, ⟨259, true, (176877/500000)⟩, ⟨35, true, (743013/1000000)⟩, ⟨37, true, (116413/500000)⟩, ⟨367, true, (130177/1000000)⟩, ⟨237, true, (45529/250000)⟩, ⟨17, false, (294891/500000)⟩, ⟨167, true, (51369/500000)⟩, ⟨16, true, (4131/31250)⟩, ⟨67, true, (52993/500000)⟩, ⟨57, true, (379173/1000000)⟩, ⟨45, true, (405187/1000000)⟩, ⟨456, true, (219187/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨158, false, (25826314591/31500500000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (29063821/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 31, 32, 33, 34, 37, 38, 40, 44, 45, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 68, [2], ⟨123, true, (15643/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [40, 49, 28, 21, 1, 50], ⟨157, true, (6679/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [40, 49, 27, 16, 9, 48, 43], ⟨678, true, (52349/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [40, 32, 59, 60, 7, 22], ⟨36, true, (92589/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [41, 33, 60, 61, 65, 6, 5], ⟨236, true, (193897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [42, 34, 61, 62, 44, 16], ⟨356, false, (595653/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [29, 30, 32, 31, 19, 18, 52], ⟨368, true, (102623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [41, 13, 60, 29, 67, 26, 35], ⟨57, true, (94801/250000)⟩⟩]
def state80 : List Endpoint := [⟨57, true, (94801/250000)⟩, ⟨368, true, (102623/1000000)⟩, ⟨356, false, (595653/1000000)⟩, ⟨236, true, (193897/1000000)⟩, ⟨36, true, (92589/500000)⟩, ⟨678, true, (52349/500000)⟩, ⟨157, true, (6679/25000)⟩, ⟨123, true, (15643/40000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [42, 14, 61, 30, 66, 4, 65], ⟨67, true, (26497/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [43, 15, 62, 31, 61, 26, 38], ⟨567, true, (17013/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [44, 16, 63, 32, 28, 26, 53], ⟨579, true, (88417/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 19, 62, 6, 70, 14, 66], ⟨16, true, (132197/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [6, 2, 33, 60, 73, 72, 70], ⟨27, true, (133649/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 3, 34, 61, 63, 57, 28], ⟨478, true, (26381/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 55, 24, 12, 15, 13, 68], ⟨237, true, (91089/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 56, 25, 13, 32, 62, 8], ⟨367, true, (26039/200000)⟩⟩]
def state81 : List Endpoint := [⟨367, true, (26039/200000)⟩, ⟨237, true, (91089/500000)⟩, ⟨478, true, (26381/200000)⟩, ⟨27, true, (133649/1000000)⟩, ⟨16, true, (132197/1000000)⟩, ⟨579, true, (88417/500000)⟩, ⟨567, true, (17013/100000)⟩, ⟨67, true, (26497/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨367, true, (26039/200000)⟩, ⟨237, true, (91089/500000)⟩, ⟨478, true, (26381/200000)⟩, ⟨27, true, (133649/1000000)⟩, ⟨16, true, (132197/1000000)⟩, ⟨579, true, (88417/500000)⟩, ⟨567, true, (17013/100000)⟩, ⟨67, true, (26497/250000)⟩, ⟨57, true, (94801/250000)⟩, ⟨356, false, (595653/1000000)⟩, ⟨36, true, (92589/500000)⟩, ⟨678, true, (52349/500000)⟩, ⟨47, true, (14699/100000)⟩, ⟨347, true, (115959/1000000)⟩, ⟨78, true, (88009/500000)⟩, ⟨358, true, (101503/1000000)⟩, ⟨578, true, (127697/1000000)⟩, ⟨38, true, (6519/62500)⟩, ⟨35, true, (743013/1000000)⟩, ⟨45, true, (405187/1000000)⟩, ⟨568, false, (12011/20000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (156157600156141/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25826314591/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 21, 22, 23, 25, 26, 29, 35, 44, 46, 49, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 66, 69, 70, 72, 73, 76, 77] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [20, 11, 16, 6, 18, 10, 17], ⟨37, true, (232851/1000000)⟩⟩, ⟨.polynomial 43, [8, 1], ⟨35, true, (743033/1000000)⟩⟩, ⟨.polynomial 44, [9, 13], ⟨58, true, (22423/31250)⟩⟩, ⟨.polynomial 45, [2, 15, 16], ⟨34, true, (2479/5000)⟩⟩, ⟨.polynomial 48, [16, 18, 6], ⟨48, true, (454913/1000000)⟩⟩, ⟨.polynomial 58, [38, 35, 10], ⟨359, true, (181417/500000)⟩⟩, ⟨.polynomial 2, [2, 43, 4, 44, 30], ⟨36, true, (37037/200000)⟩⟩, ⟨.polynomial 3, [45, 4, 2, 44, 31], ⟨68, true, (175261/1000000)⟩⟩]
def state82 : List Endpoint := [⟨68, true, (175261/1000000)⟩, ⟨36, true, (37037/200000)⟩, ⟨359, true, (181417/500000)⟩, ⟨48, true, (454913/1000000)⟩, ⟨34, true, (2479/5000)⟩, ⟨58, true, (22423/31250)⟩, ⟨35, true, (743033/1000000)⟩, ⟨37, true, (232851/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 4, [48, 23, 6, 44, 29], ⟨38, true, (52153/500000)⟩⟩, ⟨.polynomial 72, [7, 38, 28, 24, 31], ⟨345, true, (62881/500000)⟩⟩, ⟨.polynomial 81, [29, 26, 18, 39, 32], ⟨457, true, (99267/1000000)⟩⟩, ⟨.polynomial 11, [2, 40, 8, 45, 34], ⟨358, true, (1586/15625)⟩⟩, ⟨.polynomial 61, [2, 15, 31, 13, 10, 47, 38], ⟨257, true, (97409/500000)⟩⟩, ⟨.polynomial 62, [20, 1, 24, 11, 5, 46, 22], ⟨78, true, (176027/1000000)⟩⟩, ⟨.polynomial 63, [33, 45, 43, 13, 9, 47, 36], ⟨347, true, (115967/1000000)⟩⟩, ⟨.polynomial 26, [55, 4, 13, 50, 54, 0, 36], ⟨47, true, (146999/1000000)⟩⟩]
def state83 : List Endpoint := [⟨47, true, (146999/1000000)⟩, ⟨347, true, (115967/1000000)⟩, ⟨78, true, (176027/1000000)⟩, ⟨257, true, (97409/500000)⟩, ⟨358, true, (1586/15625)⟩, ⟨457, true, (99267/1000000)⟩, ⟨345, true, (62881/500000)⟩, ⟨38, true, (52153/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨47, true, (146999/1000000)⟩, ⟨78, true, (176027/1000000)⟩, ⟨257, true, (97409/500000)⟩, ⟨36, true, (37037/200000)⟩, ⟨359, true, (181417/500000)⟩, ⟨58, true, (22423/31250)⟩, ⟨35, true, (743033/1000000)⟩, ⟨237, true, (91089/500000)⟩, ⟨478, true, (26381/200000)⟩, ⟨16, true, (132197/1000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 2, 3, 9, 10, 13, 14, 17, 18, 20, 41, 43, 44, 47, 48, 49, 50, 51, 54] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 30, [3, 9, 14], ⟨13, true, (205191/500000)⟩⟩, ⟨.polynomial 32, [1, 2, 9], ⟨48, true, (454931/1000000)⟩⟩, ⟨.polynomial 35, [9, 4, 17], ⟨235, true, (117499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [13, 17, 12, 6, 4, 16, 14], ⟨678, true, (104699/1000000)⟩⟩]
def state84 : List Endpoint := [⟨678, true, (104699/1000000)⟩, ⟨235, true, (117499/250000)⟩, ⟨48, true, (454931/1000000)⟩, ⟨13, true, (205191/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-743033/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-205191/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-454931/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-22423/31250),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-117499/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-181417/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-104699/1000000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (743033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((743033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (205191/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((205191/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (454931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((454931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (22423/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((22423/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (117499/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((117499/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (181417/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((181417/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (104699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((104699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(204143/500000)), ((31/251),(406499/1000000)), ((10171/15625),(220/251)), ((144609/250000),(220/251)), ((144609/250000),(220/251)), ((295857/500000),(220/251)), ((43301/200000),(45539/100000)), ((63/200),(110777/200000)), ((538037/1000000),(156699/200000)), ((308427/1000000),(110777/200000)), ((806233/1000000),1), ((31/251),(398313/1000000)), ((31/251),(513661/1000000)), ((755349/1000000),1)]

def box0 : Box := [((31/251),(204143/500000)), ((31/251),(406499/1000000)), ((64717/100000),(220/251)), ((144609/250000),(220/251)), ((569853/1000000),(220/251)), ((295857/500000),(220/251)), ((43301/200000),(14289/31250)), ((156571/500000),(110777/200000)), ((536489/1000000),(156699/200000)), ((306879/1000000),(110777/200000)), ((802991/1000000),1), ((31/251),(100613/250000)), ((31/251),(513661/1000000)), ((149397/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(64717/100000)⟩, ⟨1,0,false,(204143/500000)⟩, ⟨1,5,true,(295857/500000)⟩, ⟨2,3,true,(144609/250000)⟩, ⟨3,11,false,(100613/250000)⟩, ⟨4,1,false,(406499/1000000)⟩, ⟨5,10,true,(802991/1000000)⟩, ⟨6,12,false,(513661/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(204143/500000)), ((31/251),(406499/1000000)), ((10171/15625),(220/251)), ((144609/250000),(220/251)), ((144609/250000),(220/251)), ((295857/500000),(220/251)), ((43301/200000),(14289/31250)), ((63/200),(110777/200000)), ((537939/1000000),(156699/200000)), ((308329/1000000),(110777/200000)), ((806233/1000000),1), ((31/251),(398313/1000000)), ((31/251),(513661/1000000)), ((755349/1000000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(755349/1000000)⟩, ⟨8,9,true,(308329/1000000)⟩, ⟨9,7,true,(63/200)⟩, ⟨10,8,true,(537939/1000000)⟩, ⟨11,4,true,(144609/250000)⟩, ⟨0,2,true,(10171/15625)⟩, ⟨3,11,false,(398313/1000000)⟩, ⟨5,10,true,(806233/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨12,6,false,(45539/100000)⟩, ⟨8,9,true,(308427/1000000)⟩, ⟨10,8,true,(538037/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,7,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-16584468310041/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-37155459/393756250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1057610411137/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3498256481/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((4661679/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-40641628641/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2079918812043/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3282500207361/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-5000209049/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-7769645321/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-777859411137/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-25121328927/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-175658837257/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3921088335519/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2272877252164999/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (417745789/630010000)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (120777315013/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (269913249/2520040000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (126037571/393756250)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨245, true, (11438031281/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (411443852889/980468750000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (2830202629/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (417745789/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((417745789/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25788436683/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25788436683/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (798687574/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((798687574/984390625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51562968719/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51562968719/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (12920047371/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((12920047371/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (9621867266869/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((9621867266869/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25788436683/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25788436683/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (120777315013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-120777315013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (269913249/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-269913249/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (9214699/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-9214699/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (72799527/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-72799527/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (126037571/393756250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-126037571/393756250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (293158253139/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-293158253139/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11438031281/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11438031281/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (411443852889/980468750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-411443852889/980468750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (2830202629/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2830202629/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (-1,[57, 458]), (1,[58, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C68.terms (by simpa [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    signed_clause hs C76.terms (by
      have h := p.upper_area.2
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 72, 33], ⟨45, true, (146553/500000)⟩⟩, ⟨.polynomial 1, [86, 71, 84, 77, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [81, 74, 80, 77, 20], ⟨36, true, (84429/500000)⟩⟩, ⟨.polynomial 3, [78, 73, 77, 75, 21], ⟨68, true, (147533/1000000)⟩⟩, ⟨.polynomial 4, [89, 43, 82, 63, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [83, 48, 0, 51, 26], ⟨358, true, (93501/1000000)⟩⟩, ⟨.polynomial 6, [66, 49, 65, 51, 18], ⟨138, true, (121053/1000000)⟩⟩, ⟨.polynomial 7, [78, 1, 77, 47, 27], ⟨578, true, (103399/1000000)⟩⟩]
def state0 : List Endpoint := [⟨578, true, (103399/1000000)⟩, ⟨138, true, (121053/1000000)⟩, ⟨358, true, (93501/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (147533/1000000)⟩, ⟨36, true, (84429/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨45, true, (146553/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 34, 74, 50, 22], ⟨139, true, (30521/250000)⟩⟩, ⟨.polynomial 9, [66, 46, 61, 54, 19], ⟨146, true, (164357/1000000)⟩⟩, ⟨.polynomial 10, [5, 41, 80, 53, 26], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 11, [71, 86, 48, 95, 63, 90, 28], ⟨236, true, (108481/1000000)⟩⟩, ⟨.polynomial 12, [49, 85, 36, 91, 3, 87, 29], ⟨369, true, (20273/200000)⟩⟩, ⟨.polynomial 13, [40, 72, 36, 74, 5, 73, 14], ⟨237, true, (23593/250000)⟩⟩, ⟨.polynomial 14, [54, 69, 48, 72, 52, 70, 26], ⟨579, true, (110001/1000000)⟩⟩, ⟨.polynomial 15, [38, 77, 50, 72, 8, 71, 23], ⟨137, true, (13899/100000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (13899/100000)⟩, ⟨579, true, (110001/1000000)⟩, ⟨237, true, (23593/250000)⟩, ⟨369, true, (20273/200000)⟩, ⟨236, true, (108481/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (164357/1000000)⟩, ⟨139, true, (30521/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 64, 47, 96, 86, 72, 32], ⟨257, true, (133401/1000000)⟩⟩, ⟨.polynomial 17, [59, 66, 54, 70, 58, 67, 26], ⟨156, true, (17683/125000)⟩⟩, ⟨.polynomial 18, [86, 7, 41, 96, 85, 58, 22], ⟨78, true, (26869/200000)⟩⟩, ⟨.polynomial 19, [76, 59, 70, 65, 75, 61, 30], ⟨147, true, (47681/250000)⟩⟩, ⟨.polynomial 20, [76, 58, 67, 66, 75, 60, 31], ⟨479, true, (59877/500000)⟩⟩, ⟨.polynomial 21, [105, 58, 96, 81, 102, 66, 40], ⟨246, true, (73187/500000)⟩⟩, ⟨.polynomial 22, [21, 59, 94, 67, 97, 64, 41], ⟨456, true, (205811/1000000)⟩⟩, ⟨.polynomial 23, [95, 7, 88, 65, 94, 60, 42], ⟨567, true, (141669/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (141669/1000000)⟩, ⟨456, true, (205811/1000000)⟩, ⟨246, true, (73187/500000)⟩, ⟨479, true, (59877/500000)⟩, ⟨147, true, (47681/250000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (17683/125000)⟩, ⟨257, true, (133401/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [2, 15, 73, 69, 79, 61, 34], ⟨469, true, (153919/1000000)⟩⟩, ⟨.polynomial 25, [79, 16, 74, 67, 78, 62, 35], ⟨569, true, (139287/1000000)⟩⟩, ⟨.polynomial 26, [111, 58, 104, 82, 109, 70, 37], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 27, [105, 49, 16, 92, 22, 3, 40], ⟨367, true, (19943/200000)⟩⟩, ⟨.polynomial 28, [106, 50, 68, 24, 99, 64, 28], ⟨37, true, (3929/25000)⟩⟩, ⟨.polynomial 29, [91, 52, 86, 64, 89, 57, 35], ⟨278, true, (121417/1000000)⟩⟩, ⟨.polynomial 30, [27, 99, 67], ⟨13, true, (177429/500000)⟩⟩, ⟨.polynomial 31, [106, 103, 8], ⟨45, true, (391811/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (391811/1000000)⟩, ⟨13, true, (177429/500000)⟩, ⟨278, true, (121417/1000000)⟩, ⟨37, true, (3929/25000)⟩, ⟨367, true, (19943/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨569, true, (139287/1000000)⟩, ⟨469, true, (153919/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 13, 60], ⟨48, true, (89751/250000)⟩⟩, ⟨.polynomial 33, [105, 98, 9], ⟨57, true, (327669/1000000)⟩⟩, ⟨.polynomial 34, [20, 90, 78], ⟨234, true, (70093/250000)⟩⟩, ⟨.polynomial 35, [21, 18, 75], ⟨235, true, (320773/1000000)⟩⟩, ⟨.polynomial 36, [24, 88, 73], ⟨123, true, (294481/1000000)⟩⟩, ⟨.polynomial 37, [15, 86, 12], ⟨249, true, (393293/1000000)⟩⟩, ⟨.polynomial 38, [92, 87, 12], ⟨259, true, (325287/1000000)⟩⟩, ⟨.polynomial 39, [83, 73, 18], ⟨349, true, (152877/500000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (152877/500000)⟩, ⟨259, true, (325287/1000000)⟩, ⟨249, true, (393293/1000000)⟩, ⟨123, true, (294481/1000000)⟩, ⟨235, true, (320773/1000000)⟩, ⟨234, true, (70093/250000)⟩, ⟨57, true, (327669/1000000)⟩, ⟨48, true, (89751/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨349, true, (152877/500000)⟩, ⟨259, true, (325287/1000000)⟩, ⟨249, true, (393293/1000000)⟩, ⟨123, true, (294481/1000000)⟩, ⟨235, true, (320773/1000000)⟩, ⟨234, true, (70093/250000)⟩, ⟨57, true, (327669/1000000)⟩, ⟨48, true, (89751/250000)⟩, ⟨45, true, (391811/1000000)⟩, ⟨13, true, (177429/500000)⟩, ⟨278, true, (121417/1000000)⟩, ⟨37, true, (3929/25000)⟩, ⟨367, true, (19943/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨567, true, (141669/1000000)⟩, ⟨456, true, (205811/1000000)⟩, ⟨246, true, (73187/500000)⟩, ⟨479, true, (59877/500000)⟩, ⟨147, true, (47681/250000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (17683/125000)⟩, ⟨257, true, (133401/1000000)⟩, ⟨137, true, (13899/100000)⟩, ⟨579, true, (110001/1000000)⟩, ⟨369, true, (20273/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (164357/1000000)⟩, ⟨139, true, (30521/250000)⟩, ⟨138, true, (121053/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (84429/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (120777315013/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 33, 35, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 80, 82, 83, 84, 85, 86, 89, 90, 91, 92, 94, 96, 97, 99, 103, 104, 105, 106, 109, 110, 112, 115, 118, 120, 121, 122, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [65, 12, 14], ⟨356, true, (20899/62500)⟩⟩, ⟨.polynomial 41, [66, 63, 24], ⟨359, true, (296001/1000000)⟩⟩, ⟨.polynomial 42, [20, 59, 55], ⟨148, true, (94181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 2, 88, 33, 85, 30, 58], ⟨169, true, (19217/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, false⟩, [55, 69, 10, 15, 54, 49], ⟨17, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [56, 70, 11, 16, 89, 30], ⟨578, true, (110167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 71, 12, 17, 88, 33, 61], ⟨179, true, (1623/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 71, 90, 37, 26, 70, 60], ⟨678, true, (3953/40000)⟩⟩]
def state5 : List Endpoint := [⟨678, true, (3953/40000)⟩, ⟨179, true, (1623/15625)⟩, ⟨578, true, (110167/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (19217/200000)⟩, ⟨148, true, (94181/250000)⟩, ⟨359, true, (296001/1000000)⟩, ⟨356, true, (20899/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 72, 91, 38, 87, 70, 1], ⟨679, true, (121991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 24, 94, 95, 16, 93], ⟨68, true, (9979/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 25, 95, 96, 102, 15, 14], ⟨236, true, (155947/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [60, 26, 96, 97, 62, 81], ⟨356, false, (591967/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [61, 27, 97, 98, 56, 72], ⟨568, false, (37287/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [61, 39, 96, 99, 101, 89, 86], ⟨267, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 8, 33, 20, 106, 18, 92], ⟨237, true, (15989/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [10, 69, 96, 98, 44, 43, 78], ⟨368, true, (24521/250000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (24521/250000)⟩, ⟨237, true, (15989/125000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (37287/62500)⟩, ⟨356, false, (591967/1000000)⟩, ⟨236, true, (155947/1000000)⟩, ⟨68, true, (9979/62500)⟩, ⟨679, true, (121991/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [59, 84, 92, 1, 107, 103, 24], ⟨57, true, (179671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [60, 85, 93, 2, 106, 47, 103], ⟨67, true, (103689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 86, 94, 3, 93, 17, 33], ⟨567, true, (148877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [62, 87, 95, 4, 20, 17, 78], ⟨579, true, (154337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 84, 94, 9, 22, 20, 78], ⟨469, true, (82647/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 85, 95, 10, 22, 19, 76], ⟨569, true, (154337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 46, 93, 11, 112, 31, 104], ⟨16, true, (125341/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [61, 43, 97, 98, 99, 84, 41], ⟨467, true, (13013/125000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (13013/125000)⟩, ⟨16, true, (125341/1000000)⟩, ⟨569, true, (154337/1000000)⟩, ⟨469, true, (82647/500000)⟩, ⟨579, true, (154337/1000000)⟩, ⟨567, true, (148877/1000000)⟩, ⟨67, true, (103689/1000000)⟩, ⟨57, true, (179671/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 41, 86, 92, 88, 50, 20], ⟨167, true, (25383/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 81, 47, 90, 92, 85, 22], ⟨478, true, (3847/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [59, 79, 0, 44, 31, 29, 104], ⟨237, true, (149081/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 80, 21, 83, 26, 91, 11], ⟨367, true, (121921/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [15, 20, 22, 9, 119, 117, 59], ⟨27, true, (25273/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [16, 21, 23, 10, 116, 59, 58], ⟨37, true, (209291/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [17, 22, 24, 11, 114, 20], ⟨78, true, (36111/250000)⟩⟩, ⟨.polynomial 43, [13, 3], ⟨35, true, (36623/50000)⟩⟩]
def state8 : List Endpoint := [⟨35, true, (36623/50000)⟩, ⟨78, true, (36111/250000)⟩, ⟨37, true, (209291/1000000)⟩, ⟨27, true, (25273/200000)⟩, ⟨367, true, (121921/1000000)⟩, ⟨237, true, (149081/1000000)⟩, ⟨478, true, (3847/31250)⟩, ⟨167, true, (25383/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨35, true, (36623/50000)⟩, ⟨78, true, (36111/250000)⟩, ⟨37, true, (209291/1000000)⟩, ⟨27, true, (25273/200000)⟩, ⟨367, true, (121921/1000000)⟩, ⟨237, true, (149081/1000000)⟩, ⟨478, true, (3847/31250)⟩, ⟨167, true, (25383/250000)⟩, ⟨467, true, (13013/125000)⟩, ⟨16, true, (125341/1000000)⟩, ⟨569, true, (154337/1000000)⟩, ⟨469, true, (82647/500000)⟩, ⟨579, true, (154337/1000000)⟩, ⟨567, true, (148877/1000000)⟩, ⟨67, true, (103689/1000000)⟩, ⟨57, true, (179671/500000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (37287/62500)⟩, ⟨356, false, (591967/1000000)⟩, ⟨236, true, (155947/1000000)⟩, ⟨679, true, (121991/1000000)⟩, ⟨678, true, (3953/40000)⟩, ⟨578, true, (110167/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (19217/200000)⟩, ⟨45, true, (391811/1000000)⟩, ⟨278, true, (121417/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (73187/500000)⟩, ⟨257, true, (133401/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (164357/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (84429/500000)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 26, 27, 28, 40, 42, 45, 48, 53, 57, 58, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 114, 117, 118, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [14, 21], ⟨58, true, (177341/250000)⟩⟩, ⟨.polynomial 45, [3, 28, 67], ⟨34, true, (8679/20000)⟩⟩, ⟨.polynomial 46, [35, 11, 64], ⟨13, true, (387199/1000000)⟩⟩, ⟨.polynomial 47, [82, 12, 34], ⟨14, true, (191349/500000)⟩⟩, ⟨.polynomial 48, [31, 5, 10], ⟨48, true, (399207/1000000)⟩⟩, ⟨.polynomial 49, [84, 81, 16], ⟨49, true, (175647/500000)⟩⟩, ⟨.polynomial 50, [11, 79, 72], ⟨234, true, (335081/1000000)⟩⟩, ⟨.polynomial 51, [26, 78, 69], ⟨123, true, (341947/1000000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (341947/1000000)⟩, ⟨234, true, (335081/1000000)⟩, ⟨49, true, (175647/500000)⟩, ⟨48, true, (399207/1000000)⟩, ⟨14, true, (191349/500000)⟩, ⟨13, true, (387199/1000000)⟩, ⟨34, true, (8679/20000)⟩, ⟨58, true, (177341/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [36, 77, 19], ⟨249, true, (101167/250000)⟩⟩, ⟨.polynomial 53, [38, 35, 31], ⟨258, true, (72997/200000)⟩⟩, ⟨.polynomial 54, [82, 79, 20], ⟨259, true, (340337/1000000)⟩⟩, ⟨.polynomial 55, [82, 27, 18], ⟨127, true, (38813/125000)⟩⟩, ⟨.polynomial 56, [28, 81, 32], ⟨279, true, (330963/1000000)⟩⟩, ⟨.polynomial 57, [76, 17, 26], ⟨356, true, (181899/500000)⟩⟩, ⟨.polynomial 58, [77, 74, 26], ⟨359, true, (340337/1000000)⟩⟩, ⟨.polynomial 59, [23, 21, 36], ⟨468, true, (326033/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (326033/1000000)⟩, ⟨359, true, (340337/1000000)⟩, ⟨356, true, (181899/500000)⟩, ⟨279, true, (330963/1000000)⟩, ⟨127, true, (38813/125000)⟩, ⟨259, true, (340337/1000000)⟩, ⟨258, true, (72997/200000)⟩, ⟨249, true, (101167/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [99, 41, 98, 14, 68], ⟨24, true, (35941/200000)⟩⟩, ⟨.polynomial 1, [100, 16, 99, 49, 69], ⟨28, true, (53103/500000)⟩⟩, ⟨.polynomial 2, [16, 96, 18, 97, 68], ⟨36, true, (176859/1000000)⟩⟩, ⟨.polynomial 3, [98, 18, 14, 97, 69], ⟨68, true, (168089/1000000)⟩⟩, ⟨.polynomial 4, [103, 50, 20, 95, 63], ⟨38, true, (102533/1000000)⟩⟩, ⟨.polynomial 6, [13, 86, 96, 88, 65], ⟨138, true, (129923/1000000)⟩⟩, ⟨.polynomial 8, [19, 77, 99, 86, 68], ⟨139, true, (13733/100000)⟩⟩, ⟨.polynomial 10, [2, 81, 22, 88, 71], ⟨358, true, (4011/40000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (4011/40000)⟩, ⟨139, true, (13733/100000)⟩, ⟨138, true, (129923/1000000)⟩, ⟨38, true, (102533/1000000)⟩, ⟨68, true, (168089/1000000)⟩, ⟨36, true, (176859/1000000)⟩, ⟨28, true, (53103/500000)⟩, ⟨24, true, (35941/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [86, 18, 48, 22, 1, 103, 73], ⟨369, true, (115723/1000000)⟩⟩, ⟨.polynomial 15, [79, 18, 86, 99, 3, 98, 65], ⟨137, true, (74071/500000)⟩⟩, ⟨.polynomial 61, [94, 29, 51, 31, 26, 99, 79], ⟨257, true, (8681/50000)⟩⟩, ⟨.polynomial 17, [91, 96, 89, 16, 13, 97, 68], ⟨156, true, (159513/1000000)⟩⟩, ⟨.polynomial 62, [42, 4, 49, 28, 8, 91, 46], ⟨78, true, (133/800)⟩⟩, ⟨.polynomial 19, [103, 92, 17, 97, 102, 93, 72], ⟨147, true, (195891/1000000)⟩⟩, ⟨.polynomial 20, [103, 15, 17, 98, 21, 93, 73], ⟨479, true, (73149/500000)⟩⟩, ⟨.polynomial 21, [14, 93, 110, 23, 111, 98, 82], ⟨246, true, (31049/200000)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (31049/200000)⟩, ⟨479, true, (73149/500000)⟩, ⟨147, true, (195891/1000000)⟩, ⟨78, true, (133/800)⟩, ⟨156, true, (159513/1000000)⟩, ⟨257, true, (8681/50000)⟩, ⟨137, true, (74071/500000)⟩, ⟨369, true, (115723/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [57, 94, 110, 99, 111, 96, 83], ⟨456, true, (219719/1000000)⟩⟩, ⟨.polynomial 23, [111, 7, 47, 97, 48, 95, 84], ⟨567, true, (163793/1000000)⟩⟩, ⟨.polynomial 24, [2, 11, 103, 101, 25, 96, 76], ⟨469, true, (21383/125000)⟩⟩, ⟨.polynomial 63, [60, 96, 93, 37, 30, 98, 80], ⟨347, true, (106137/1000000)⟩⟩, ⟨.polynomial 64, [118, 20, 26, 115, 18, 3, 81], ⟨246, true, (16913/100000)⟩⟩, ⟨.polynomial 26, [120, 96, 37, 110, 119, 1, 80], ⟨47, true, (141277/1000000)⟩⟩, ⟨.polynomial 29, [31, 92, 112, 99, 30, 44, 76], ⟨278, true, (145791/1000000)⟩⟩, ⟨.polynomial 65, [41, 1, 3], ⟨34, true, (91341/200000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (91341/200000)⟩, ⟨278, true, (145791/1000000)⟩, ⟨47, true, (141277/1000000)⟩, ⟨246, true, (16913/100000)⟩, ⟨347, true, (106137/1000000)⟩, ⟨469, true, (21383/125000)⟩, ⟨567, true, (163793/1000000)⟩, ⟨456, true, (219719/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (91341/200000)⟩, ⟨278, true, (145791/1000000)⟩, ⟨47, true, (141277/1000000)⟩, ⟨246, true, (16913/100000)⟩, ⟨347, true, (106137/1000000)⟩, ⟨469, true, (21383/125000)⟩, ⟨567, true, (163793/1000000)⟩, ⟨456, true, (219719/1000000)⟩, ⟨479, true, (73149/500000)⟩, ⟨147, true, (195891/1000000)⟩, ⟨78, true, (133/800)⟩, ⟨156, true, (159513/1000000)⟩, ⟨257, true, (8681/50000)⟩, ⟨369, true, (115723/1000000)⟩, ⟨358, true, (4011/40000)⟩, ⟨139, true, (13733/100000)⟩, ⟨138, true, (129923/1000000)⟩, ⟨38, true, (102533/1000000)⟩, ⟨36, true, (176859/1000000)⟩, ⟨468, true, (326033/1000000)⟩, ⟨359, true, (340337/1000000)⟩, ⟨279, true, (330963/1000000)⟩, ⟨259, true, (340337/1000000)⟩, ⟨14, true, (191349/500000)⟩, ⟨58, true, (177341/250000)⟩, ⟨35, true, (36623/50000)⟩, ⟨37, true, (209291/1000000)⟩, ⟨27, true, (25273/200000)⟩, ⟨367, true, (121921/1000000)⟩, ⟨237, true, (149081/1000000)⟩, ⟨167, true, (25383/250000)⟩, ⟨16, true, (125341/1000000)⟩, ⟨67, true, (103689/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨356, false, (591967/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨146, true, (164357/1000000)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 27, 29, 36, 39, 40, 42, 43, 44, 45, 47, 49, 54, 57, 58, 63, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [18, 31, 64], ⟨13, true, (247/625)⟩⟩, ⟨.polynomial 31, [81, 80, 8], ⟨45, true, (405719/1000000)⟩⟩, ⟨.polynomial 66, [82, 79, 7], ⟨49, true, (44633/125000)⟩⟩, ⟨.polynomial 33, [82, 35, 9], ⟨57, true, (180241/500000)⟩⟩, ⟨.polynomial 34, [33, 78, 8], ⟨234, true, (174109/500000)⟩⟩, ⟨.polynomial 35, [34, 17, 70], ⟨235, true, (415701/1000000)⟩⟩, ⟨.polynomial 39, [10, 68, 14], ⟨349, true, (69087/200000)⟩⟩, ⟨.polynomial 40, [72, 35, 13], ⟨356, true, (189357/500000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (189357/500000)⟩, ⟨349, true, (69087/200000)⟩, ⟨235, true, (415701/1000000)⟩, ⟨234, true, (174109/500000)⟩, ⟨57, true, (180241/500000)⟩, ⟨49, true, (44633/125000)⟩, ⟨45, true, (405719/1000000)⟩, ⟨13, true, (247/625)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 67, [31, 61], ⟨15, true, (4789/31250)⟩⟩, ⟨.polynomial 68, [4], ⟨123, true, (174109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 2, 89, 28, 88, 25, 68], ⟨169, true, (97703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [66, 76, 7, 37, 9, 80], ⟨457, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 77, 8, 38, 3, 78], ⟨157, true, (3223/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [68, 78, 9, 39, 37, 27], ⟨578, true, (116507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 79, 10, 40, 92, 29, 72], ⟨179, true, (111231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [69, 79, 46, 33, 12, 8, 74], ⟨469, true, (3563/20000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (3563/20000)⟩, ⟨179, true, (111231/1000000)⟩, ⟨578, true, (116507/1000000)⟩, ⟨157, true, (3223/12500)⟩, ⟨457, true, (93843/1000000)⟩, ⟨169, true, (97703/1000000)⟩, ⟨123, true, (174109/500000)⟩, ⟨15, true, (4789/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 80, 47, 34, 26, 79, 73], ⟨678, true, (103321/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 24, 96, 97, 17, 42], ⟨36, true, (180309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [71, 25, 97, 98, 102, 13, 12], ⟨236, true, (45157/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [69, 3, 96, 99, 46, 93, 40], ⟨267, true, (15903/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 6, 30, 16, 104, 14, 96], ⟨237, true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [56, 51, 53, 52, 38, 37, 84], ⟨368, true, (10113/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 26, 96, 1, 105, 47, 20], ⟨57, true, (74501/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [70, 27, 97, 2, 104, 5, 103], ⟨67, true, (52651/500000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (52651/500000)⟩, ⟨57, true, (74501/200000)⟩, ⟨368, true, (10113/100000)⟩, ⟨237, true, (4819/31250)⟩, ⟨267, true, (15903/125000)⟩, ⟨236, true, (45157/250000)⟩, ⟨36, true, (180309/1000000)⟩, ⟨678, true, (103321/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [71, 28, 98, 3, 46, 44, 84], ⟨579, true, (41907/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [70, 89, 97, 6, 47, 45, 83], ⟨569, true, (32541/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 90, 98, 7, 47, 88, 11], ⟨679, true, (131521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 40, 97, 8, 109, 26, 105], ⟨16, true, (32581/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [70, 39, 100, 101, 102, 16, 37], ⟨467, true, (104787/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [63, 35, 57, 94, 113, 112, 110], ⟨27, true, (32827/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 36, 58, 95, 97, 91, 49], ⟨478, true, (12961/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [70, 6, 93, 96, 95, 42, 20], ⟨167, true, (20359/200000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (20359/200000)⟩, ⟨478, true, (12961/100000)⟩, ⟨27, true, (32827/250000)⟩, ⟨467, true, (104787/1000000)⟩, ⟨16, true, (32581/250000)⟩, ⟨679, true, (131521/1000000)⟩, ⟨569, true, (32541/200000)⟩, ⟨579, true, (41907/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (20359/200000)⟩, ⟨478, true, (12961/100000)⟩, ⟨27, true, (32827/250000)⟩, ⟨467, true, (104787/1000000)⟩, ⟨16, true, (32581/250000)⟩, ⟨679, true, (131521/1000000)⟩, ⟨569, true, (32541/200000)⟩, ⟨579, true, (41907/250000)⟩, ⟨67, true, (52651/500000)⟩, ⟨57, true, (74501/200000)⟩, ⟨368, true, (10113/100000)⟩, ⟨267, true, (15903/125000)⟩, ⟨236, true, (45157/250000)⟩, ⟨36, true, (180309/1000000)⟩, ⟨678, true, (103321/1000000)⟩, ⟨469, true, (3563/20000)⟩, ⟨578, true, (116507/1000000)⟩, ⟨157, true, (3223/12500)⟩, ⟨169, true, (97703/1000000)⟩, ⟨123, true, (174109/500000)⟩, ⟨356, true, (189357/500000)⟩, ⟨234, true, (174109/500000)⟩, ⟨45, true, (405719/1000000)⟩, ⟨278, true, (145791/1000000)⟩, ⟨47, true, (141277/1000000)⟩, ⟨246, true, (16913/100000)⟩, ⟨347, true, (106137/1000000)⟩, ⟨567, true, (163793/1000000)⟩, ⟨147, true, (195891/1000000)⟩, ⟨78, true, (133/800)⟩, ⟨257, true, (8681/50000)⟩, ⟨358, true, (4011/40000)⟩, ⟨38, true, (102533/1000000)⟩, ⟨35, true, (36623/50000)⟩, ⟨568, false, (37287/62500)⟩, ⟨356, false, (591967/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨146, true, (164357/1000000)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 30, 33, 34, 35, 36, 38, 41, 42, 44, 46, 49, 57, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 57, 1, 28, 21, 19, 76], ⟨237, true, (168451/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 58, 17, 18, 21, 65, 11], ⟨367, true, (128017/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [36, 16, 18, 29, 35, 15, 34], ⟨37, true, (45363/200000)⟩⟩, ⟨.polynomial 43, [11, 1], ⟨35, true, (740169/1000000)⟩⟩, ⟨.polynomial 44, [12, 18], ⟨58, true, (715473/1000000)⟩⟩, ⟨.polynomial 45, [2, 29, 31], ⟨34, true, (474229/1000000)⟩⟩, ⟨.polynomial 69, [61, 15, 71], ⟨37, false, (41099/100000)⟩⟩, ⟨.polynomial 46, [20, 11, 71], ⟨13, true, (403633/1000000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (403633/1000000)⟩, ⟨37, false, (41099/100000)⟩, ⟨34, true, (474229/1000000)⟩, ⟨58, true, (715473/1000000)⟩, ⟨35, true, (740169/1000000)⟩, ⟨37, true, (45363/200000)⟩, ⟨367, true, (128017/1000000)⟩, ⟨237, true, (168451/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [88, 12, 45], ⟨14, true, (387681/1000000)⟩⟩, ⟨.polynomial 48, [33, 38, 10], ⟨48, true, (437137/1000000)⟩⟩, ⟨.polynomial 49, [90, 87, 25], ⟨49, true, (7283/20000)⟩⟩, ⟨.polynomial 50, [10, 85, 37], ⟨234, true, (91897/250000)⟩⟩, ⟨.polynomial 51, [24, 84, 76], ⟨123, true, (91657/250000)⟩⟩, ⟨.polynomial 52, [38, 83, 28], ⟨249, true, (11007/25000)⟩⟩, ⟨.polynomial 53, [44, 37, 30], ⟨258, true, (217959/500000)⟩⟩, ⟨.polynomial 54, [88, 85, 21], ⟨259, true, (69741/200000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (69741/200000)⟩, ⟨258, true, (217959/500000)⟩, ⟨249, true, (11007/25000)⟩, ⟨123, true, (91657/250000)⟩, ⟨234, true, (91897/250000)⟩, ⟨49, true, (7283/20000)⟩, ⟨48, true, (437137/1000000)⟩, ⟨14, true, (387681/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [88, 27, 16], ⟨127, true, (322019/1000000)⟩⟩, ⟨.polynomial 56, [28, 87, 22], ⟨279, true, (70349/200000)⟩⟩, ⟨.polynomial 57, [83, 16, 45], ⟨356, true, (38481/100000)⟩⟩, ⟨.polynomial 58, [84, 81, 26], ⟨359, true, (88407/250000)⟩⟩, ⟨.polynomial 59, [23, 21, 34], ⟨468, true, (168859/500000)⟩⟩, ⟨.polynomial 1, [105, 16, 104, 53, 76], ⟨28, true, (13569/125000)⟩⟩, ⟨.polynomial 2, [16, 101, 18, 102, 75], ⟨36, true, (36827/200000)⟩⟩, ⟨.polynomial 3, [103, 18, 13, 102, 76], ⟨68, true, (174767/1000000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (174767/1000000)⟩, ⟨36, true, (36827/200000)⟩, ⟨28, true, (13569/125000)⟩, ⟨468, true, (168859/500000)⟩, ⟨359, true, (88407/250000)⟩, ⟨356, true, (38481/100000)⟩, ⟨279, true, (70349/200000)⟩, ⟨127, true, (322019/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [108, 55, 20, 100, 70], ⟨38, true, (103801/1000000)⟩⟩, ⟨.polynomial 6, [12, 92, 101, 93, 72], ⟨138, true, (133401/1000000)⟩⟩, ⟨.polynomial 70, [48, 91, 35, 95, 81], ⟨457, true, (95537/1000000)⟩⟩, ⟨.polynomial 71, [23, 88, 49, 58, 75], ⟨345, true, (124951/1000000)⟩⟩, ⟨.polynomial 72, [19, 92, 32, 96, 82], ⟨146, true, (42293/250000)⟩⟩, ⟨.polynomial 8, [21, 87, 107, 95, 78], ⟨139, true, (69823/500000)⟩⟩, ⟨.polynomial 73, [39, 93, 59, 95, 23], ⟨578, true, (121911/1000000)⟩⟩, ⟨.polynomial 10, [6, 92, 26, 98, 82], ⟨358, true, (50593/500000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (50593/500000)⟩, ⟨578, true, (121911/1000000)⟩, ⟨139, true, (69823/500000)⟩, ⟨146, true, (42293/250000)⟩, ⟨345, true, (124951/1000000)⟩, ⟨457, true, (95537/1000000)⟩, ⟨138, true, (133401/1000000)⟩, ⟨38, true, (103801/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [96, 21, 50, 26, 2, 112, 84], ⟨369, true, (24751/200000)⟩⟩, ⟨.polynomial 15, [90, 21, 96, 108, 7, 107, 76], ⟨137, true, (153213/1000000)⟩⟩, ⟨.polynomial 61, [6, 36, 56, 33, 30, 108, 90], ⟨257, true, (37521/200000)⟩⟩, ⟨.polynomial 17, [101, 105, 99, 19, 16, 106, 79], ⟨156, true, (81571/500000)⟩⟩, ⟨.polynomial 62, [44, 4, 50, 32, 12, 101, 71], ⟨78, true, (174643/1000000)⟩⟩, ⟨.polynomial 19, [112, 102, 20, 9, 111, 103, 83], ⟨147, true, (99199/500000)⟩⟩, ⟨.polynomial 20, [112, 18, 20, 10, 24, 103, 84], ⟨479, true, (78211/500000)⟩⟩, ⟨.polynomial 22, [61, 103, 118, 107, 119, 105, 93], ⟨456, true, (221679/1000000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (221679/1000000)⟩, ⟨479, true, (78211/500000)⟩, ⟨147, true, (99199/500000)⟩, ⟨78, true, (174643/1000000)⟩, ⟨156, true, (81571/500000)⟩, ⟨257, true, (37521/200000)⟩, ⟨137, true, (153213/1000000)⟩, ⟨369, true, (24751/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨456, true, (221679/1000000)⟩, ⟨479, true, (78211/500000)⟩, ⟨147, true, (99199/500000)⟩, ⟨78, true, (174643/1000000)⟩, ⟨156, true, (81571/500000)⟩, ⟨257, true, (37521/200000)⟩, ⟨137, true, (153213/1000000)⟩, ⟨369, true, (24751/200000)⟩, ⟨358, true, (50593/500000)⟩, ⟨578, true, (121911/1000000)⟩, ⟨139, true, (69823/500000)⟩, ⟨146, true, (42293/250000)⟩, ⟨345, true, (124951/1000000)⟩, ⟨457, true, (95537/1000000)⟩, ⟨138, true, (133401/1000000)⟩, ⟨38, true, (103801/1000000)⟩, ⟨36, true, (36827/200000)⟩, ⟨28, true, (13569/125000)⟩, ⟨468, true, (168859/500000)⟩, ⟨359, true, (88407/250000)⟩, ⟨279, true, (70349/200000)⟩, ⟨259, true, (69741/200000)⟩, ⟨258, true, (217959/500000)⟩, ⟨249, true, (11007/25000)⟩, ⟨123, true, (91657/250000)⟩, ⟨234, true, (91897/250000)⟩, ⟨48, true, (437137/1000000)⟩, ⟨35, true, (740169/1000000)⟩, ⟨37, true, (45363/200000)⟩, ⟨367, true, (128017/1000000)⟩, ⟨237, true, (168451/1000000)⟩, ⟨167, true, (20359/200000)⟩, ⟨478, true, (12961/100000)⟩, ⟨27, true, (32827/250000)⟩, ⟨16, true, (32581/250000)⟩, ⟨67, true, (52651/500000)⟩, ⟨57, true, (74501/200000)⟩, ⟨45, true, (405719/1000000)⟩, ⟨246, true, (16913/100000)⟩, ⟨568, false, (37287/62500)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 30, 36, 37, 38, 39, 40, 41, 42, 44, 48, 49, 62, 65, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [81, 6, 35, 69, 36, 67, 57], ⟨567, true, (83899/500000)⟩⟩, ⟨.polynomial 24, [39, 11, 73, 72, 24, 68, 49], ⟨469, true, (35913/200000)⟩⟩, ⟨.polynomial 63, [39, 68, 66, 30, 28, 70, 53], ⟨347, true, (14187/125000)⟩⟩, ⟨.polynomial 64, [88, 21, 25, 85, 20, 3, 54], ⟨246, true, (181207/1000000)⟩⟩, ⟨.polynomial 26, [90, 17, 31, 80, 89, 1, 53], ⟨47, true, (145269/1000000)⟩⟩, ⟨.polynomial 29, [30, 65, 82, 71, 29, 37, 49], ⟨278, true, (38857/250000)⟩⟩, ⟨.polynomial 65, [34, 1, 3], ⟨34, true, (24279/50000)⟩⟩, ⟨.polynomial 30, [23, 41, 74], ⟨13, true, (407459/1000000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (407459/1000000)⟩, ⟨34, true, (24279/50000)⟩, ⟨278, true, (38857/250000)⟩, ⟨47, true, (145269/1000000)⟩, ⟨246, true, (181207/1000000)⟩, ⟨347, true, (14187/125000)⟩, ⟨469, true, (35913/200000)⟩, ⟨567, true, (83899/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [90, 89, 8], ⟨45, true, (407679/1000000)⟩⟩, ⟨.polynomial 74, [91, 43, 20], ⟨14, true, (24531/62500)⟩⟩, ⟨.polynomial 66, [92, 89, 8], ⟨49, true, (73113/200000)⟩⟩, ⟨.polynomial 34, [41, 87, 8], ⟨234, true, (374947/1000000)⟩⟩, ⟨.polynomial 35, [42, 17, 80], ⟨235, true, (14033/31250)⟩⟩, ⟨.polynomial 75, [18, 7, 22], ⟨258, true, (29059/62500)⟩⟩, ⟨.polynomial 39, [11, 79, 15], ⟨349, true, (181459/500000)⟩⟩, ⟨.polynomial 40, [83, 44, 14], ⟨356, true, (77763/200000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (77763/200000)⟩, ⟨349, true, (181459/500000)⟩, ⟨258, true, (29059/62500)⟩, ⟨235, true, (14033/31250)⟩, ⟨234, true, (374947/1000000)⟩, ⟨49, true, (73113/200000)⟩, ⟨14, true, (24531/62500)⟩, ⟨45, true, (407679/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [6, 72], ⟨15, true, (39293/250000)⟩⟩, ⟨.polynomial 68, [5], ⟨123, true, (374947/1000000)⟩⟩, ⟨.polynomial 76, [30], ⟨135, false, (875049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 3, 100, 35, 99, 29, 80], ⟨169, true, (97949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [78, 88, 56, 48, 11, 32], ⟨457, true, (2409/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [79, 89, 57, 49, 4, 90], ⟨157, true, (133157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 90, 58, 50, 102, 32, 83], ⟨179, true, (14103/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [80, 90, 57, 39, 13, 94], ⟨146, true, (169851/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (169851/1000000)⟩, ⟨179, true, (14103/125000)⟩, ⟨157, true, (133157/500000)⟩, ⟨457, true, (2409/25000)⟩, ⟨169, true, (97949/1000000)⟩, ⟨135, false, (875049/1000000)⟩, ⟨123, true, (374947/1000000)⟩, ⟨15, true, (39293/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [81, 91, 58, 40, 13, 9, 86], ⟨469, true, (92353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 92, 59, 41, 28, 91, 85], ⟨678, true, (13063/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 26, 107, 108, 19, 53], ⟨36, true, (2904/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [83, 27, 108, 109, 113, 15, 14], ⟨236, true, (94869/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [84, 28, 109, 110, 86, 40], ⟨356, false, (147937/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [82, 4, 108, 111, 62, 105, 49], ⟨267, true, (1637/12500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [70, 61, 65, 64, 45, 44, 96], ⟨368, true, (51037/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [81, 28, 107, 61, 116, 58, 22], ⟨57, true, (376827/1000000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (376827/1000000)⟩, ⟨368, true, (51037/500000)⟩, ⟨267, true, (1637/12500)⟩, ⟨356, false, (147937/250000)⟩, ⟨236, true, (94869/500000)⟩, ⟨36, true, (2904/15625)⟩, ⟨678, true, (13063/125000)⟩, ⟨469, true, (92353/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [82, 29, 108, 62, 115, 5, 114], ⟨67, true, (26521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [83, 30, 109, 63, 54, 52, 96], ⟨579, true, (86849/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 101, 108, 6, 55, 53, 95], ⟨569, true, (165757/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 102, 109, 7, 55, 100, 12], ⟨679, true, (135159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [83, 43, 108, 8, 120, 28, 116], ⟨16, true, (65919/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [82, 41, 111, 112, 113, 16, 39], ⟨467, true, (52679/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [81, 39, 103, 35, 105, 14, 18], ⟨167, true, (102501/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 17, 45, 107, 96, 91], ⟨17, false, (294923/500000)⟩⟩]
def state27 : List Endpoint := [⟨17, false, (294923/500000)⟩, ⟨167, true, (102501/1000000)⟩, ⟨467, true, (52679/500000)⟩, ⟨16, true, (65919/500000)⟩, ⟨679, true, (135159/1000000)⟩, ⟨569, true, (165757/1000000)⟩, ⟨579, true, (86849/500000)⟩, ⟨67, true, (26521/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨17, false, (294923/500000)⟩, ⟨167, true, (102501/1000000)⟩, ⟨467, true, (52679/500000)⟩, ⟨16, true, (65919/500000)⟩, ⟨679, true, (135159/1000000)⟩, ⟨569, true, (165757/1000000)⟩, ⟨579, true, (86849/500000)⟩, ⟨67, true, (26521/250000)⟩, ⟨57, true, (376827/1000000)⟩, ⟨368, true, (51037/500000)⟩, ⟨267, true, (1637/12500)⟩, ⟨356, false, (147937/250000)⟩, ⟨236, true, (94869/500000)⟩, ⟨36, true, (2904/15625)⟩, ⟨678, true, (13063/125000)⟩, ⟨469, true, (92353/500000)⟩, ⟨146, true, (169851/1000000)⟩, ⟨157, true, (133157/500000)⟩, ⟨169, true, (97949/1000000)⟩, ⟨123, true, (374947/1000000)⟩, ⟨356, true, (77763/200000)⟩, ⟨258, true, (29059/62500)⟩, ⟨234, true, (374947/1000000)⟩, ⟨45, true, (407679/1000000)⟩, ⟨47, true, (145269/1000000)⟩, ⟨246, true, (181207/1000000)⟩, ⟨347, true, (14187/125000)⟩, ⟨567, true, (83899/500000)⟩, ⟨147, true, (99199/500000)⟩, ⟨78, true, (174643/1000000)⟩, ⟨358, true, (50593/500000)⟩, ⟨578, true, (121911/1000000)⟩, ⟨345, true, (124951/1000000)⟩, ⟨38, true, (103801/1000000)⟩, ⟨468, true, (168859/500000)⟩, ⟨35, true, (740169/1000000)⟩, ⟨367, true, (128017/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 31, 35, 36, 37, 39, 42, 43, 48, 49, 52, 55, 58, 67, 69, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [11, 27, 36, 65, 83, 82, 80], ⟨27, true, (66619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 28, 37, 66, 68, 62, 35], ⟨478, true, (6573/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [41, 59, 0, 30, 24, 21, 77], ⟨237, true, (88523/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 60, 34, 20, 23, 67, 12], ⟨367, true, (32389/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 18, 35, 31, 39, 17, 37], ⟨37, true, (5801/25000)⟩⟩, ⟨.polynomial 43, [12, 1], ⟨35, true, (74249/100000)⟩⟩, ⟨.polynomial 44, [13, 20], ⟨58, true, (358719/500000)⟩⟩, ⟨.polynomial 45, [2, 31, 33], ⟨34, true, (98161/200000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (98161/200000)⟩, ⟨58, true, (358719/500000)⟩, ⟨35, true, (74249/100000)⟩, ⟨37, true, (5801/25000)⟩, ⟨367, true, (32389/250000)⟩, ⟨237, true, (88523/500000)⟩, ⟨478, true, (6573/50000)⟩, ⟨27, true, (66619/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 69, [63, 16, 73], ⟨37, false, (101667/250000)⟩⟩, ⟨.polynomial 46, [22, 12, 73], ⟨13, true, (205347/500000)⟩⟩, ⟨.polynomial 47, [89, 13, 26], ⟨14, true, (394689/1000000)⟩⟩, ⟨.polynomial 48, [35, 40, 9], ⟨48, true, (112843/250000)⟩⟩, ⟨.polynomial 49, [91, 88, 27], ⟨49, true, (185353/500000)⟩⟩, ⟨.polynomial 50, [10, 86, 39], ⟨234, true, (191771/500000)⟩⟩, ⟨.polynomial 51, [26, 85, 78], ⟨123, true, (187869/500000)⟩⟩, ⟨.polynomial 52, [40, 84, 30], ⟨249, true, (458913/1000000)⟩⟩]
def state29 : List Endpoint := [⟨249, true, (458913/1000000)⟩, ⟨123, true, (187869/500000)⟩, ⟨234, true, (191771/500000)⟩, ⟨49, true, (185353/500000)⟩, ⟨48, true, (112843/250000)⟩, ⟨14, true, (394689/1000000)⟩, ⟨13, true, (205347/500000)⟩, ⟨37, false, (101667/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [88, 85, 21], ⟨259, true, (351757/1000000)⟩⟩, ⟨.polynomial 55, [88, 27, 18], ⟨127, true, (326461/1000000)⟩⟩, ⟨.polynomial 56, [28, 87, 22], ⟨279, true, (359119/1000000)⟩⟩, ⟨.polynomial 57, [84, 15, 46], ⟨356, true, (195177/500000)⟩⟩, ⟨.polynomial 58, [85, 82, 26], ⟨359, true, (179849/500000)⟩⟩, ⟨.polynomial 59, [23, 19, 35], ⟨468, true, (170661/500000)⟩⟩, ⟨.polynomial 1, [105, 15, 104, 55, 77], ⟨28, true, (27291/250000)⟩⟩, ⟨.polynomial 2, [15, 101, 17, 102, 76], ⟨36, true, (187001/1000000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (187001/1000000)⟩, ⟨28, true, (27291/250000)⟩, ⟨468, true, (170661/500000)⟩, ⟨359, true, (179849/500000)⟩, ⟨356, true, (195177/500000)⟩, ⟨279, true, (359119/1000000)⟩, ⟨127, true, (326461/1000000)⟩, ⟨259, true, (351757/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 3, [103, 17, 12, 102, 77], ⟨68, true, (177223/1000000)⟩⟩, ⟨.polynomial 4, [108, 55, 19, 100, 71], ⟨38, true, (521/5000)⟩⟩, ⟨.polynomial 6, [11, 93, 101, 94, 73], ⟨138, true, (26937/200000)⟩⟩, ⟨.polynomial 70, [50, 92, 35, 59, 82], ⟨457, true, (6061/62500)⟩⟩, ⟨.polynomial 71, [22, 89, 51, 58, 76], ⟨345, true, (25169/200000)⟩⟩, ⟨.polynomial 72, [18, 93, 32, 97, 83], ⟨146, true, (17149/100000)⟩⟩, ⟨.polynomial 8, [20, 88, 107, 96, 79], ⟨139, true, (140641/1000000)⟩⟩, ⟨.polynomial 73, [39, 94, 60, 96, 22], ⟨578, true, (63057/500000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (63057/500000)⟩, ⟨139, true, (140641/1000000)⟩, ⟨146, true, (17149/100000)⟩, ⟨345, true, (25169/200000)⟩, ⟨457, true, (6061/62500)⟩, ⟨138, true, (26937/200000)⟩, ⟨38, true, (521/5000)⟩, ⟨68, true, (177223/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 10, [6, 93, 25, 99, 83], ⟨358, true, (50739/500000)⟩⟩, ⟨.polynomial 12, [97, 20, 51, 25, 2, 112, 85], ⟨369, true, (126999/1000000)⟩⟩, ⟨.polynomial 15, [91, 20, 97, 108, 7, 107, 77], ⟨137, true, (77821/500000)⟩⟩, ⟨.polynomial 61, [6, 34, 58, 32, 29, 108, 91], ⟨257, true, (6031/31250)⟩⟩, ⟨.polynomial 17, [102, 105, 100, 19, 16, 106, 80], ⟨156, true, (41051/250000)⟩⟩, ⟨.polynomial 62, [44, 4, 51, 31, 12, 102, 48], ⟨78, true, (17717/100000)⟩⟩, ⟨.polynomial 19, [112, 103, 20, 9, 111, 104, 84], ⟨147, true, (99761/500000)⟩⟩, ⟨.polynomial 20, [112, 18, 20, 10, 23, 104, 85], ⟨479, true, (161123/1000000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (161123/1000000)⟩, ⟨147, true, (99761/500000)⟩, ⟨78, true, (17717/100000)⟩, ⟨156, true, (41051/250000)⟩, ⟨257, true, (6031/31250)⟩, ⟨137, true, (77821/500000)⟩, ⟨369, true, (126999/1000000)⟩, ⟨358, true, (50739/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨479, true, (161123/1000000)⟩, ⟨147, true, (99761/500000)⟩, ⟨78, true, (17717/100000)⟩, ⟨156, true, (41051/250000)⟩, ⟨257, true, (6031/31250)⟩, ⟨137, true, (77821/500000)⟩, ⟨369, true, (126999/1000000)⟩, ⟨358, true, (50739/500000)⟩, ⟨578, true, (63057/500000)⟩, ⟨139, true, (140641/1000000)⟩, ⟨146, true, (17149/100000)⟩, ⟨345, true, (25169/200000)⟩, ⟨457, true, (6061/62500)⟩, ⟨138, true, (26937/200000)⟩, ⟨38, true, (521/5000)⟩, ⟨36, true, (187001/1000000)⟩, ⟨28, true, (27291/250000)⟩, ⟨468, true, (170661/500000)⟩, ⟨359, true, (179849/500000)⟩, ⟨279, true, (359119/1000000)⟩, ⟨259, true, (351757/1000000)⟩, ⟨249, true, (458913/1000000)⟩, ⟨123, true, (187869/500000)⟩, ⟨234, true, (191771/500000)⟩, ⟨48, true, (112843/250000)⟩, ⟨35, true, (74249/100000)⟩, ⟨37, true, (5801/25000)⟩, ⟨367, true, (32389/250000)⟩, ⟨237, true, (88523/500000)⟩, ⟨478, true, (6573/50000)⟩, ⟨27, true, (66619/500000)⟩, ⟨17, false, (294923/500000)⟩, ⟨167, true, (102501/1000000)⟩, ⟨16, true, (65919/500000)⟩, ⟨67, true, (26521/250000)⟩, ⟨57, true, (376827/1000000)⟩, ⟨258, true, (29059/62500)⟩, ⟨45, true, (407679/1000000)⟩, ⟨246, true, (181207/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 28, 34, 35, 36, 37, 38, 39, 40, 41, 43, 47, 48, 61, 63, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 22, [37, 66, 80, 70, 81, 68, 56], ⟨456, true, (44391/200000)⟩⟩, ⟨.polynomial 23, [81, 6, 35, 69, 36, 67, 57], ⟨567, true, (33889/200000)⟩⟩, ⟨.polynomial 24, [40, 11, 73, 72, 23, 68, 49], ⟨469, true, (185019/1000000)⟩⟩, ⟨.polynomial 63, [40, 68, 66, 29, 27, 70, 53], ⟨347, true, (115769/1000000)⟩⟩, ⟨.polynomial 64, [88, 21, 40, 85, 20, 3, 54], ⟨246, true, (185623/1000000)⟩⟩, ⟨.polynomial 26, [90, 17, 30, 80, 89, 1, 53], ⟨47, true, (5863/40000)⟩⟩, ⟨.polynomial 29, [29, 65, 82, 71, 28, 35, 49], ⟨278, true, (159261/1000000)⟩⟩, ⟨.polynomial 65, [33, 1, 3], ⟨34, true, (30899/62500)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (30899/62500)⟩, ⟨278, true, (159261/1000000)⟩, ⟨47, true, (5863/40000)⟩, ⟨246, true, (185623/1000000)⟩, ⟨347, true, (115769/1000000)⟩, ⟨469, true, (185019/1000000)⟩, ⟨567, true, (33889/200000)⟩, ⟨456, true, (44391/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 30, [23, 41, 74], ⟨13, true, (411839/1000000)⟩⟩, ⟨.polynomial 31, [90, 89, 8], ⟨45, true, (81591/200000)⟩⟩, ⟨.polynomial 74, [91, 43, 20], ⟨14, true, (49541/125000)⟩⟩, ⟨.polynomial 66, [92, 89, 8], ⟨49, true, (371019/1000000)⟩⟩, ⟨.polynomial 34, [40, 87, 8], ⟨234, true, (77163/200000)⟩⟩, ⟨.polynomial 35, [41, 17, 80], ⟨235, true, (231519/500000)⟩⟩, ⟨.polynomial 75, [18, 7, 22], ⟨258, true, (478367/1000000)⟩⟩, ⟨.polynomial 39, [11, 79, 15], ⟨349, true, (92473/250000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (92473/250000)⟩, ⟨258, true, (478367/1000000)⟩, ⟨235, true, (231519/500000)⟩, ⟨234, true, (77163/200000)⟩, ⟨49, true, (371019/1000000)⟩, ⟨14, true, (49541/125000)⟩, ⟨45, true, (81591/200000)⟩, ⟨13, true, (411839/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [83, 43, 14], ⟨356, true, (392001/1000000)⟩⟩, ⟨.polynomial 67, [6, 72], ⟨15, true, (158707/1000000)⟩⟩, ⟨.polynomial 68, [5], ⟨123, true, (77163/200000)⟩⟩, ⟨.polynomial 76, [30], ⟨135, false, (174831/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 3, 100, 35, 99, 29, 80], ⟨169, true, (49027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 88, 56, 47, 3, 89], ⟨157, true, (269373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 89, 57, 48, 101, 31, 82], ⟨179, true, (56741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [79, 89, 56, 38, 12, 93], ⟨146, true, (171721/1000000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (171721/1000000)⟩, ⟨179, true, (56741/500000)⟩, ⟨157, true, (269373/1000000)⟩, ⟨169, true, (49027/500000)⟩, ⟨135, false, (174831/200000)⟩, ⟨123, true, (77163/200000)⟩, ⟨15, true, (158707/1000000)⟩, ⟨356, true, (392001/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [80, 90, 57, 39, 12, 8, 85], ⟨469, true, (187487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 91, 58, 40, 27, 90, 84], ⟨678, true, (5243/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [81, 25, 106, 107, 18, 51], ⟨36, true, (187543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [82, 26, 107, 108, 112, 14, 13], ⟨236, true, (96753/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [83, 27, 108, 109, 85, 39], ⟨356, false, (147903/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [81, 4, 107, 110, 59, 104, 48], ⟨267, true, (132367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [80, 38, 32, 65, 20, 93], ⟨457, true, (98681/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [62, 63, 65, 64, 45, 44, 96], ⟨368, true, (102443/1000000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (102443/1000000)⟩, ⟨457, true, (98681/1000000)⟩, ⟨267, true, (132367/1000000)⟩, ⟨356, false, (147903/250000)⟩, ⟨236, true, (96753/500000)⟩, ⟨36, true, (187543/1000000)⟩, ⟨678, true, (5243/50000)⟩, ⟨469, true, (187487/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨368, true, (102443/1000000)⟩, ⟨457, true, (98681/1000000)⟩, ⟨267, true, (132367/1000000)⟩, ⟨356, false, (147903/250000)⟩, ⟨236, true, (96753/500000)⟩, ⟨36, true, (187543/1000000)⟩, ⟨678, true, (5243/50000)⟩, ⟨469, true, (187487/1000000)⟩, ⟨146, true, (171721/1000000)⟩, ⟨179, true, (56741/500000)⟩, ⟨157, true, (269373/1000000)⟩, ⟨169, true, (49027/500000)⟩, ⟨135, false, (174831/200000)⟩, ⟨123, true, (77163/200000)⟩, ⟨356, true, (392001/1000000)⟩, ⟨258, true, (478367/1000000)⟩, ⟨234, true, (77163/200000)⟩, ⟨45, true, (81591/200000)⟩, ⟨13, true, (411839/1000000)⟩, ⟨47, true, (5863/40000)⟩, ⟨246, true, (185623/1000000)⟩, ⟨347, true, (115769/1000000)⟩, ⟨456, true, (44391/200000)⟩, ⟨479, true, (161123/1000000)⟩, ⟨147, true, (99761/500000)⟩, ⟨78, true, (17717/100000)⟩, ⟨156, true, (41051/250000)⟩, ⟨137, true, (77821/500000)⟩, ⟨369, true, (126999/1000000)⟩, ⟨358, true, (50739/500000)⟩, ⟨578, true, (63057/500000)⟩, ⟨38, true, (521/5000)⟩, ⟨468, true, (170661/500000)⟩, ⟨359, true, (179849/500000)⟩, ⟨279, true, (359119/1000000)⟩, ⟨259, true, (351757/1000000)⟩, ⟨35, true, (74249/100000)⟩, ⟨367, true, (32389/250000)⟩, ⟨237, true, (88523/500000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 22, 23, 26, 27, 28, 31, 32, 33, 34, 35, 37, 38, 39, 40, 46, 49, 50, 51, 52, 57, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [49, 21, 75, 38, 84, 36, 17], ⟨57, true, (378903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [50, 22, 76, 39, 83, 6, 82], ⟨67, true, (53161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [51, 23, 77, 40, 76, 16, 24], ⟨567, true, (6789/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [52, 24, 78, 41, 38, 36, 65], ⟨579, true, (175969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [51, 70, 77, 8, 39, 37, 64], ⟨569, true, (83521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 71, 78, 9, 39, 69, 14], ⟨679, true, (17063/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 34, 77, 10, 89, 24, 85], ⟨16, true, (132379/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [51, 33, 80, 81, 82, 8, 31], ⟨467, true, (105749/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (105749/1000000)⟩, ⟨16, true, (132379/1000000)⟩, ⟨679, true, (17063/125000)⟩, ⟨569, true, (83521/500000)⟩, ⟨579, true, (175969/1000000)⟩, ⟨567, true, (6789/40000)⟩, ⟨67, true, (53161/500000)⟩, ⟨57, true, (378903/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 31, 72, 29, 74, 16, 19], ⟨167, true, (12843/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [21, 19, 36, 76, 65, 60], ⟨17, false, (23591/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 47, 77, 95, 94, 92], ⟨27, true, (133731/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 8, 48, 78, 80, 74, 43], ⟨478, true, (26407/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 71, 0, 36, 28, 25, 89], ⟨237, true, (180509/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 72, 43, 23, 27, 79, 13], ⟨367, true, (130073/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 20, 44, 11, 50, 19, 45], ⟨37, true, (117003/500000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (148649/200000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (148649/200000)⟩, ⟨37, true, (117003/500000)⟩, ⟨367, true, (130073/1000000)⟩, ⟨237, true, (180509/1000000)⟩, ⟨478, true, (26407/200000)⟩, ⟨27, true, (133731/1000000)⟩, ⟨17, false, (23591/40000)⟩, ⟨167, true, (12843/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [14, 22], ⟨58, true, (44877/62500)⟩⟩, ⟨.polynomial 45, [2, 36, 38], ⟨34, true, (9927/20000)⟩⟩, ⟨.polynomial 69, [75, 17, 85], ⟨37, false, (25287/62500)⟩⟩, ⟨.polynomial 46, [24, 12, 85], ⟨13, true, (206461/500000)⟩⟩, ⟨.polynomial 48, [39, 45, 8], ⟨48, true, (22789/50000)⟩⟩, ⟨.polynomial 49, [102, 99, 28], ⟨49, true, (373487/1000000)⟩⟩, ⟨.polynomial 50, [9, 97, 43], ⟨234, true, (194639/500000)⟩⟩, ⟨.polynomial 52, [43, 94, 30], ⟨249, true, (46611/100000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (46611/100000)⟩, ⟨234, true, (194639/500000)⟩, ⟨49, true, (373487/1000000)⟩, ⟨48, true, (22789/50000)⟩, ⟨13, true, (206461/500000)⟩, ⟨37, false, (25287/62500)⟩, ⟨34, true, (9927/20000)⟩, ⟨58, true, (44877/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 54, [98, 95, 19], ⟨259, true, (176521/500000)⟩⟩, ⟨.polynomial 55, [98, 27, 16], ⟨127, true, (328111/1000000)⟩⟩, ⟨.polynomial 56, [28, 97, 20], ⟨279, true, (361871/1000000)⟩⟩, ⟨.polynomial 77, [48, 13, 19], ⟨346, true, (351591/1000000)⟩⟩, ⟨.polynomial 57, [95, 14, 25], ⟨356, true, (196399/500000)⟩⟩, ⟨.polynomial 58, [96, 93, 25], ⟨359, true, (361969/1000000)⟩⟩, ⟨.polynomial 59, [22, 18, 36], ⟨468, true, (85661/250000)⟩⟩, ⟨.polynomial 1, [116, 14, 115, 62, 88], ⟨28, true, (54677/500000)⟩⟩]
def state40 : List Endpoint := [⟨28, true, (54677/500000)⟩, ⟨468, true, (85661/250000)⟩, ⟨359, true, (361969/1000000)⟩, ⟨356, true, (196399/500000)⟩, ⟨346, true, (351591/1000000)⟩, ⟨279, true, (361871/1000000)⟩, ⟨127, true, (328111/1000000)⟩, ⟨259, true, (176521/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨28, true, (54677/500000)⟩, ⟨468, true, (85661/250000)⟩, ⟨359, true, (361969/1000000)⟩, ⟨356, true, (196399/500000)⟩, ⟨346, true, (351591/1000000)⟩, ⟨279, true, (361871/1000000)⟩, ⟨127, true, (328111/1000000)⟩, ⟨259, true, (176521/500000)⟩, ⟨249, true, (46611/100000)⟩, ⟨234, true, (194639/500000)⟩, ⟨49, true, (373487/1000000)⟩, ⟨48, true, (22789/50000)⟩, ⟨13, true, (206461/500000)⟩, ⟨37, false, (25287/62500)⟩, ⟨34, true, (9927/20000)⟩, ⟨58, true, (44877/62500)⟩, ⟨35, true, (148649/200000)⟩, ⟨37, true, (117003/500000)⟩, ⟨367, true, (130073/1000000)⟩, ⟨237, true, (180509/1000000)⟩, ⟨478, true, (26407/200000)⟩, ⟨27, true, (133731/1000000)⟩, ⟨17, false, (23591/40000)⟩, ⟨167, true, (12843/125000)⟩, ⟨16, true, (132379/1000000)⟩, ⟨67, true, (53161/500000)⟩, ⟨57, true, (378903/1000000)⟩, ⟨356, false, (147903/250000)⟩, ⟨678, true, (5243/50000)⟩, ⟨169, true, (49027/500000)⟩, ⟨123, true, (77163/200000)⟩, ⟨258, true, (478367/1000000)⟩, ⟨45, true, (81591/200000)⟩, ⟨78, true, (17717/100000)⟩, ⟨358, true, (50739/500000)⟩, ⟨578, true, (63057/500000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 30, 31, 35, 38, 43, 45, 47, 49, 57, 61, 62, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 2, [14, 76, 16, 77, 51], ⟨36, true, (46989/250000)⟩⟩, ⟨.polynomial 3, [78, 16, 12, 77, 52], ⟨68, true, (177981/1000000)⟩⟩, ⟨.polynomial 4, [83, 36, 18, 75, 46], ⟨38, true, (104329/1000000)⟩⟩, ⟨.polynomial 6, [33, 68, 76, 69, 48], ⟨138, true, (17013/125000)⟩⟩, ⟨.polynomial 71, [20, 63, 36, 38, 50], ⟨345, true, (126093/1000000)⟩⟩, ⟨.polynomial 78, [37, 40, 31, 64, 51], ⟨457, true, (98901/1000000)⟩⟩, ⟨.polynomial 8, [18, 62, 81, 70, 53], ⟨139, true, (28191/200000)⟩⟩, ⟨.polynomial 73, [33, 68, 40, 70, 20], ⟨578, true, (127819/1000000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (127819/1000000)⟩, ⟨139, true, (28191/200000)⟩, ⟨457, true, (98901/1000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨138, true, (17013/125000)⟩, ⟨38, true, (104329/1000000)⟩, ⟨68, true, (177981/1000000)⟩, ⟨36, true, (46989/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 10, [5, 67, 23, 73, 57], ⟨358, true, (1587/15625)⟩⟩, ⟨.polynomial 12, [71, 19, 38, 23, 2, 86, 59], ⟨369, true, (32043/250000)⟩⟩, ⟨.polynomial 15, [65, 19, 71, 82, 6, 81, 51], ⟨137, true, (3133/20000)⟩⟩, ⟨.polynomial 61, [6, 32, 43, 30, 27, 82, 65], ⟨257, true, (9749/50000)⟩⟩, ⟨.polynomial 79, [78, 79, 74, 20, 16, 80, 54], ⟨146, true, (43159/250000)⟩⟩, ⟨.polynomial 17, [77, 80, 75, 20, 16, 81, 55], ⟨156, true, (20583/125000)⟩⟩, ⟨.polynomial 62, [39, 5, 42, 30, 12, 77, 41], ⟨78, true, (177967/1000000)⟩⟩, ⟨.polynomial 19, [87, 78, 21, 10, 86, 79, 59], ⟨147, true, (99953/500000)⟩⟩]
def state42 : List Endpoint := [⟨147, true, (99953/500000)⟩, ⟨78, true, (177967/1000000)⟩, ⟨156, true, (20583/125000)⟩, ⟨146, true, (43159/250000)⟩, ⟨257, true, (9749/50000)⟩, ⟨137, true, (3133/20000)⟩, ⟨369, true, (32043/250000)⟩, ⟨358, true, (1587/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [87, 18, 21, 11, 24, 79, 60], ⟨479, true, (20359/125000)⟩⟩, ⟨.polynomial 22, [49, 79, 93, 83, 94, 81, 69], ⟨456, true, (110997/500000)⟩⟩, ⟨.polynomial 23, [94, 7, 43, 82, 44, 80, 70], ⟨567, true, (42523/250000)⟩⟩, ⟨.polynomial 63, [51, 80, 78, 36, 30, 82, 65], ⟨347, true, (4659/40000)⟩⟩, ⟨.polynomial 64, [100, 21, 51, 97, 20, 2, 66], ⟨246, true, (187521/1000000)⟩⟩, ⟨.polynomial 26, [102, 15, 37, 92, 101, 1, 65], ⟨47, true, (4599/31250)⟩⟩, ⟨.polynomial 29, [31, 77, 94, 83, 52, 42, 61], ⟨278, true, (80817/500000)⟩⟩, ⟨.polynomial 65, [40, 1, 3], ⟨34, true, (497649/1000000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (497649/1000000)⟩, ⟨278, true, (80817/500000)⟩, ⟨47, true, (4599/31250)⟩, ⟨246, true, (187521/1000000)⟩, ⟨347, true, (4659/40000)⟩, ⟨567, true, (42523/250000)⟩, ⟨456, true, (110997/500000)⟩, ⟨479, true, (20359/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [23, 48, 86], ⟨13, true, (82667/200000)⟩⟩, ⟨.polynomial 31, [102, 101, 7], ⟨45, true, (203997/500000)⟩⟩, ⟨.polynomial 74, [103, 50, 13], ⟨14, true, (79603/200000)⟩⟩, ⟨.polynomial 34, [46, 98, 7], ⟨234, true, (12187/31250)⟩⟩, ⟨.polynomial 35, [47, 16, 91], ⟨235, true, (468489/1000000)⟩⟩, ⟨.polynomial 75, [17, 6, 21], ⟨258, true, (484433/1000000)⟩⟩, ⟨.polynomial 39, [10, 90, 13], ⟨349, true, (372347/1000000)⟩⟩, ⟨.polynomial 40, [94, 49, 12], ⟨356, true, (78633/200000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (78633/200000)⟩, ⟨349, true, (372347/1000000)⟩, ⟨258, true, (484433/1000000)⟩, ⟨235, true, (468489/1000000)⟩, ⟨234, true, (12187/31250)⟩, ⟨14, true, (79603/200000)⟩, ⟨45, true, (203997/500000)⟩, ⟨13, true, (82667/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [5, 83], ⟨15, true, (79691/500000)⟩⟩, ⟨.polynomial 68, [5], ⟨123, true, (12187/31250)⟩⟩, ⟨.polynomial 76, [29], ⟨135, false, (873907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 3, 111, 34, 110, 28, 91], ⟨169, true, (12261/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 99, 62, 53, 3, 100], ⟨157, true, (67709/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 100, 63, 54, 112, 30, 93], ⟨179, true, (11373/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [90, 100, 62, 37, 48, 7, 95], ⟨469, true, (94277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 101, 63, 38, 24, 100, 94], ⟨678, true, (26243/250000)⟩⟩]
def state45 : List Endpoint := [⟨678, true, (26243/250000)⟩, ⟨469, true, (94277/500000)⟩, ⟨179, true, (11373/100000)⟩, ⟨157, true, (67709/250000)⟩, ⟨169, true, (12261/125000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨123, true, (12187/31250)⟩, ⟨15, true, (79691/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨678, true, (26243/250000)⟩, ⟨469, true, (94277/500000)⟩, ⟨179, true, (11373/100000)⟩, ⟨157, true, (67709/250000)⟩, ⟨169, true, (12261/125000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨123, true, (12187/31250)⟩, ⟨356, true, (78633/200000)⟩, ⟨258, true, (484433/1000000)⟩, ⟨235, true, (468489/1000000)⟩, ⟨234, true, (12187/31250)⟩, ⟨45, true, (203997/500000)⟩, ⟨13, true, (82667/200000)⟩, ⟨34, true, (497649/1000000)⟩, ⟨47, true, (4599/31250)⟩, ⟨246, true, (187521/1000000)⟩, ⟨347, true, (4659/40000)⟩, ⟨456, true, (110997/500000)⟩, ⟨479, true, (20359/125000)⟩, ⟨147, true, (99953/500000)⟩, ⟨78, true, (177967/1000000)⟩, ⟨156, true, (20583/125000)⟩, ⟨146, true, (43159/250000)⟩, ⟨137, true, (3133/20000)⟩, ⟨369, true, (32043/250000)⟩, ⟨358, true, (1587/15625)⟩, ⟨578, true, (127819/1000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨138, true, (17013/125000)⟩, ⟨38, true, (104329/1000000)⟩, ⟨468, true, (85661/250000)⟩, ⟨359, true, (361969/1000000)⟩, ⟨279, true, (361871/1000000)⟩, ⟨259, true, (176521/500000)⟩, ⟨35, true, (148649/200000)⟩, ⟨367, true, (130073/1000000)⟩, ⟨237, true, (180509/1000000)⟩, ⟨27, true, (133731/1000000)⟩, ⟨17, false, (23591/40000)⟩, ⟨167, true, (12843/125000)⟩, ⟨16, true, (132379/1000000)⟩, ⟨67, true, (53161/500000)⟩, ⟨57, true, (378903/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 36, 37, 41, 42, 45, 47, 56, 58, 59, 61, 62, 63, 64, 65, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [58, 17, 83, 84, 13, 34], ⟨36, true, (188153/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 18, 84, 85, 89, 11, 10], ⟨236, true, (38993/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [60, 19, 85, 86, 62, 29], ⟨356, false, (23663/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [58, 4, 84, 87, 40, 81, 35], ⟨267, true, (33211/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [57, 30, 24, 46, 15, 70], ⟨457, true, (99701/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [43, 44, 46, 45, 34, 33, 73], ⟨368, true, (12843/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 22, 84, 42, 93, 40, 17], ⟨57, true, (379697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [59, 23, 85, 43, 92, 6, 91], ⟨67, true, (13301/125000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (13301/125000)⟩, ⟨57, true, (379697/1000000)⟩, ⟨368, true, (12843/125000)⟩, ⟨457, true, (99701/1000000)⟩, ⟨267, true, (33211/250000)⟩, ⟨356, false, (23663/40000)⟩, ⟨236, true, (38993/200000)⟩, ⟨36, true, (188153/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 24, 86, 44, 85, 15, 25], ⟨567, true, (10661/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [61, 25, 87, 45, 42, 40, 74], ⟨579, true, (176793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 79, 86, 8, 43, 41, 73], ⟨569, true, (167543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 80, 87, 9, 43, 78, 13], ⟨679, true, (13701/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 36, 86, 10, 98, 24, 94], ⟨16, true, (132563/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 34, 89, 90, 91, 8, 32], ⟨467, true, (105909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 32, 81, 30, 83, 36, 18], ⟨167, true, (51429/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 38, 85, 74, 69], ⟨17, false, (117951/200000)⟩⟩]
def state47 : List Endpoint := [⟨17, false, (117951/200000)⟩, ⟨167, true, (51429/500000)⟩, ⟨467, true, (105909/1000000)⟩, ⟨16, true, (132563/1000000)⟩, ⟨679, true, (13701/100000)⟩, ⟨569, true, (167543/1000000)⟩, ⟨579, true, (176793/1000000)⟩, ⟨567, true, (10661/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 51, 86, 104, 103, 101], ⟨27, true, (16737/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 8, 52, 87, 89, 83, 47], ⟨478, true, (26449/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 80, 44, 21, 27, 24, 98], ⟨237, true, (182023/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 81, 45, 22, 26, 88, 13], ⟨367, true, (65161/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 20, 46, 11, 54, 19, 49], ⟨37, true, (234707/1000000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (37179/50000)⟩⟩, ⟨.polynomial 44, [14, 22], ⟨58, true, (71823/100000)⟩⟩, ⟨.polynomial 45, [2, 37, 39], ⟨34, true, (9967/20000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (9967/20000)⟩, ⟨58, true, (71823/100000)⟩, ⟨35, true, (37179/50000)⟩, ⟨37, true, (234707/1000000)⟩, ⟨367, true, (65161/500000)⟩, ⟨237, true, (182023/1000000)⟩, ⟨478, true, (26449/200000)⟩, ⟨27, true, (16737/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨34, true, (9967/20000)⟩, ⟨58, true, (71823/100000)⟩, ⟨35, true, (37179/50000)⟩, ⟨37, true, (234707/1000000)⟩, ⟨367, true, (65161/500000)⟩, ⟨237, true, (182023/1000000)⟩, ⟨478, true, (26449/200000)⟩, ⟨27, true, (16737/125000)⟩, ⟨17, false, (117951/200000)⟩, ⟨167, true, (51429/500000)⟩, ⟨467, true, (105909/1000000)⟩, ⟨16, true, (132563/1000000)⟩, ⟨679, true, (13701/100000)⟩, ⟨569, true, (167543/1000000)⟩, ⟨579, true, (176793/1000000)⟩, ⟨567, true, (10661/62500)⟩, ⟨67, true, (13301/125000)⟩, ⟨57, true, (379697/1000000)⟩, ⟨267, true, (33211/250000)⟩, ⟨356, false, (23663/40000)⟩, ⟨36, true, (188153/1000000)⟩, ⟨678, true, (26243/250000)⟩, ⟨469, true, (94277/500000)⟩, ⟨169, true, (12261/125000)⟩, ⟨123, true, (12187/31250)⟩, ⟨258, true, (484433/1000000)⟩, ⟨45, true, (203997/500000)⟩, ⟨47, true, (4599/31250)⟩, ⟨246, true, (187521/1000000)⟩, ⟨347, true, (4659/40000)⟩, ⟨78, true, (177967/1000000)⟩, ⟨358, true, (1587/15625)⟩, ⟨578, true, (127819/1000000)⟩, ⟨38, true, (104329/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 28, 30, 32, 35, 38, 39, 40, 44, 49, 50, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [51, 17, 61], ⟨37, false, (201899/500000)⟩⟩, ⟨.polynomial 46, [21, 12, 61], ⟨13, true, (103429/250000)⟩⟩, ⟨.polynomial 48, [29, 32, 8], ⟨48, true, (22869/50000)⟩⟩, ⟨.polynomial 49, [78, 75, 25], ⟨49, true, (187277/500000)⟩⟩, ⟨.polynomial 50, [9, 73, 33], ⟨234, true, (195749/500000)⟩⟩, ⟨.polynomial 52, [33, 70, 27], ⟨249, true, (18763/40000)⟩⟩, ⟨.polynomial 54, [74, 71, 19], ⟨259, true, (353543/1000000)⟩⟩, ⟨.polynomial 55, [74, 25, 16], ⟨127, true, (164351/500000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (164351/500000)⟩, ⟨259, true, (353543/1000000)⟩, ⟨249, true, (18763/40000)⟩, ⟨234, true, (195749/500000)⟩, ⟨49, true, (187277/500000)⟩, ⟨48, true, (22869/50000)⟩, ⟨13, true, (103429/250000)⟩, ⟨37, false, (201899/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [26, 73, 20], ⟨279, true, (181427/500000)⟩⟩, ⟨.polynomial 77, [38, 13, 19], ⟨346, true, (176353/500000)⟩⟩, ⟨.polynomial 57, [71, 14, 25], ⟨356, true, (196949/500000)⟩⟩, ⟨.polynomial 58, [72, 69, 25], ⟨359, true, (362793/1000000)⟩⟩, ⟨.polynomial 59, [22, 18, 33], ⟨468, true, (171563/500000)⟩⟩, ⟨.polynomial 1, [92, 14, 91, 46, 64], ⟨28, true, (13677/125000)⟩⟩, ⟨.polynomial 2, [14, 88, 16, 89, 63], ⟨36, true, (18831/100000)⟩⟩, ⟨.polynomial 3, [90, 16, 12, 89, 64], ⟨68, true, (89127/500000)⟩⟩]
def state50 : List Endpoint := [⟨68, true, (89127/500000)⟩, ⟨36, true, (18831/100000)⟩, ⟨28, true, (13677/125000)⟩, ⟨468, true, (171563/500000)⟩, ⟨359, true, (362793/1000000)⟩, ⟨356, true, (196949/500000)⟩, ⟨346, true, (176353/500000)⟩, ⟨279, true, (181427/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 4, [95, 47, 18, 87, 58], ⟨38, true, (52191/500000)⟩⟩, ⟨.polynomial 6, [41, 80, 88, 81, 60], ⟨138, true, (34173/250000)⟩⟩, ⟨.polynomial 71, [20, 75, 44, 49, 62], ⟨345, true, (5047/40000)⟩⟩, ⟨.polynomial 78, [45, 51, 36, 76, 63], ⟨457, true, (19957/200000)⟩⟩, ⟨.polynomial 8, [18, 74, 93, 82, 65], ⟨139, true, (141067/1000000)⟩⟩, ⟨.polynomial 73, [38, 80, 51, 82, 20], ⟨578, true, (128437/1000000)⟩⟩, ⟨.polynomial 10, [5, 79, 23, 85, 69], ⟨358, true, (101599/1000000)⟩⟩, ⟨.polynomial 12, [83, 19, 46, 23, 2, 98, 71], ⟨369, true, (643/5000)⟩⟩]
def state51 : List Endpoint := [⟨369, true, (643/5000)⟩, ⟨358, true, (101599/1000000)⟩, ⟨578, true, (128437/1000000)⟩, ⟨139, true, (141067/1000000)⟩, ⟨457, true, (19957/200000)⟩, ⟨345, true, (5047/40000)⟩, ⟨138, true, (34173/250000)⟩, ⟨38, true, (52191/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 15, [77, 19, 83, 94, 6, 93, 63], ⟨137, true, (78523/500000)⟩⟩, ⟨.polynomial 61, [6, 32, 51, 30, 27, 94, 77], ⟨257, true, (9791/50000)⟩⟩, ⟨.polynomial 79, [90, 91, 86, 20, 16, 92, 66], ⟨146, true, (8657/50000)⟩⟩, ⟨.polynomial 17, [89, 92, 87, 20, 16, 93, 67], ⟨156, true, (82431/500000)⟩⟩, ⟨.polynomial 62, [44, 5, 49, 30, 12, 89, 47], ⟨78, true, (89121/500000)⟩⟩, ⟨.polynomial 19, [99, 90, 21, 10, 98, 91, 71], ⟨147, true, (200041/1000000)⟩⟩, ⟨.polynomial 20, [99, 18, 21, 11, 24, 91, 72], ⟨479, true, (20443/125000)⟩⟩, ⟨.polynomial 22, [57, 91, 105, 95, 106, 93, 81], ⟨456, true, (111/500)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (111/500)⟩, ⟨479, true, (20443/125000)⟩, ⟨147, true, (200041/1000000)⟩, ⟨78, true, (89121/500000)⟩, ⟨156, true, (82431/500000)⟩, ⟨146, true, (8657/50000)⟩, ⟨257, true, (9791/50000)⟩, ⟨137, true, (78523/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [58, 91, 89, 35, 29, 93, 76], ⟨347, true, (116723/1000000)⟩⟩, ⟨.polynomial 64, [111, 20, 58, 108, 19, 1, 77], ⟨246, true, (37667/200000)⟩⟩, ⟨.polynomial 26, [113, 14, 36, 103, 112, 1, 76], ⟨47, true, (14741/100000)⟩⟩, ⟨.polynomial 29, [30, 88, 105, 94, 59, 41, 72], ⟨278, true, (162591/1000000)⟩⟩, ⟨.polynomial 65, [39, 1, 3], ⟨34, true, (12471/25000)⟩⟩, ⟨.polynomial 30, [22, 48, 97], ⟨13, true, (413873/1000000)⟩⟩, ⟨.polynomial 31, [113, 112, 6], ⟨45, true, (51/125)⟩⟩, ⟨.polynomial 74, [114, 50, 12], ⟨14, true, (398703/1000000)⟩⟩]
def state53 : List Endpoint := [⟨14, true, (398703/1000000)⟩, ⟨45, true, (51/125)⟩, ⟨13, true, (413873/1000000)⟩, ⟨34, true, (12471/25000)⟩, ⟨278, true, (162591/1000000)⟩, ⟨47, true, (14741/100000)⟩, ⟨246, true, (37667/200000)⟩, ⟨347, true, (116723/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨14, true, (398703/1000000)⟩, ⟨45, true, (51/125)⟩, ⟨13, true, (413873/1000000)⟩, ⟨34, true, (12471/25000)⟩, ⟨278, true, (162591/1000000)⟩, ⟨47, true, (14741/100000)⟩, ⟨246, true, (37667/200000)⟩, ⟨347, true, (116723/1000000)⟩, ⟨456, true, (111/500)⟩, ⟨479, true, (20443/125000)⟩, ⟨147, true, (200041/1000000)⟩, ⟨78, true, (89121/500000)⟩, ⟨156, true, (82431/500000)⟩, ⟨146, true, (8657/50000)⟩, ⟨257, true, (9791/50000)⟩, ⟨137, true, (78523/500000)⟩, ⟨369, true, (643/5000)⟩, ⟨358, true, (101599/1000000)⟩, ⟨578, true, (128437/1000000)⟩, ⟨139, true, (141067/1000000)⟩, ⟨345, true, (5047/40000)⟩, ⟨138, true, (34173/250000)⟩, ⟨38, true, (52191/500000)⟩, ⟨36, true, (18831/100000)⟩, ⟨468, true, (171563/500000)⟩, ⟨359, true, (362793/1000000)⟩, ⟨356, true, (196949/500000)⟩, ⟨279, true, (181427/500000)⟩, ⟨259, true, (353543/1000000)⟩, ⟨49, true, (187277/500000)⟩, ⟨35, true, (37179/50000)⟩, ⟨37, true, (234707/1000000)⟩, ⟨367, true, (65161/500000)⟩, ⟨237, true, (182023/1000000)⟩, ⟨27, true, (16737/125000)⟩, ⟨17, false, (117951/200000)⟩, ⟨167, true, (51429/500000)⟩, ⟨16, true, (132563/1000000)⟩, ⟨67, true, (13301/125000)⟩, ⟨57, true, (379697/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 28, 29, 31, 33, 36, 42, 43, 44, 45, 47, 48, 49, 51, 56, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [33, 75, 7], ⟨234, true, (195873/500000)⟩⟩, ⟨.polynomial 35, [34, 15, 68], ⟨235, true, (470843/1000000)⟩⟩, ⟨.polynomial 75, [16, 6, 20], ⟨258, true, (7607/15625)⟩⟩, ⟨.polynomial 39, [10, 67, 12], ⟨349, true, (373267/1000000)⟩⟩, ⟨.polynomial 67, [4, 59], ⟨15, true, (79829/500000)⟩⟩, ⟨.polynomial 68, [4], ⟨123, true, (195873/500000)⟩⟩, ⟨.polynomial 76, [26], ⟨135, false, (34953/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 33, 87, 30, 86, 26, 67], ⟨169, true, (981/10000)⟩⟩]
def state54 : List Endpoint := [⟨169, true, (981/10000)⟩, ⟨135, false, (34953/40000)⟩, ⟨123, true, (195873/500000)⟩, ⟨15, true, (79829/500000)⟩, ⟨349, true, (373267/1000000)⟩, ⟨258, true, (7607/15625)⟩, ⟨235, true, (470843/1000000)⟩, ⟨234, true, (195873/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 75, 47, 39, 3, 76], ⟨157, true, (135699/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 76, 48, 40, 88, 28, 69], ⟨179, true, (56911/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [66, 76, 47, 33, 39, 6, 71], ⟨469, true, (188967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 77, 48, 34, 22, 76, 70], ⟨678, true, (105011/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [67, 20, 92, 93, 15, 42], ⟨36, true, (5887/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [68, 21, 93, 94, 98, 12, 11], ⟨236, true, (195589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 22, 94, 95, 71, 34], ⟨356, false, (295781/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [67, 4, 93, 96, 49, 90, 42], ⟨267, true, (66507/500000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (66507/500000)⟩, ⟨356, false, (295781/500000)⟩, ⟨236, true, (195589/1000000)⟩, ⟨36, true, (5887/31250)⟩, ⟨678, true, (105011/1000000)⟩, ⟨469, true, (188967/1000000)⟩, ⟨179, true, (56911/500000)⟩, ⟨157, true, (135699/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [66, 34, 27, 55, 17, 79], ⟨457, true, (100073/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [52, 53, 55, 54, 39, 38, 82], ⟨368, true, (25717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 25, 93, 51, 102, 48, 19], ⟨57, true, (190021/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 26, 94, 52, 101, 6, 100], ⟨67, true, (2661/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 27, 95, 53, 94, 46, 28], ⟨567, true, (170977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [70, 28, 96, 54, 49, 46, 83], ⟨579, true, (35419/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 88, 95, 8, 50, 47, 82], ⟨569, true, (16773/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 89, 96, 9, 50, 87, 13], ⟨679, true, (34299/250000)⟩⟩]
def state56 : List Endpoint := [⟨679, true, (34299/250000)⟩, ⟨569, true, (16773/100000)⟩, ⟨579, true, (35419/200000)⟩, ⟨567, true, (170977/1000000)⟩, ⟨67, true, (2661/25000)⟩, ⟨57, true, (190021/500000)⟩, ⟨368, true, (25717/250000)⟩, ⟨457, true, (100073/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 40, 95, 10, 107, 26, 103], ⟨16, true, (13263/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [69, 37, 98, 99, 100, 8, 35], ⟨467, true, (52983/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 35, 90, 33, 92, 39, 18], ⟨167, true, (102919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 42, 94, 83, 78], ⟨17, false, (147437/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 7, 60, 95, 113, 112, 110], ⟨27, true, (16747/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 8, 61, 96, 98, 92, 53], ⟨478, true, (66161/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [71, 89, 48, 21, 28, 24, 107], ⟨237, true, (182791/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 90, 49, 22, 57, 97, 13], ⟨367, true, (130453/1000000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (130453/1000000)⟩, ⟨237, true, (182791/1000000)⟩, ⟨478, true, (66161/500000)⟩, ⟨27, true, (16747/125000)⟩, ⟨17, false, (147437/250000)⟩, ⟨167, true, (102919/1000000)⟩, ⟨467, true, (52983/500000)⟩, ⟨16, true, (13263/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨367, true, (130453/1000000)⟩, ⟨237, true, (182791/1000000)⟩, ⟨478, true, (66161/500000)⟩, ⟨27, true, (16747/125000)⟩, ⟨17, false, (147437/250000)⟩, ⟨167, true, (102919/1000000)⟩, ⟨467, true, (52983/500000)⟩, ⟨16, true, (13263/100000)⟩, ⟨679, true, (34299/250000)⟩, ⟨569, true, (16773/100000)⟩, ⟨579, true, (35419/200000)⟩, ⟨567, true, (170977/1000000)⟩, ⟨67, true, (2661/25000)⟩, ⟨57, true, (190021/500000)⟩, ⟨267, true, (66507/500000)⟩, ⟨356, false, (295781/500000)⟩, ⟨36, true, (5887/31250)⟩, ⟨678, true, (105011/1000000)⟩, ⟨469, true, (188967/1000000)⟩, ⟨169, true, (981/10000)⟩, ⟨123, true, (195873/500000)⟩, ⟨258, true, (7607/15625)⟩, ⟨45, true, (51/125)⟩, ⟨47, true, (14741/100000)⟩, ⟨246, true, (37667/200000)⟩, ⟨347, true, (116723/1000000)⟩, ⟨78, true, (89121/500000)⟩, ⟨358, true, (101599/1000000)⟩, ⟨578, true, (128437/1000000)⟩, ⟨38, true, (52191/500000)⟩, ⟨35, true, (37179/50000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 24, 26, 29, 33, 37, 38, 39, 43, 49, 50, 54, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [31, 17, 28, 11, 30, 16, 29], ⟨37, true, (7343/31250)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (743743/1000000)⟩⟩, ⟨.polynomial 44, [14, 19], ⟨58, true, (718301/1000000)⟩⟩, ⟨.polynomial 45, [2, 26, 28], ⟨34, true, (499109/1000000)⟩⟩, ⟨.polynomial 69, [52, 17, 62], ⟨37, false, (403453/1000000)⟩⟩, ⟨.polynomial 46, [21, 12, 62], ⟨13, true, (207007/500000)⟩⟩, ⟨.polynomial 48, [29, 32, 8], ⟨48, true, (228987/500000)⟩⟩, ⟨.polynomial 49, [79, 76, 25], ⟨49, true, (374967/1000000)⟩⟩]
def state58 : List Endpoint := [⟨49, true, (374967/1000000)⟩, ⟨48, true, (228987/500000)⟩, ⟨13, true, (207007/500000)⟩, ⟨37, false, (403453/1000000)⟩, ⟨34, true, (499109/1000000)⟩, ⟨58, true, (718301/1000000)⟩, ⟨35, true, (743743/1000000)⟩, ⟨37, true, (7343/31250)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 50, [9, 74, 33], ⟨234, true, (196257/500000)⟩⟩, ⟨.polynomial 52, [33, 71, 27], ⟨249, true, (235151/500000)⟩⟩, ⟨.polynomial 54, [75, 72, 19], ⟨259, true, (35373/100000)⟩⟩, ⟨.polynomial 55, [75, 25, 16], ⟨127, true, (328933/1000000)⟩⟩, ⟨.polynomial 56, [26, 74, 20], ⟨279, true, (36321/100000)⟩⟩, ⟨.polynomial 77, [38, 13, 19], ⟨346, true, (176571/500000)⟩⟩, ⟨.polynomial 57, [72, 14, 25], ⟨356, true, (39443/100000)⟩⟩, ⟨.polynomial 58, [73, 70, 25], ⟨359, true, (72619/200000)⟩⟩]
def state59 : List Endpoint := [⟨359, true, (72619/200000)⟩, ⟨356, true, (39443/100000)⟩, ⟨346, true, (176571/500000)⟩, ⟨279, true, (36321/100000)⟩, ⟨127, true, (328933/1000000)⟩, ⟨259, true, (35373/100000)⟩, ⟨249, true, (235151/500000)⟩, ⟨234, true, (196257/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 59, [22, 18, 33], ⟨468, true, (343299/1000000)⟩⟩, ⟨.polynomial 1, [93, 14, 92, 46, 65], ⟨28, true, (109441/1000000)⟩⟩, ⟨.polynomial 2, [14, 89, 16, 90, 64], ⟨36, true, (3769/20000)⟩⟩, ⟨.polynomial 3, [91, 16, 12, 90, 65], ⟨68, true, (35671/200000)⟩⟩, ⟨.polynomial 4, [96, 47, 18, 88, 59], ⟨38, true, (52203/500000)⟩⟩, ⟨.polynomial 6, [41, 81, 89, 82, 61], ⟨138, true, (6847/50000)⟩⟩, ⟨.polynomial 71, [20, 76, 44, 49, 63], ⟨345, true, (126207/1000000)⟩⟩, ⟨.polynomial 78, [45, 51, 36, 77, 64], ⟨457, true, (10011/100000)⟩⟩]
def state60 : List Endpoint := [⟨457, true, (10011/100000)⟩, ⟨345, true, (126207/1000000)⟩, ⟨138, true, (6847/50000)⟩, ⟨38, true, (52203/500000)⟩, ⟨68, true, (35671/200000)⟩, ⟨36, true, (3769/20000)⟩, ⟨28, true, (109441/1000000)⟩, ⟨468, true, (343299/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 8, [18, 75, 94, 83, 66], ⟨139, true, (141109/1000000)⟩⟩, ⟨.polynomial 73, [38, 81, 51, 83, 20], ⟨578, true, (12869/100000)⟩⟩, ⟨.polynomial 10, [5, 80, 23, 86, 70], ⟨358, true, (10161/100000)⟩⟩, ⟨.polynomial 12, [84, 19, 46, 23, 2, 99, 72], ⟨369, true, (128763/1000000)⟩⟩, ⟨.polynomial 15, [78, 19, 84, 95, 6, 94, 64], ⟨137, true, (19653/125000)⟩⟩, ⟨.polynomial 61, [6, 32, 51, 30, 27, 95, 78], ⟨257, true, (2453/12500)⟩⟩, ⟨.polynomial 79, [91, 92, 87, 20, 16, 93, 67], ⟨146, true, (34669/200000)⟩⟩, ⟨.polynomial 17, [90, 93, 88, 20, 16, 94, 68], ⟨156, true, (164951/1000000)⟩⟩]
def state61 : List Endpoint := [⟨156, true, (164951/1000000)⟩, ⟨146, true, (34669/200000)⟩, ⟨257, true, (2453/12500)⟩, ⟨137, true, (19653/125000)⟩, ⟨369, true, (128763/1000000)⟩, ⟨358, true, (10161/100000)⟩, ⟨578, true, (12869/100000)⟩, ⟨139, true, (141109/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [44, 5, 49, 30, 12, 90, 47], ⟨78, true, (178347/1000000)⟩⟩, ⟨.polynomial 19, [100, 91, 21, 10, 99, 92, 72], ⟨147, true, (100047/500000)⟩⟩, ⟨.polynomial 20, [100, 18, 21, 11, 24, 92, 73], ⟨479, true, (5119/31250)⟩⟩, ⟨.polynomial 22, [57, 92, 106, 96, 107, 94, 82], ⟨456, true, (222001/1000000)⟩⟩, ⟨.polynomial 63, [58, 92, 90, 35, 29, 94, 77], ⟨347, true, (23363/200000)⟩⟩, ⟨.polynomial 64, [112, 20, 58, 109, 19, 1, 78], ⟨246, true, (188653/1000000)⟩⟩, ⟨.polynomial 26, [114, 14, 36, 104, 113, 1, 77], ⟨47, true, (29501/200000)⟩⟩, ⟨.polynomial 29, [30, 89, 106, 95, 59, 41, 73], ⟨278, true, (162999/1000000)⟩⟩]
def state62 : List Endpoint := [⟨278, true, (162999/1000000)⟩, ⟨47, true, (29501/200000)⟩, ⟨246, true, (188653/1000000)⟩, ⟨347, true, (23363/200000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨479, true, (5119/31250)⟩, ⟨147, true, (100047/500000)⟩, ⟨78, true, (178347/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨278, true, (162999/1000000)⟩, ⟨47, true, (29501/200000)⟩, ⟨246, true, (188653/1000000)⟩, ⟨347, true, (23363/200000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨479, true, (5119/31250)⟩, ⟨147, true, (100047/500000)⟩, ⟨78, true, (178347/1000000)⟩, ⟨156, true, (164951/1000000)⟩, ⟨146, true, (34669/200000)⟩, ⟨257, true, (2453/12500)⟩, ⟨137, true, (19653/125000)⟩, ⟨369, true, (128763/1000000)⟩, ⟨358, true, (10161/100000)⟩, ⟨578, true, (12869/100000)⟩, ⟨139, true, (141109/1000000)⟩, ⟨345, true, (126207/1000000)⟩, ⟨138, true, (6847/50000)⟩, ⟨38, true, (52203/500000)⟩, ⟨36, true, (3769/20000)⟩, ⟨468, true, (343299/1000000)⟩, ⟨359, true, (72619/200000)⟩, ⟨356, true, (39443/100000)⟩, ⟨279, true, (36321/100000)⟩, ⟨259, true, (35373/100000)⟩, ⟨49, true, (374967/1000000)⟩, ⟨35, true, (743743/1000000)⟩, ⟨37, true, (7343/31250)⟩, ⟨367, true, (130453/1000000)⟩, ⟨237, true, (182791/1000000)⟩, ⟨27, true, (16747/125000)⟩, ⟨17, false, (147437/250000)⟩, ⟨167, true, (102919/1000000)⟩, ⟨16, true, (13263/100000)⟩, ⟨67, true, (2661/25000)⟩, ⟨57, true, (190021/500000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 27, 29, 32, 38, 39, 40, 41, 43, 44, 45, 47, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [27, 1, 3], ⟨34, true, (15603/31250)⟩⟩, ⟨.polynomial 30, [20, 34, 63], ⟨13, true, (1294/3125)⟩⟩, ⟨.polynomial 31, [79, 78, 6], ⟨45, true, (408001/1000000)⟩⟩, ⟨.polynomial 74, [80, 36, 12], ⟨14, true, (15959/40000)⟩⟩, ⟨.polynomial 34, [33, 75, 7], ⟨234, true, (196303/500000)⟩⟩, ⟨.polynomial 35, [34, 15, 68], ⟨235, true, (472031/1000000)⟩⟩, ⟨.polynomial 75, [16, 6, 20], ⟨258, true, (487929/1000000)⟩⟩, ⟨.polynomial 39, [10, 67, 12], ⟨349, true, (373623/1000000)⟩⟩]
def state63 : List Endpoint := [⟨349, true, (373623/1000000)⟩, ⟨258, true, (487929/1000000)⟩, ⟨235, true, (472031/1000000)⟩, ⟨234, true, (196303/500000)⟩, ⟨14, true, (15959/40000)⟩, ⟨45, true, (408001/1000000)⟩, ⟨13, true, (1294/3125)⟩, ⟨34, true, (15603/31250)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [4, 59], ⟨15, true, (159767/1000000)⟩⟩, ⟨.polynomial 68, [4], ⟨123, true, (196303/500000)⟩⟩, ⟨.polynomial 76, [26], ⟨135, false, (873793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 33, 87, 30, 86, 26, 67], ⟨169, true, (12263/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 75, 47, 39, 3, 76], ⟨157, true, (6791/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 76, 48, 40, 88, 28, 69], ⟨179, true, (113859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [66, 76, 47, 33, 39, 6, 71], ⟨469, true, (1513/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 77, 48, 34, 22, 76, 70], ⟨678, true, (52513/500000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (52513/500000)⟩, ⟨469, true, (1513/8000)⟩, ⟨179, true, (113859/1000000)⟩, ⟨157, true, (6791/25000)⟩, ⟨169, true, (12263/125000)⟩, ⟨135, false, (873793/1000000)⟩, ⟨123, true, (196303/500000)⟩, ⟨15, true, (159767/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [67, 20, 92, 93, 15, 42], ⟨36, true, (94239/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [68, 21, 93, 94, 98, 12, 11], ⟨236, true, (195899/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 22, 94, 95, 71, 34], ⟨356, false, (591557/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [67, 4, 93, 96, 49, 90, 42], ⟨267, true, (133081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [66, 34, 27, 55, 17, 79], ⟨457, true, (25057/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [52, 53, 55, 54, 39, 38, 82], ⟨368, true, (2573/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 25, 93, 51, 102, 48, 19], ⟨57, true, (76043/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 26, 94, 52, 101, 6, 100], ⟨67, true, (106453/1000000)⟩⟩]
def state65 : List Endpoint := [⟨67, true, (106453/1000000)⟩, ⟨57, true, (76043/200000)⟩, ⟨368, true, (2573/25000)⟩, ⟨457, true, (25057/250000)⟩, ⟨267, true, (133081/1000000)⟩, ⟨356, false, (591557/1000000)⟩, ⟨236, true, (195899/1000000)⟩, ⟨36, true, (94239/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 27, 95, 53, 94, 46, 28], ⟨567, true, (171203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [70, 28, 96, 54, 49, 46, 83], ⟨579, true, (177207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 88, 95, 8, 50, 47, 82], ⟨569, true, (167799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 89, 96, 9, 50, 87, 13], ⟨679, true, (137267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 40, 95, 10, 107, 26, 103], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [69, 37, 98, 99, 100, 8, 35], ⟨467, true, (10599/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 35, 90, 33, 92, 39, 18], ⟨167, true, (3217/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [20, 18, 42, 94, 83, 78], ⟨17, false, (294873/500000)⟩⟩]
def state66 : List Endpoint := [⟨17, false, (294873/500000)⟩, ⟨167, true, (3217/31250)⟩, ⟨467, true, (10599/100000)⟩, ⟨16, true, (26531/200000)⟩, ⟨679, true, (137267/1000000)⟩, ⟨569, true, (167799/1000000)⟩, ⟨579, true, (177207/1000000)⟩, ⟨567, true, (171203/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨17, false, (294873/500000)⟩, ⟨167, true, (3217/31250)⟩, ⟨467, true, (10599/100000)⟩, ⟨16, true, (26531/200000)⟩, ⟨679, true, (137267/1000000)⟩, ⟨569, true, (167799/1000000)⟩, ⟨579, true, (177207/1000000)⟩, ⟨567, true, (171203/1000000)⟩, ⟨67, true, (106453/1000000)⟩, ⟨57, true, (76043/200000)⟩, ⟨368, true, (2573/25000)⟩, ⟨267, true, (133081/1000000)⟩, ⟨356, false, (591557/1000000)⟩, ⟨36, true, (94239/500000)⟩, ⟨678, true, (52513/500000)⟩, ⟨469, true, (1513/8000)⟩, ⟨157, true, (6791/25000)⟩, ⟨169, true, (12263/125000)⟩, ⟨123, true, (196303/500000)⟩, ⟨258, true, (487929/1000000)⟩, ⟨235, true, (472031/1000000)⟩, ⟨45, true, (408001/1000000)⟩, ⟨47, true, (29501/200000)⟩, ⟨246, true, (188653/1000000)⟩, ⟨347, true, (23363/200000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨78, true, (178347/1000000)⟩, ⟨358, true, (10161/100000)⟩, ⟨578, true, (12869/100000)⟩, ⟨38, true, (52203/500000)⟩, ⟨468, true, (343299/1000000)⟩, ⟨356, true, (39443/100000)⟩, ⟨35, true, (743743/1000000)⟩, ⟨367, true, (130453/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22, 25, 26, 29, 33, 34, 35, 36, 39, 45, 46, 50, 52, 54, 58, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [12, 7, 33, 61, 79, 78, 76], ⟨27, true, (134017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 34, 62, 64, 58, 31], ⟨478, true, (2647/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [37, 55, 30, 18, 22, 20, 73], ⟨237, true, (91577/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 56, 31, 19, 34, 63, 13], ⟨367, true, (130533/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [38, 18, 32, 11, 36, 17, 33], ⟨37, true, (58773/250000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (185959/250000)⟩⟩, ⟨.polynomial 44, [14, 20], ⟨58, true, (718329/1000000)⟩⟩, ⟨.polynomial 45, [2, 29, 31], ⟨34, true, (124853/250000)⟩⟩]
def state67 : List Endpoint := [⟨34, true, (124853/250000)⟩, ⟨58, true, (718329/1000000)⟩, ⟨35, true, (185959/250000)⟩, ⟨37, true, (58773/250000)⟩, ⟨367, true, (130533/1000000)⟩, ⟨237, true, (91577/500000)⟩, ⟨478, true, (2647/20000)⟩, ⟨27, true, (134017/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 69, [59, 17, 69], ⟨37, false, (5041/12500)⟩⟩, ⟨.polynomial 46, [22, 12, 69], ⟨13, true, (414133/1000000)⟩⟩, ⟨.polynomial 48, [32, 36, 8], ⟨48, true, (229101/500000)⟩⟩, ⟨.polynomial 49, [86, 83, 26], ⟨49, true, (3001/8000)⟩⟩, ⟨.polynomial 50, [9, 81, 36], ⟨234, true, (392969/1000000)⟩⟩, ⟨.polynomial 52, [36, 78, 28], ⟨249, true, (235389/500000)⟩⟩, ⟨.polynomial 54, [82, 79, 19], ⟨259, true, (353799/1000000)⟩⟩, ⟨.polynomial 55, [82, 26, 16], ⟨127, true, (13161/40000)⟩⟩]
def state68 : List Endpoint := [⟨127, true, (13161/40000)⟩, ⟨259, true, (353799/1000000)⟩, ⟨249, true, (235389/500000)⟩, ⟨234, true, (392969/1000000)⟩, ⟨49, true, (3001/8000)⟩, ⟨48, true, (229101/500000)⟩, ⟨13, true, (414133/1000000)⟩, ⟨37, false, (5041/12500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 56, [27, 81, 20], ⟨279, true, (90837/250000)⟩⟩, ⟨.polynomial 77, [41, 13, 19], ⟨346, true, (176669/500000)⟩⟩, ⟨.polynomial 57, [79, 14, 25], ⟨356, true, (24671/62500)⟩⟩, ⟨.polynomial 58, [80, 77, 25], ⟨359, true, (363207/1000000)⟩⟩, ⟨.polynomial 59, [22, 18, 34], ⟨468, true, (171683/500000)⟩⟩, ⟨.polynomial 1, [100, 14, 99, 50, 72], ⟨28, true, (109451/1000000)⟩⟩, ⟨.polynomial 2, [14, 96, 16, 97, 71], ⟨36, true, (18851/100000)⟩⟩, ⟨.polynomial 3, [98, 16, 12, 97, 72], ⟨68, true, (89197/500000)⟩⟩]
def state69 : List Endpoint := [⟨68, true, (89197/500000)⟩, ⟨36, true, (18851/100000)⟩, ⟨28, true, (109451/1000000)⟩, ⟨468, true, (171683/500000)⟩, ⟨359, true, (363207/1000000)⟩, ⟨356, true, (24671/62500)⟩, ⟨346, true, (176669/500000)⟩, ⟨279, true, (90837/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 4, [103, 51, 18, 95, 66], ⟨38, true, (104419/1000000)⟩⟩, ⟨.polynomial 6, [43, 88, 96, 89, 68], ⟨138, true, (137061/1000000)⟩⟩, ⟨.polynomial 71, [20, 83, 47, 53, 70], ⟨345, true, (126223/1000000)⟩⟩, ⟨.polynomial 78, [48, 55, 36, 84, 71], ⟨457, true, (50123/500000)⟩⟩, ⟨.polynomial 8, [18, 82, 101, 90, 73], ⟨139, true, (70563/500000)⟩⟩, ⟨.polynomial 73, [38, 88, 55, 90, 20], ⟨578, true, (128809/1000000)⟩⟩, ⟨.polynomial 10, [5, 87, 23, 93, 77], ⟨358, true, (20323/200000)⟩⟩, ⟨.polynomial 12, [91, 19, 48, 23, 2, 106, 79], ⟨369, true, (128827/1000000)⟩⟩]
def state70 : List Endpoint := [⟨369, true, (128827/1000000)⟩, ⟨358, true, (20323/200000)⟩, ⟨578, true, (128809/1000000)⟩, ⟨139, true, (70563/500000)⟩, ⟨457, true, (50123/500000)⟩, ⟨345, true, (126223/1000000)⟩, ⟨138, true, (137061/1000000)⟩, ⟨38, true, (104419/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 15, [85, 19, 91, 102, 6, 101, 71], ⟨137, true, (31461/200000)⟩⟩, ⟨.polynomial 61, [6, 32, 54, 30, 27, 102, 85], ⟨257, true, (4911/25000)⟩⟩, ⟨.polynomial 79, [98, 99, 94, 20, 16, 100, 74], ⟨146, true, (43357/250000)⟩⟩, ⟨.polynomial 17, [97, 100, 95, 20, 16, 101, 75], ⟨156, true, (164997/1000000)⟩⟩, ⟨.polynomial 62, [44, 5, 50, 30, 12, 97, 48], ⟨78, true, (178393/1000000)⟩⟩, ⟨.polynomial 19, [107, 98, 21, 10, 106, 99, 79], ⟨147, true, (50029/250000)⟩⟩, ⟨.polynomial 20, [107, 18, 21, 11, 24, 99, 80], ⟨479, true, (163911/1000000)⟩⟩, ⟨.polynomial 63, [60, 98, 96, 34, 28, 100, 83], ⟨347, true, (29213/250000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (29213/250000)⟩, ⟨479, true, (163911/1000000)⟩, ⟨147, true, (50029/250000)⟩, ⟨78, true, (178393/1000000)⟩, ⟨156, true, (164997/1000000)⟩, ⟨146, true, (43357/250000)⟩, ⟨257, true, (4911/25000)⟩, ⟨137, true, (31461/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨347, true, (29213/250000)⟩, ⟨479, true, (163911/1000000)⟩, ⟨147, true, (50029/250000)⟩, ⟨78, true, (178393/1000000)⟩, ⟨156, true, (164997/1000000)⟩, ⟨146, true, (43357/250000)⟩, ⟨257, true, (4911/25000)⟩, ⟨137, true, (31461/200000)⟩, ⟨369, true, (128827/1000000)⟩, ⟨358, true, (20323/200000)⟩, ⟨578, true, (128809/1000000)⟩, ⟨139, true, (70563/500000)⟩, ⟨457, true, (50123/500000)⟩, ⟨345, true, (126223/1000000)⟩, ⟨138, true, (137061/1000000)⟩, ⟨38, true, (104419/1000000)⟩, ⟨36, true, (18851/100000)⟩, ⟨28, true, (109451/1000000)⟩, ⟨468, true, (171683/500000)⟩, ⟨359, true, (363207/1000000)⟩, ⟨356, true, (24671/62500)⟩, ⟨279, true, (90837/250000)⟩, ⟨259, true, (353799/1000000)⟩, ⟨234, true, (392969/1000000)⟩, ⟨49, true, (3001/8000)⟩, ⟨35, true, (185959/250000)⟩, ⟨37, true, (58773/250000)⟩, ⟨367, true, (130533/1000000)⟩, ⟨237, true, (91577/500000)⟩, ⟨478, true, (2647/20000)⟩, ⟨27, true, (134017/1000000)⟩, ⟨17, false, (294873/500000)⟩, ⟨167, true, (3217/31250)⟩, ⟨16, true, (26531/200000)⟩, ⟨67, true, (106453/1000000)⟩, ⟨57, true, (76043/200000)⟩, ⟨123, true, (196303/500000)⟩, ⟨258, true, (487929/1000000)⟩, ⟨45, true, (408001/1000000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 27, 28, 34, 35, 36, 37, 38, 39, 40, 41, 43, 48, 49, 58, 59, 61, 65, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [83, 18, 37, 80, 17, 39, 49], ⟨246, true, (188791/1000000)⟩⟩, ⟨.polynomial 26, [85, 13, 26, 75, 84, 1, 48], ⟨47, true, (147547/1000000)⟩⟩, ⟨.polynomial 29, [25, 60, 77, 66, 38, 31, 45], ⟨278, true, (163189/1000000)⟩⟩, ⟨.polynomial 65, [29, 1, 3], ⟨34, true, (499491/1000000)⟩⟩, ⟨.polynomial 30, [20, 37, 69], ⟨13, true, (82833/200000)⟩⟩, ⟨.polynomial 74, [85, 38, 10], ⟨14, true, (399083/1000000)⟩⟩, ⟨.polynomial 34, [34, 80, 6], ⟨234, true, (196503/500000)⟩⟩, ⟨.polynomial 35, [35, 13, 73], ⟨235, true, (236297/500000)⟩⟩]
def state72 : List Endpoint := [⟨235, true, (236297/500000)⟩, ⟨234, true, (196503/500000)⟩, ⟨14, true, (399083/1000000)⟩, ⟨13, true, (82833/200000)⟩, ⟨34, true, (499491/1000000)⟩, ⟨278, true, (163189/1000000)⟩, ⟨47, true, (147547/1000000)⟩, ⟨246, true, (188791/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [14, 5, 18], ⟨258, true, (244219/500000)⟩⟩, ⟨.polynomial 39, [9, 72, 10], ⟨349, true, (373763/1000000)⟩⟩, ⟨.polynomial 67, [4, 64], ⟨15, true, (15981/100000)⟩⟩, ⟨.polynomial 68, [4], ⟨123, true, (196503/500000)⟩⟩, ⟨.polynomial 76, [25], ⟨135, false, (873777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 33, 92, 29, 91, 24, 72], ⟨169, true, (49053/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 80, 49, 40, 3, 81], ⟨157, true, (271761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 81, 50, 41, 93, 26, 74], ⟨179, true, (28469/250000)⟩⟩]
def state73 : List Endpoint := [⟨179, true, (28469/250000)⟩, ⟨157, true, (271761/1000000)⟩, ⟨169, true, (49053/500000)⟩, ⟨135, false, (873777/1000000)⟩, ⟨123, true, (196503/500000)⟩, ⟨15, true, (15981/100000)⟩, ⟨349, true, (373763/1000000)⟩, ⟨258, true, (244219/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [71, 81, 49, 32, 40, 6, 76], ⟨469, true, (94593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 82, 50, 33, 20, 81, 75], ⟨678, true, (13129/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [72, 57, 97, 98, 14, 43], ⟨36, true, (94261/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [73, 58, 98, 99, 103, 12, 11], ⟨236, true, (39209/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [74, 59, 99, 100, 76, 33], ⟨356, false, (118311/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [72, 4, 98, 101, 51, 95, 42], ⟨267, true, (133109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [71, 32, 25, 57, 60, 84], ⟨457, true, (50151/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [54, 55, 57, 56, 38, 37, 87], ⟨368, true, (51473/500000)⟩⟩]
def state74 : List Endpoint := [⟨368, true, (51473/500000)⟩, ⟨457, true, (50151/500000)⟩, ⟨267, true, (133109/1000000)⟩, ⟨356, false, (118311/200000)⟩, ⟨236, true, (39209/200000)⟩, ⟨36, true, (94261/500000)⟩, ⟨678, true, (13129/125000)⟩, ⟨469, true, (94593/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 24, 98, 52, 107, 49, 62], ⟨57, true, (380299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [73, 25, 99, 53, 106, 6, 105], ⟨67, true, (5323/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [74, 26, 100, 54, 99, 46, 65], ⟨567, true, (171317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [75, 27, 101, 55, 49, 46, 88], ⟨579, true, (709/4000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [74, 93, 100, 8, 50, 47, 87], ⟨569, true, (10489/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 94, 101, 9, 50, 92, 13], ⟨679, true, (8581/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [75, 38, 100, 10, 112, 25, 108], ⟨16, true, (66333/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [75, 35, 103, 104, 105, 8, 33], ⟨467, true, (106001/1000000)⟩⟩]
def state75 : List Endpoint := [⟨467, true, (106001/1000000)⟩, ⟨16, true, (66333/500000)⟩, ⟨679, true, (8581/62500)⟩, ⟨569, true, (10489/62500)⟩, ⟨579, true, (709/4000)⟩, ⟨567, true, (171317/1000000)⟩, ⟨67, true, (5323/50000)⟩, ⟨57, true, (380299/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨467, true, (106001/1000000)⟩, ⟨16, true, (66333/500000)⟩, ⟨679, true, (8581/62500)⟩, ⟨569, true, (10489/62500)⟩, ⟨579, true, (709/4000)⟩, ⟨567, true, (171317/1000000)⟩, ⟨67, true, (5323/50000)⟩, ⟨57, true, (380299/1000000)⟩, ⟨368, true, (51473/500000)⟩, ⟨267, true, (133109/1000000)⟩, ⟨356, false, (118311/200000)⟩, ⟨36, true, (94261/500000)⟩, ⟨678, true, (13129/125000)⟩, ⟨469, true, (94593/500000)⟩, ⟨157, true, (271761/1000000)⟩, ⟨169, true, (49053/500000)⟩, ⟨135, false, (873777/1000000)⟩, ⟨123, true, (196503/500000)⟩, ⟨258, true, (244219/500000)⟩, ⟨235, true, (236297/500000)⟩, ⟨47, true, (147547/1000000)⟩, ⟨246, true, (188791/1000000)⟩, ⟨347, true, (29213/250000)⟩, ⟨479, true, (163911/1000000)⟩, ⟨78, true, (178393/1000000)⟩, ⟨146, true, (43357/250000)⟩, ⟨137, true, (31461/200000)⟩, ⟨358, true, (20323/200000)⟩, ⟨578, true, (128809/1000000)⟩, ⟨38, true, (104419/1000000)⟩, ⟨468, true, (171683/500000)⟩, ⟨356, true, (24671/62500)⟩, ⟨35, true, (185959/250000)⟩, ⟨367, true, (130533/1000000)⟩, ⟨45, true, (408001/1000000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 23, 24, 30, 31, 32, 33, 35, 37, 39, 41, 42, 47, 50, 52, 57, 59, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 23, 58, 22, 60, 25, 15], ⟨167, true, (51477/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, false⟩, [17, 15, 27, 62, 51, 46], ⟨17, false, (36859/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [12, 7, 35, 63, 80, 79, 78], ⟨27, true, (67021/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 8, 36, 64, 66, 60, 33], ⟨478, true, (3309/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [41, 57, 32, 18, 23, 21, 75], ⟨237, true, (45831/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 58, 33, 19, 36, 65, 13], ⟨367, true, (65289/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 18, 34, 11, 38, 17, 35], ⟨37, true, (58787/250000)⟩⟩, ⟨.polynomial 43, [13, 1], ⟨35, true, (46493/62500)⟩⟩]
def state76 : List Endpoint := [⟨35, true, (46493/62500)⟩, ⟨37, true, (58787/250000)⟩, ⟨367, true, (65289/500000)⟩, ⟨237, true, (45831/250000)⟩, ⟨478, true, (3309/25000)⟩, ⟨27, true, (67021/500000)⟩, ⟨17, false, (36859/62500)⟩, ⟨167, true, (51477/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 44, [14, 20], ⟨58, true, (359171/500000)⟩⟩, ⟨.polynomial 45, [2, 29, 31], ⟨34, true, (499547/1000000)⟩⟩, ⟨.polynomial 69, [61, 17, 71], ⟨37, false, (100799/250000)⟩⟩, ⟨.polynomial 46, [22, 12, 71], ⟨13, true, (103547/250000)⟩⟩, ⟨.polynomial 48, [32, 36, 8], ⟨48, true, (4583/10000)⟩⟩, ⟨.polynomial 49, [88, 85, 26], ⟨49, true, (187593/500000)⟩⟩, ⟨.polynomial 52, [35, 79, 27], ⟨249, true, (470977/1000000)⟩⟩, ⟨.polynomial 54, [83, 80, 18], ⟨259, true, (11057/31250)⟩⟩]
def state77 : List Endpoint := [⟨259, true, (11057/31250)⟩, ⟨249, true, (470977/1000000)⟩, ⟨49, true, (187593/500000)⟩, ⟨48, true, (4583/10000)⟩, ⟨13, true, (103547/250000)⟩, ⟨37, false, (100799/250000)⟩, ⟨34, true, (499547/1000000)⟩, ⟨58, true, (359171/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 55, [83, 25, 15], ⟨127, true, (329063/1000000)⟩⟩, ⟨.polynomial 56, [26, 82, 19], ⟨279, true, (72681/200000)⟩⟩, ⟨.polynomial 77, [40, 12, 18], ⟨346, true, (353431/1000000)⟩⟩, ⟨.polynomial 57, [80, 13, 24], ⟨356, true, (78979/200000)⟩⟩, ⟨.polynomial 58, [81, 78, 24], ⟨359, true, (1453/4000)⟩⟩, ⟨.polynomial 59, [21, 17, 33], ⟨468, true, (343393/1000000)⟩⟩, ⟨.polynomial 1, [100, 13, 99, 51, 73], ⟨28, true, (109457/1000000)⟩⟩, ⟨.polynomial 2, [13, 97, 15, 98, 72], ⟨36, true, (94269/500000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (94269/500000)⟩, ⟨28, true, (109457/1000000)⟩, ⟨468, true, (343393/1000000)⟩, ⟨359, true, (1453/4000)⟩, ⟨356, true, (78979/200000)⟩, ⟨346, true, (353431/1000000)⟩, ⟨279, true, (72681/200000)⟩, ⟨127, true, (329063/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 3, [99, 15, 11, 98, 73], ⟨68, true, (178411/1000000)⟩⟩, ⟨.polynomial 4, [103, 52, 17, 96, 67], ⟨38, true, (52213/500000)⟩⟩, ⟨.polynomial 6, [43, 89, 97, 90, 69], ⟨138, true, (68559/500000)⟩⟩, ⟨.polynomial 71, [19, 84, 61, 54, 71], ⟨345, true, (12623/100000)⟩⟩, ⟨.polynomial 78, [62, 56, 35, 85, 72], ⟨457, true, (100311/1000000)⟩⟩, ⟨.polynomial 8, [17, 83, 102, 91, 74], ⟨139, true, (141133/1000000)⟩⟩, ⟨.polynomial 73, [37, 89, 54, 91, 19], ⟨578, true, (64433/500000)⟩⟩, ⟨.polynomial 10, [5, 88, 22, 94, 78], ⟨358, true, (50809/500000)⟩⟩]
def state79 : List Endpoint := [⟨358, true, (50809/500000)⟩, ⟨578, true, (64433/500000)⟩, ⟨139, true, (141133/1000000)⟩, ⟨457, true, (100311/1000000)⟩, ⟨345, true, (12623/100000)⟩, ⟨138, true, (68559/500000)⟩, ⟨38, true, (52213/500000)⟩, ⟨68, true, (178411/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨358, true, (50809/500000)⟩, ⟨578, true, (64433/500000)⟩, ⟨139, true, (141133/1000000)⟩, ⟨457, true, (100311/1000000)⟩, ⟨345, true, (12623/100000)⟩, ⟨138, true, (68559/500000)⟩, ⟨38, true, (52213/500000)⟩, ⟨68, true, (178411/1000000)⟩, ⟨36, true, (94269/500000)⟩, ⟨28, true, (109457/1000000)⟩, ⟨468, true, (343393/1000000)⟩, ⟨359, true, (1453/4000)⟩, ⟨356, true, (78979/200000)⟩, ⟨346, true, (353431/1000000)⟩, ⟨279, true, (72681/200000)⟩, ⟨127, true, (329063/1000000)⟩, ⟨259, true, (11057/31250)⟩, ⟨249, true, (470977/1000000)⟩, ⟨49, true, (187593/500000)⟩, ⟨48, true, (4583/10000)⟩, ⟨35, true, (46493/62500)⟩, ⟨37, true, (58787/250000)⟩, ⟨367, true, (65289/500000)⟩, ⟨237, true, (45831/250000)⟩, ⟨27, true, (67021/500000)⟩, ⟨17, false, (36859/62500)⟩, ⟨167, true, (51477/500000)⟩, ⟨16, true, (66333/500000)⟩, ⟨67, true, (5323/50000)⟩, ⟨57, true, (380299/1000000)⟩, ⟨356, false, (118311/200000)⟩, ⟨678, true, (13129/125000)⟩, ⟨258, true, (244219/500000)⟩, ⟨45, true, (408001/1000000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (12920047371/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25788436683/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9214699/15687500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (293158253139/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 29, 30, 31, 33, 38, 39, 42, 44, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 61, [4, 24, 33, 23, 20, 66, 49], ⟨257, true, (24567/125000)⟩⟩, ⟨.polynomial 79, [62, 63, 58, 18, 14, 64, 40], ⟨146, true, (21683/125000)⟩⟩, ⟨.polynomial 17, [61, 64, 59, 18, 14, 65, 41], ⟨156, true, (8251/50000)⟩⟩, ⟨.polynomial 62, [31, 3, 34, 23, 10, 61, 33], ⟨78, true, (35683/200000)⟩⟩, ⟨.polynomial 19, [71, 62, 19, 8, 70, 63, 45], ⟨147, true, (1601/8000)⟩⟩, ⟨.polynomial 20, [71, 16, 19, 9, 22, 63, 46], ⟨479, true, (81977/500000)⟩⟩, ⟨.polynomial 63, [39, 62, 60, 27, 25, 64, 49], ⟨347, true, (29217/250000)⟩⟩, ⟨.polynomial 64, [81, 17, 39, 79, 16, 41, 50], ⟨246, true, (37771/200000)⟩⟩]
def state80 : List Endpoint := [⟨246, true, (37771/200000)⟩, ⟨347, true, (29217/250000)⟩, ⟨479, true, (81977/500000)⟩, ⟨147, true, (1601/8000)⟩, ⟨78, true, (35683/200000)⟩, ⟨156, true, (8251/50000)⟩, ⟨146, true, (21683/125000)⟩, ⟨257, true, (24567/125000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 26, [83, 11, 28, 74, 82, 1, 49], ⟨47, true, (147567/1000000)⟩⟩, ⟨.polynomial 65, [30, 0, 2], ⟨34, true, (499583/1000000)⟩⟩, ⟨.polynomial 74, [82, 37, 8], ⟨14, true, (39913/100000)⟩⟩, ⟨.polynomial 34, [34, 77, 4], ⟨234, true, (49149/125000)⟩⟩, ⟨.polynomial 35, [35, 11, 70], ⟨235, true, (23643/50000)⟩⟩, ⟨.polynomial 39, [6, 68, 7], ⟨349, true, (186911/500000)⟩⟩, ⟨.polynomial 67, [3, 60], ⟨15, true, (159829/1000000)⟩⟩, ⟨.polynomial 68, [3], ⟨123, true, (49149/125000)⟩⟩]
def state81 : List Endpoint := [⟨123, true, (49149/125000)⟩, ⟨15, true, (159829/1000000)⟩, ⟨349, true, (186911/500000)⟩, ⟨235, true, (23643/50000)⟩, ⟨234, true, (49149/125000)⟩, ⟨14, true, (39913/100000)⟩, ⟨34, true, (499583/1000000)⟩, ⟨47, true, (147567/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 28, 87, 24, 86, 18, 67], ⟨169, true, (98107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 75, 46, 38, 2, 76], ⟨157, true, (271819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 76, 47, 39, 88, 20, 69], ⟨179, true, (28471/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [66, 76, 46, 27, 37, 5, 71], ⟨469, true, (189211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 77, 47, 28, 16, 76, 70], ⟨678, true, (21007/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [67, 55, 92, 93, 11, 41], ⟨36, true, (2946/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [68, 56, 93, 94, 97, 10, 9], ⟨236, true, (98057/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 57, 94, 95, 71, 27], ⟨356, false, (295777/500000)⟩⟩]
def state82 : List Endpoint := [⟨356, false, (295777/500000)⟩, ⟨236, true, (98057/500000)⟩, ⟨36, true, (2946/15625)⟩, ⟨678, true, (21007/200000)⟩, ⟨469, true, (189211/1000000)⟩, ⟨179, true, (28471/250000)⟩, ⟨157, true, (271819/1000000)⟩, ⟨169, true, (98107/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [68, 4, 93, 96, 48, 90, 38], ⟨267, true, (133123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [68, 26, 21, 54, 58, 79], ⟨457, true, (100337/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [51, 52, 54, 53, 32, 31, 82], ⟨368, true, (51479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 20, 93, 50, 101, 47, 60], ⟨57, true, (19017/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [70, 21, 94, 51, 101, 6, 100], ⟨67, true, (106463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [71, 22, 95, 52, 94, 41, 63], ⟨567, true, (42843/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [72, 23, 96, 53, 46, 41, 83], ⟨579, true, (88633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 88, 95, 8, 45, 86, 12], ⟨679, true, (34327/250000)⟩⟩]
def state83 : List Endpoint := [⟨679, true, (34327/250000)⟩, ⟨579, true, (88633/500000)⟩, ⟨567, true, (42843/250000)⟩, ⟨67, true, (106463/1000000)⟩, ⟨57, true, (19017/50000)⟩, ⟨368, true, (51479/500000)⟩, ⟨457, true, (100337/1000000)⟩, ⟨267, true, (133123/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨679, true, (34327/250000)⟩, ⟨579, true, (88633/500000)⟩, ⟨567, true, (42843/250000)⟩, ⟨67, true, (106463/1000000)⟩, ⟨57, true, (19017/50000)⟩, ⟨368, true, (51479/500000)⟩, ⟨457, true, (100337/1000000)⟩, ⟨267, true, (133123/1000000)⟩, ⟨356, false, (295777/500000)⟩, ⟨36, true, (2946/15625)⟩, ⟨678, true, (21007/200000)⟩, ⟨469, true, (189211/1000000)⟩, ⟨157, true, (271819/1000000)⟩, ⟨169, true, (98107/1000000)⟩, ⟨123, true, (49149/125000)⟩, ⟨235, true, (23643/50000)⟩, ⟨47, true, (147567/1000000)⟩, ⟨246, true, (37771/200000)⟩, ⟨347, true, (29217/250000)⟩, ⟨147, true, (1601/8000)⟩, ⟨78, true, (35683/200000)⟩, ⟨156, true, (8251/50000)⟩, ⟨358, true, (50809/500000)⟩, ⟨578, true, (64433/500000)⟩, ⟨38, true, (52213/500000)⟩, ⟨468, true, (343393/1000000)⟩, ⟨356, true, (78979/200000)⟩, ⟨35, true, (46493/62500)⟩, ⟨367, true, (65289/500000)⟩, ⟨45, true, (408001/1000000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨568, false, (37287/62500)⟩, ⟨158, false, (25788436683/31500500000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨125, false, (51562968719/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72799527/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 19, 23, 24, 25, 27, 28, 29, 32, 33, 38, 42, 44, 52, 54, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 103, 104, 105, 106, 107] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [34, 21, 51, 52, 53, 6, 19], ⟨467, true, (53003/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 3, 29, 47, 48, 43, 26], ⟨478, true, (26473/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [34, 43, 25, 14, 17, 16, 56], ⟨237, true, (45851/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 44, 26, 15, 29, 48, 8], ⟨367, true, (130601/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [35, 14, 27, 6, 31, 13, 28], ⟨37, true, (117589/500000)⟩⟩, ⟨.polynomial 43, [8, 1], ⟨35, true, (371957/500000)⟩⟩, ⟨.polynomial 48, [22, 26, 4], ⟨48, true, (458347/1000000)⟩⟩, ⟨.polynomial 52, [24, 56, 18], ⟨249, true, (235533/500000)⟩⟩]
def state84 : List Endpoint := [⟨249, true, (235533/500000)⟩, ⟨48, true, (458347/1000000)⟩, ⟨35, true, (371957/500000)⟩, ⟨37, true, (117589/500000)⟩, ⟨367, true, (130601/1000000)⟩, ⟨237, true, (45851/250000)⟩, ⟨478, true, (26473/200000)⟩, ⟨467, true, (53003/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 56, [15, 57, 8], ⟨279, true, (363431/1000000)⟩⟩, ⟨.polynomial 77, [27, 5, 8], ⟨346, true, (14139/40000)⟩⟩, ⟨.polynomial 58, [56, 53, 11], ⟨359, true, (181633/500000)⟩⟩, ⟨.polynomial 71, [5, 53, 40, 33, 49], ⟨345, true, (25247/200000)⟩⟩, ⟨.polynomial 78, [41, 35, 16, 54, 50], ⟨457, true, (100341/1000000)⟩⟩, ⟨.polynomial 79, [61, 62, 58, 5, 3, 63, 48], ⟨146, true, (173481/1000000)⟩⟩, ⟨.polynomial 20, [67, 3, 5, 2, 6, 60, 50], ⟨479, true, (81987/500000)⟩⟩, ⟨.polynomial 63, [44, 59, 57, 10, 8, 61, 53], ⟨347, true, (29219/250000)⟩⟩]
def state85 : List Endpoint := [⟨347, true, (29219/250000)⟩, ⟨479, true, (81987/500000)⟩, ⟨146, true, (173481/1000000)⟩, ⟨457, true, (100341/1000000)⟩, ⟨345, true, (25247/200000)⟩, ⟨359, true, (181633/500000)⟩, ⟨346, true, (14139/40000)⟩, ⟨279, true, (363431/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨347, true, (29219/250000)⟩, ⟨479, true, (81987/500000)⟩, ⟨146, true, (173481/1000000)⟩, ⟨457, true, (100341/1000000)⟩, ⟨35, true, (371957/500000)⟩, ⟨37, true, (117589/500000)⟩, ⟨237, true, (45851/250000)⟩, ⟨169, true, (98107/1000000)⟩, ⟨456, true, (222001/1000000)⟩, ⟨349, false, (798687574/984390625)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9621867266869/15687500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 10, 11, 13, 29, 46, 49, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 69, 71, 72, 73, 74, 75] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 26, [25, 3, 4, 20, 24, 0, 10], ⟨47, true, (147577/1000000)⟩⟩, ⟨.polynomial 65, [6, 0, 1], ⟨34, true, (499631/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [15, 10, 23, 24, 0, 6], ⟨36, true, (37711/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [14, 3, 23, 9, 26, 0, 25], ⟨67, true, (3327/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [13, 5, 19, 4, 21, 6, 11], ⟨167, true, (1287/12500)⟩⟩]
def state86 : List Endpoint := [⟨167, true, (1287/12500)⟩, ⟨67, true, (3327/31250)⟩, ⟨36, true, (37711/200000)⟩, ⟨34, true, (499631/1000000)⟩, ⟨47, true, (147577/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[8]), (-1,[6]), ((-1095113/3937500),[])]
def factor3 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[0]), ((-31/251),[])]
def factor14 : Polynomial := [(1,[1]), ((-31/251),[])]
def factor15 : Polynomial := [(-1,[2]), ((220/251),[])]
def factor16 : Polynomial := [(1,[3]), ((-144609/250000),[])]
def factor17 : Polynomial := [(-1,[4]), ((220/251),[])]
def factor18 : Polynomial := [(1,[6]), ((-43301/200000),[])]
def factor19 : Polynomial := [(-1,[9]), ((110777/200000),[])]
def factor20 : Polynomial := [(-1,[3]), ((220/251),[])]
def factor21 : Polynomial := [(1,[11]), ((-31/251),[])]
def factor22 : Polynomial := [(-1,[6]), ((45539/100000),[])]
def factor23 : Polynomial := [(-1,[10]), (1,[])]
def factor24 : Polynomial := [(1,[4]), ((-144609/250000),[])]
def factor25 : Polynomial := [(1,[7]), ((-63/200),[])]
def factor26 : Polynomial := [(-1,[7]), ((110777/200000),[])]
def factor27 : Polynomial := [(1,[9]), ((-308427/1000000),[])]
def factor28 : Polynomial := [(-1,[5]), ((220/251),[])]
def factor29 : Polynomial := [(1,[8]), ((-538037/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29], [(31,[13, 14]), (17,[13, 15]), (400,[14, 16]), (726,[13, 17]), (82,[13, 18]), (400,[14, 19]), (84,[15, 20]), (1000,[15, 19]), (576,[15, 21]), (136,[16, 18]), (94,[20, 22]), (23,[16, 23]), (620,[24, 25]), (92,[17, 26]), (508,[17, 27]), (73,[28, 29]), (290,[28, 23]), (782,[29, 21]), (782,[27, 23]), (62,[0]), (217,[1, 15]), (400,[2, 20]), (217,[2, 28]), (17,[3]), (14,[4]), (630,[5]), (712,[6]), (400,[7]), (23,[8]), (508,[9]), (217,[10]), (492,[11]), (290,[12])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (1287/12500)⟩) (by decide +kernel)
    change (((1287/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (3327/31250)⟩) (by decide +kernel)
    change (((3327/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((189/251):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (144609/250000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (43301/200000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (45539/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (144609/250000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (63/200) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (308427/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (538037/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  exact weighted_false p hbox hs hstate86


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpmpmppp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  exact Stage2.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpppm
