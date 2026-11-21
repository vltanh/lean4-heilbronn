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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppmmpp

/-! The scalar contradiction of the HA/RE route Rpmppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmppp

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

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-151125196273/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((1268562509/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((7882895603/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-83273821207/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-56194537071/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-51526343231/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-194374721661/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-104326743993/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((87208316101/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-107503474129/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-343979/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-3573252851/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-53749132833/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((8241514043/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-12892186331/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1500674867/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((43709706057/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-628962031/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨568, false, (640629171969/1000000000000)⟩, ⟨156, false, (414376918587/1000000000000)⟩, ⟨468, false, (146070594633/250000000000)⟩, ⟨146, false, (106886174803/250000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨236, false, (51115686433/125000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨36, false, (103436822577/250000000000)⟩, ⟨13, false, (164488088067/250000000000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨156, true, (182627513719/1000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (24843832047/200000000000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (343979/1000000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨349, true, (402453176707/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (104326743993/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (527105052727/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (67045032379/500000000000)⟩, ⟨234, true, (20582437889/125000000000)⟩, ⟨89, true, (220464848109/500000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (195706087089/500000000000)⟩, ⟨16, true, (13243312173/125000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (238967/500000)⟩, ⟨45, true, (99998154751/500000000000)⟩, ⟨39, true, (110861257313/250000000000)⟩, ⟨37, true, (151125196273/1000000000000)⟩, ⟨36, true, (91357085879/500000000000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨34, true, (51091546439/125000000000)⟩, ⟨29, true, (57840638523/500000000000)⟩, ⟨28, true, (5137379991/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10072572251/50000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (640629171969/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((640629171969/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (414376918587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((414376918587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (146070594633/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((146070594633/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (106886174803/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((106886174803/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (425573741617/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((425573741617/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (752311/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((752311/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (654477/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((654477/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (809078873237/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((809078873237/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (108761269499/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((108761269499/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10237043863/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10237043863/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (752311/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((752311/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12706146537/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12706146537/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437395240713/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437395240713/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (476428579957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((476428579957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (219095131377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((219095131377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (741269/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((741269/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (51115686433/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((51115686433/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (5075468843/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((5075468843/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (741269/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((741269/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (649465058157/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((649465058157/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (32896303097/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((32896303097/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (43727/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((43727/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (164488088067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((164488088067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (187739/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((187739/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (103436822577/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((103436822577/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (164488088067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((164488088067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (876153/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((876153/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (400001845249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((400001845249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (48676143653/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((48676143653/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (193683953203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((193683953203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (96165483867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-96165483867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (182627513719/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-182627513719/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (24843832047/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-24843832047/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (123759018873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-123759018873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (343979/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-343979/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (665471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-665471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (402453176707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-402453176707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (67943759661/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-67943759661/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (574426258383/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-574426258383/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (123847/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-123847/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (104326743993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-104326743993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (27222255657/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-27222255657/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (527105052727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-527105052727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (67045032379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-67045032379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (20582437889/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-20582437889/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (220464848109/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-220464848109/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (195706087089/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-195706087089/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (13243312173/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-13243312173/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (238967/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-238967/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (99998154751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-99998154751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (110861257313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-110861257313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (151125196273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-151125196273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (91357085879/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-91357085879/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (665471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-665471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (51091546439/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-51091546439/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (57840638523/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-57840638523/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5137379991/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5137379991/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10072572251/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10072572251/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,1,7⟩
def clause : Clause := [[(-1,[45, 17]), (1,[14, 57]), (-1,[47, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(1,[24, 347]), (-1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,1,9⟩
def clause : Clause := [[(-1,[24, 149]), (-1,[14, 249]), (1,[49, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (-1,[47, 239]), (1,[27, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (-1,[124, 56]), (1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(-1,[35]), (-1,[56]), (1,[36]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,0,4,7,9⟩
def clause : Clause := [[(-1,[24, 279]), (1,[27, 249]), (-1,[29, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,5,6,7⟩
def clause : Clause := [[(-1,[245, 467]), (1,[246, 457]), (-1,[247, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (-1,[247, 16]), (-1,[47, 126]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(-1,[135]), (-1,[136]), (1,[356]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (-1,[16, 468]), (1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (-1,[678, 24]), (1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,3,4)
def clause : Clause := [[(1,[23]), (1,[34]), (-1,[24]), (-1,[234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 2 1 6
def clause : Clause := [[(-1,[12, 467]), (-1,[126, 47]), (-1,[16, 247]), (1,[26, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (-1,[12, 246]), (1,[26, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 1 0 4 6 7
def clause : Clause := [[(-1,[46, 127]), (-1,[467, 12]), (1,[67, 124]), (-1,[47, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [[(1,[234]), (1,[124]), (-1,[123]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(-1,[135]), (1,[139]), (1,[359]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (6,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (-1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(1,[16, 679]), (-1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [[(1,[23, 147]), (-1,[123, 47]), (-1,[13, 247]), (1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 4 7 2 3 1 6
def clause : Clause := [[(-1,[123, 467]), (-1,[136, 247]), (-1,[126, 347]), (1,[236, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by simpa [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 81, 37], ⟨15, true, (190787/500000)⟩⟩, ⟨.polynomial 1, [82, 79, 34], ⟨17, true, (145973/500000)⟩⟩, ⟨.polynomial 2, [76, 67, 52], ⟨123, true, (32009/100000)⟩⟩, ⟨.polynomial 3, [77, 63, 51], ⟨239, true, (32009/100000)⟩⟩, ⟨.polynomial 4, [18, 73, 68], ⟨147, false, (504381/1000000)⟩⟩, ⟨.polynomial 5, [18, 74, 44], ⟨267, false, (290429/1000000)⟩⟩, ⟨.polynomial 6, [91, 87, 90, 88, 28], ⟨46, true, (99759/1000000)⟩⟩, ⟨.polynomial 7, [92, 5, 90, 6, 30], ⟨57, true, (62503/500000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (62503/500000)⟩, ⟨46, true, (99759/1000000)⟩, ⟨267, false, (290429/1000000)⟩, ⟨147, false, (504381/1000000)⟩, ⟨239, true, (32009/100000)⟩, ⟨123, true, (32009/100000)⟩, ⟨17, true, (145973/500000)⟩, ⟨15, true, (190787/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 68, 78, 71, 20], ⟨126, true, (27127/250000)⟩⟩, ⟨.polynomial 9, [106, 60, 98, 82, 27], ⟨38, true, (47579/500000)⟩⟩, ⟨.polynomial 10, [7, 66, 83, 68, 29], ⟨138, true, (12809/100000)⟩⟩, ⟨.polynomial 11, [84, 66, 7, 67, 30], ⟨389, true, (12933/125000)⟩⟩, ⟨.polynomial 12, [102, 81, 95, 87, 40], ⟨347, true, (109551/1000000)⟩⟩, ⟨.polynomial 13, [97, 82, 96, 84, 41], ⟨147, true, (55977/250000)⟩⟩, ⟨.polynomial 14, [110, 54, 98, 82, 28], ⟨49, true, (408079/1000000)⟩⟩, ⟨.polynomial 15, [95, 50, 94, 51, 37], ⟨189, true, (1714/15625)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (1714/15625)⟩, ⟨49, true, (408079/1000000)⟩, ⟨147, true, (55977/250000)⟩, ⟨347, true, (109551/1000000)⟩, ⟨389, true, (12933/125000)⟩, ⟨138, true, (12809/100000)⟩, ⟨38, true, (47579/500000)⟩, ⟨126, true, (27127/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 66, 7, 70, 33], ⟨156, true, (46651/250000)⟩⟩, ⟨.polynomial 17, [71, 48, 67, 52, 18], ⟨139, true, (85113/500000)⟩⟩, ⟨.polynomial 18, [101, 82, 16, 87, 13], ⟨27, true, (105273/1000000)⟩⟩, ⟨.polynomial 19, [87, 54, 82, 60, 29], ⟨149, true, (24813/250000)⟩⟩, ⟨.polynomial 20, [70, 5, 51, 110, 2, 13, 43], ⟨369, true, (15471/125000)⟩⟩, ⟨.polynomial 21, [18, 103, 71, 116, 12, 110, 43], ⟨236, true, (91733/500000)⟩⟩, ⟨.polynomial 22, [1, 117, 82, 111, 18, 104, 38], ⟨59, true, (142557/500000)⟩⟩, ⟨.polynomial 23, [73, 0, 54, 112, 5, 105, 45], ⟨369, true, (158423/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (158423/1000000)⟩, ⟨59, true, (142557/500000)⟩, ⟨236, true, (91733/500000)⟩, ⟨369, true, (15471/125000)⟩, ⟨149, true, (24813/250000)⟩, ⟨27, true, (105273/1000000)⟩, ⟨139, true, (85113/500000)⟩, ⟨156, true, (46651/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 113, 71, 106, 73, 16, 45], ⟨367, true, (1879/20000)⟩⟩, ⟨.polynomial 25, [97, 102, 66, 118, 93, 107, 35], ⟨46, true, (131777/1000000)⟩⟩, ⟨.polynomial 26, [98, 24, 71, 7, 93, 109, 40], ⟨57, true, (5117/31250)⟩⟩, ⟨.polynomial 27, [116, 87, 80, 118, 109, 23, 51], ⟨259, true, (317703/1000000)⟩⟩, ⟨.polynomial 28, [86, 88, 78, 96, 85, 91, 43], ⟨146, true, (2613/12500)⟩⟩, ⟨.polynomial 28, [87, 89, 79, 97, 86, 92, 32], ⟨239, true, (36243/100000)⟩⟩, ⟨.polynomial 29, [125, 80, 112, 27, 123, 84, 55], ⟨256, true, (167781/1000000)⟩⟩, ⟨.polynomial 30, [101, 13, 91, 89, 99, 81, 48], ⟨469, true, (254681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (254681/1000000)⟩, ⟨256, true, (167781/1000000)⟩, ⟨239, true, (36243/100000)⟩, ⟨146, true, (2613/12500)⟩, ⟨259, true, (317703/1000000)⟩, ⟨57, true, (5117/31250)⟩, ⟨46, true, (131777/1000000)⟩, ⟨367, true, (1879/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [1, 14, 92, 86, 4, 82, 49], ⟨569, true, (36941/200000)⟩⟩, ⟨.polynomial 32, [129, 79, 102, 119, 116, 3, 40], ⟨27, true, (124701/1000000)⟩⟩, ⟨.polynomial 33, [130, 17, 105, 116, 128, 78, 57], ⟨256, true, (85329/500000)⟩⟩, ⟨.polynomial 34, [15, 97, 98, 74, 103, 68, 49], ⟨679, true, (95733/1000000)⟩⟩, ⟨.polynomial 35, [132, 67, 120, 96, 130, 4, 50], ⟨69, true, (2147/20000)⟩⟩, ⟨.polynomial 36, [3, 120, 106], ⟨24, true, (310701/1000000)⟩⟩, ⟨.polynomial 37, [127, 62, 120], ⟨356, true, (344723/1000000)⟩⟩, ⟨.polynomial 38, [13, 2, 7], ⟨49, true, (30863/62500)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (30863/62500)⟩, ⟨356, true, (344723/1000000)⟩, ⟨24, true, (310701/1000000)⟩, ⟨69, true, (2147/20000)⟩, ⟨679, true, (95733/1000000)⟩, ⟨256, true, (85329/500000)⟩, ⟨27, true, (124701/1000000)⟩, ⟨569, true, (36941/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨49, true, (30863/62500)⟩, ⟨356, true, (344723/1000000)⟩, ⟨24, true, (310701/1000000)⟩, ⟨69, true, (2147/20000)⟩, ⟨679, true, (95733/1000000)⟩, ⟨256, true, (85329/500000)⟩, ⟨27, true, (124701/1000000)⟩, ⟨569, true, (36941/200000)⟩, ⟨469, true, (254681/1000000)⟩, ⟨146, true, (2613/12500)⟩, ⟨57, true, (5117/31250)⟩, ⟨367, true, (1879/20000)⟩, ⟨369, true, (158423/1000000)⟩, ⟨236, true, (91733/500000)⟩, ⟨149, true, (24813/250000)⟩, ⟨139, true, (85113/500000)⟩, ⟨156, true, (46651/250000)⟩, ⟨189, true, (1714/15625)⟩, ⟨147, true, (55977/250000)⟩, ⟨347, true, (109551/1000000)⟩, ⟨389, true, (12933/125000)⟩, ⟨138, true, (12809/100000)⟩, ⟨38, true, (47579/500000)⟩, ⟨126, true, (27127/250000)⟩, ⟨267, false, (290429/1000000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨468, false, (146070594633/250000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨13, false, (164488088067/250000000000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (24843832047/200000000000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (104326743993/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (527105052727/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (20582437889/125000000000)⟩, ⟨89, true, (220464848109/500000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (13243312173/125000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (238967/500000)⟩, ⟨37, true, (151125196273/1000000000000)⟩, ⟨36, true, (91357085879/500000000000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨34, true, (51091546439/125000000000)⟩, ⟨29, true, (57840638523/500000000000)⟩, ⟨28, true, (5137379991/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 16, 18, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 81, 82, 83, 84, 85, 86, 90, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 111, 112, 113, 115, 116, 118, 119, 121, 122, 123, 124, 127, 128, 129, 130, 131, 132, 133, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [88, 3, 7], ⟨59, true, (77011/200000)⟩⟩, ⟨.polynomial 40, [86, 4, 5], ⟨79, true, (296083/1000000)⟩⟩, ⟨.polynomial 41, [15, 74, 14], ⟨239, true, (434889/1000000)⟩⟩, ⟨.polynomial 42, [8, 75, 10], ⟨259, true, (448363/1000000)⟩⟩, ⟨.polynomial 43, [27, 78, 58], ⟨127, true, (73627/250000)⟩⟩, ⟨.polynomial 44, [18, 29], ⟨237, true, (6569/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [55, 85, 95, 12, 104, 43], ⟨127, false, (130933/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [56, 86, 96, 13, 102, 42], ⟨279, false, (32401/62500)⟩⟩]
def state5 : List Endpoint := [⟨279, false, (32401/62500)⟩, ⟨127, false, (130933/250000)⟩, ⟨237, true, (6569/50000)⟩, ⟨127, true, (73627/250000)⟩, ⟨259, true, (448363/1000000)⟩, ⟨239, true, (434889/1000000)⟩, ⟨79, true, (296083/1000000)⟩, ⟨59, true, (77011/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [57, 87, 97, 14, 8, 86], ⟨479, true, (226941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [58, 88, 98, 15, 8, 5, 68], ⟨579, true, (108347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [58, 29, 99, 101, 98, 11, 72], ⟨567, true, (801/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 77, 21, 102, 97, 26, 67], ⟨179, true, (13429/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 77, 99, 104, 10, 76, 0], ⟨679, true, (125713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 78, 100, 105, 97, 33, 30], ⟨689, true, (76447/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 30, 101, 102, 16, 95, 94], ⟨246, true, (6933/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 31, 102, 103, 21, 91, 10], ⟨267, true, (130473/1000000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (130473/1000000)⟩, ⟨246, true, (6933/20000)⟩, ⟨689, true, (76447/500000)⟩, ⟨679, true, (125713/1000000)⟩, ⟨179, true, (13429/125000)⟩, ⟨567, true, (801/6250)⟩, ⟨579, true, (108347/500000)⟩, ⟨479, true, (226941/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [58, 23, 19, 104, 105, 77, 7], ⟨467, true, (27983/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [57, 83, 93, 11, 114, 109, 105], ⟨67, true, (20851/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 83, 41, 31, 99, 89, 81], ⟨456, true, (36499/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 28, 42, 4, 101, 87, 40], ⟨368, true, (106879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 38, 15, 99, 102, 88, 41], ⟨378, true, (96723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [57, 4, 5, 100, 57], ⟨267, false, (271497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [58, 5, 6, 101, 103, 3], ⟨457, true, (47023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 31, 95, 8, 121, 113, 109], ⟨16, true, (66961/500000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (66961/500000)⟩, ⟨457, true, (47023/500000)⟩, ⟨267, false, (271497/1000000)⟩, ⟨378, true, (96723/1000000)⟩, ⟨368, true, (106879/1000000)⟩, ⟨456, true, (36499/250000)⟩, ⟨67, true, (20851/200000)⟩, ⟨467, true, (27983/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [59, 32, 96, 9, 107, 21], ⟨236, true, (189837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [60, 33, 97, 10, 105, 100], ⟨126, true, (116929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [61, 34, 98, 11, 63, 40], ⟨146, false, (198301/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [62, 35, 99, 12, 61, 54, 83], ⟨156, false, (103223/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 19, 92, 47, 93, 37, 80], ⟨167, true, (53169/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [58, 18, 40, 95, 97, 89, 87], ⟨478, true, (11943/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [56, 81, 0, 13, 32, 127, 126], ⟨27, true, (64759/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 82, 86, 20, 124, 123, 53], ⟨37, true, (9533/50000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (9533/50000)⟩, ⟨27, true, (64759/500000)⟩, ⟨478, true, (11943/100000)⟩, ⟨167, true, (53169/500000)⟩, ⟨156, false, (103223/250000)⟩, ⟨146, false, (198301/500000)⟩, ⟨126, true, (116929/1000000)⟩, ⟨236, true, (189837/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (9533/50000)⟩, ⟨27, true, (64759/500000)⟩, ⟨478, true, (11943/100000)⟩, ⟨167, true, (53169/500000)⟩, ⟨156, false, (103223/250000)⟩, ⟨146, false, (198301/500000)⟩, ⟨126, true, (116929/1000000)⟩, ⟨236, true, (189837/1000000)⟩, ⟨16, true, (66961/500000)⟩, ⟨457, true, (47023/500000)⟩, ⟨267, false, (271497/1000000)⟩, ⟨378, true, (96723/1000000)⟩, ⟨368, true, (106879/1000000)⟩, ⟨456, true, (36499/250000)⟩, ⟨67, true, (20851/200000)⟩, ⟨467, true, (27983/250000)⟩, ⟨267, true, (130473/1000000)⟩, ⟨246, true, (6933/20000)⟩, ⟨689, true, (76447/500000)⟩, ⟨679, true, (125713/1000000)⟩, ⟨579, true, (108347/500000)⟩, ⟨479, true, (226941/1000000)⟩, ⟨279, false, (32401/62500)⟩, ⟨127, false, (130933/250000)⟩, ⟨259, true, (448363/1000000)⟩, ⟨59, true, (77011/200000)⟩, ⟨69, true, (2147/20000)⟩, ⟨57, true, (5117/31250)⟩, ⟨369, true, (158423/1000000)⟩, ⟨189, true, (1714/15625)⟩, ⟨347, true, (109551/1000000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨13, false, (164488088067/250000000000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (104326743993/500000000000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (527105052727/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (20582437889/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (238967/500000)⟩, ⟨36, true, (91357085879/500000000000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨34, true, (51091546439/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 28, 31, 35, 42, 44, 49, 51, 54, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 114, 115, 118, 120, 121, 122, 124, 125, 126, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [15, 3], ⟨124, true, (2266/3125)⟩⟩, ⟨.polynomial 46, [16, 20], ⟨249, true, (148899/200000)⟩⟩, ⟨.polynomial 47, [3, 86, 81], ⟨24, true, (157759/500000)⟩⟩, ⟨.polynomial 48, [89, 11, 70], ⟨13, true, (102409/250000)⟩⟩, ⟨.polynomial 1, [12, 18, 7], ⟨17, true, (68903/200000)⟩⟩, ⟨.polynomial 2, [12, 11, 72], ⟨123, true, (199883/500000)⟩⟩, ⟨.polynomial 3, [13, 80, 34], ⟨239, true, (22063/50000)⟩⟩, ⟨.polynomial 49, [86, 84, 16], ⟨245, true, (140023/500000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (140023/500000)⟩, ⟨239, true, (22063/50000)⟩, ⟨123, true, (199883/500000)⟩, ⟨17, true, (68903/200000)⟩, ⟨13, true, (102409/250000)⟩, ⟨24, true, (157759/500000)⟩, ⟨249, true, (148899/200000)⟩, ⟨124, true, (2266/3125)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [24, 82, 27], ⟨279, true, (174593/500000)⟩⟩, ⟨.polynomial 51, [84, 83, 27], ⟨289, true, (454547/1000000)⟩⟩, ⟨.polynomial 52, [40, 76, 31], ⟨349, true, (107373/250000)⟩⟩, ⟨.polynomial 53, [79, 77, 31], ⟨359, true, (201347/500000)⟩⟩, ⟨.polynomial 54, [27, 14, 69], ⟨468, true, (162181/500000)⟩⟩, ⟨.polynomial 55, [100, 21, 9, 96, 63], ⟨36, true, (193353/1000000)⟩⟩, ⟨.polynomial 56, [11, 92, 104, 6, 57], ⟨25, true, (6859/31250)⟩⟩, ⟨.polynomial 57, [12, 91, 105, 13, 58], ⟨29, true, (118207/1000000)⟩⟩]
def state10 : List Endpoint := [⟨29, true, (118207/1000000)⟩, ⟨25, true, (6859/31250)⟩, ⟨36, true, (193353/1000000)⟩, ⟨468, true, (162181/500000)⟩, ⟨359, true, (201347/500000)⟩, ⟨349, true, (107373/250000)⟩, ⟨289, true, (454547/1000000)⟩, ⟨279, true, (174593/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [13, 7, 0, 95, 57], ⟨27, true, (13851/100000)⟩⟩, ⟨.polynomial 8, [16, 91, 34, 93, 58], ⟨126, true, (120237/1000000)⟩⟩, ⟨.polynomial 10, [12, 88, 98, 90, 65], ⟨138, true, (139499/1000000)⟩⟩, ⟨.polynomial 11, [99, 8, 12, 89, 66], ⟨389, true, (124687/1000000)⟩⟩, ⟨.polynomial 13, [105, 99, 104, 19, 75], ⟨147, true, (229853/1000000)⟩⟩, ⟨.polynomial 59, [13, 36, 100, 34, 63], ⟨457, true, (23573/250000)⟩⟩, ⟨.polynomial 16, [100, 89, 4, 91, 67], ⟨156, true, (198619/1000000)⟩⟩, ⟨.polynomial 17, [92, 81, 90, 84, 27], ⟨139, true, (85419/500000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (85419/500000)⟩, ⟨156, true, (198619/1000000)⟩, ⟨457, true, (23573/250000)⟩, ⟨147, true, (229853/1000000)⟩, ⟨389, true, (124687/1000000)⟩, ⟨138, true, (139499/1000000)⟩, ⟨126, true, (120237/1000000)⟩, ⟨27, true, (13851/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [22, 85, 100, 87, 63], ⟨149, true, (52747/500000)⟩⟩, ⟨.polynomial 22, [53, 10, 99, 112, 18, 108, 73], ⟨236, true, (20929/100000)⟩⟩, ⟨.polynomial 23, [93, 51, 84, 113, 2, 109, 76], ⟨369, true, (43159/250000)⟩⟩, ⟨.polynomial 24, [84, 114, 38, 110, 39, 54, 76], ⟨367, true, (12633/125000)⟩⟩, ⟨.polynomial 25, [20, 54, 91, 117, 26, 111, 67], ⟨46, true, (143491/1000000)⟩⟩, ⟨.polynomial 26, [21, 24, 94, 12, 107, 113, 72], ⟨57, true, (11599/62500)⟩⟩, ⟨.polynomial 60, [33, 28, 45, 106, 9, 104, 52], ⟨146, true, (43491/200000)⟩⟩, ⟨.polynomial 29, [16, 98, 114, 25, 120, 100, 83], ⟨256, true, (22699/125000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (22699/125000)⟩, ⟨146, true, (43491/200000)⟩, ⟨57, true, (11599/62500)⟩, ⟨46, true, (143491/1000000)⟩, ⟨367, true, (12633/125000)⟩, ⟨369, true, (43159/250000)⟩, ⟨236, true, (20929/100000)⟩, ⟨149, true, (52747/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [49, 8, 106, 104, 30, 99, 77], ⟨469, true, (139981/500000)⟩⟩, ⟨.polynomial 31, [1, 9, 107, 102, 57, 100, 78], ⟨569, true, (207199/1000000)⟩⟩, ⟨.polynomial 33, [31, 11, 33, 117, 124, 47, 85], ⟨256, true, (191331/1000000)⟩⟩, ⟨.polynomial 61, [32, 38, 114, 43, 119, 17, 40], ⟨27, true, (28839/200000)⟩⟩, ⟨.polynomial 35, [33, 94, 121, 110, 126, 3, 79], ⟨69, true, (28477/250000)⟩⟩, ⟨.polynomial 62, [124, 94, 120, 48, 23, 97, 72], ⟨78, true, (135781/1000000)⟩⟩, ⟨.polynomial 36, [2, 122, 117], ⟨24, true, (66039/200000)⟩⟩, ⟨.polynomial 63, [10, 47, 8], ⟨14, true, (123717/250000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (123717/250000)⟩, ⟨24, true, (66039/200000)⟩, ⟨78, true, (135781/1000000)⟩, ⟨69, true, (28477/250000)⟩, ⟨27, true, (28839/200000)⟩, ⟨256, true, (191331/1000000)⟩, ⟨569, true, (207199/1000000)⟩, ⟨469, true, (139981/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨14, true, (123717/250000)⟩, ⟨24, true, (66039/200000)⟩, ⟨78, true, (135781/1000000)⟩, ⟨69, true, (28477/250000)⟩, ⟨27, true, (28839/200000)⟩, ⟨256, true, (191331/1000000)⟩, ⟨569, true, (207199/1000000)⟩, ⟨469, true, (139981/500000)⟩, ⟨146, true, (43491/200000)⟩, ⟨57, true, (11599/62500)⟩, ⟨46, true, (143491/1000000)⟩, ⟨367, true, (12633/125000)⟩, ⟨369, true, (43159/250000)⟩, ⟨236, true, (20929/100000)⟩, ⟨149, true, (52747/500000)⟩, ⟨139, true, (85419/500000)⟩, ⟨156, true, (198619/1000000)⟩, ⟨457, true, (23573/250000)⟩, ⟨389, true, (124687/1000000)⟩, ⟨138, true, (139499/1000000)⟩, ⟨126, true, (120237/1000000)⟩, ⟨29, true, (118207/1000000)⟩, ⟨468, true, (162181/500000)⟩, ⟨359, true, (201347/500000)⟩, ⟨289, true, (454547/1000000)⟩, ⟨279, true, (174593/500000)⟩, ⟨17, true, (68903/200000)⟩, ⟨249, true, (148899/200000)⟩, ⟨124, true, (2266/3125)⟩, ⟨37, true, (9533/50000)⟩, ⟨478, true, (11943/100000)⟩, ⟨167, true, (53169/500000)⟩, ⟨156, false, (103223/250000)⟩, ⟨16, true, (66961/500000)⟩, ⟨267, false, (271497/1000000)⟩, ⟨456, true, (36499/250000)⟩, ⟨267, true, (130473/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨189, true, (1714/15625)⟩, ⟨347, true, (109551/1000000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (527105052727/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (20582437889/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨34, true, (51091546439/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 30, 31, 35, 38, 39, 40, 42, 43, 44, 48, 50, 53, 56, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [10, 3, 7], ⟨49, true, (537361/1000000)⟩⟩, ⟨.polynomial 64, [92, 3, 31], ⟨48, true, (348211/1000000)⟩⟩, ⟨.polynomial 65, [92, 35, 18], ⟨15, true, (425541/1000000)⟩⟩, ⟨.polynomial 41, [16, 85, 15], ⟨239, true, (237463/500000)⟩⟩, ⟨.polynomial 66, [90, 88, 21], ⟨245, true, (70073/250000)⟩⟩, ⟨.polynomial 42, [10, 87, 11], ⟨259, true, (49153/100000)⟩⟩, ⟨.polynomial 43, [26, 42, 37], ⟨127, true, (44631/125000)⟩⟩, ⟨.polynomial 67, [84, 82, 39], ⟨356, true, (345579/1000000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (345579/1000000)⟩, ⟨127, true, (44631/125000)⟩, ⟨259, true, (49153/100000)⟩, ⟨245, true, (70073/250000)⟩, ⟨239, true, (237463/500000)⟩, ⟨15, true, (425541/1000000)⟩, ⟨48, true, (348211/1000000)⟩, ⟨49, true, (537361/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 68, [6, 71], ⟨248, true, (91263/500000)⟩⟩, ⟨.polynomial 44, [22, 43], ⟨237, true, (30749/200000)⟩⟩, ⟨.polynomial 69, [7], ⟨13, true, (425541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [74, 97, 102, 15, 32, 61], ⟨279, false, (258967/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [75, 98, 103, 16, 12, 40], ⟨147, true, (233089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [76, 99, 104, 17, 12, 40], ⟨479, true, (244909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [76, 53, 105, 43, 104, 6, 49], ⟨567, true, (8437/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 91, 24, 44, 104, 30, 84], ⟨179, true, (109487/1000000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (109487/1000000)⟩, ⟨567, true, (8437/62500)⟩, ⟨479, true, (244909/1000000)⟩, ⟨147, true, (233089/1000000)⟩, ⟨279, false, (258967/500000)⟩, ⟨13, true, (425541/1000000)⟩, ⟨237, true, (30749/200000)⟩, ⟨248, true, (91263/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [75, 32, 49, 106, 108, 5], ⟨36, true, (195601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [76, 33, 50, 107, 21, 101, 10], ⟨267, true, (145777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [75, 24, 21, 108, 19, 13, 45], ⟨246, true, (45203/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [76, 25, 22, 109, 110, 36, 5], ⟨467, true, (14337/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [75, 96, 104, 10, 114, 3, 110], ⟨67, true, (6617/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [75, 96, 41, 34, 16, 102, 94], ⟨456, true, (146183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [76, 97, 42, 35, 16, 45, 91], ⟨569, true, (207367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 98, 43, 36, 48, 97, 7], ⟨679, true, (16873/125000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (16873/125000)⟩, ⟨569, true, (207367/1000000)⟩, ⟨456, true, (146183/1000000)⟩, ⟨67, true, (6617/62500)⟩, ⟨467, true, (14337/125000)⟩, ⟨246, true, (45203/125000)⟩, ⟨267, true, (145777/1000000)⟩, ⟨36, true, (195601/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 99, 44, 37, 48, 42, 62], ⟨689, true, (40459/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 33, 45, 6, 112, 103, 44], ⟨368, true, (112187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [78, 13, 19, 112, 27, 121], ⟨27, true, (72197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 14, 20, 113, 114, 105, 46], ⟨378, true, (48967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [79, 8, 10, 114, 79], ⟨267, false, (268733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [80, 9, 11, 115, 24, 7], ⟨457, true, (96013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [80, 37, 112, 11, 118, 26], ⟨236, true, (213831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [81, 38, 113, 12, 59, 114], ⟨126, true, (122101/1000000)⟩⟩]
def state17 : List Endpoint := [⟨126, true, (122101/1000000)⟩, ⟨236, true, (213831/1000000)⟩, ⟨457, true, (96013/1000000)⟩, ⟨267, false, (268733/1000000)⟩, ⟨378, true, (48967/500000)⟩, ⟨27, true, (72197/500000)⟩, ⟨368, true, (112187/1000000)⟩, ⟨689, true, (40459/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨126, true, (122101/1000000)⟩, ⟨236, true, (213831/1000000)⟩, ⟨457, true, (96013/1000000)⟩, ⟨267, false, (268733/1000000)⟩, ⟨378, true, (48967/500000)⟩, ⟨27, true, (72197/500000)⟩, ⟨368, true, (112187/1000000)⟩, ⟨689, true, (40459/250000)⟩, ⟨679, true, (16873/125000)⟩, ⟨569, true, (207367/1000000)⟩, ⟨456, true, (146183/1000000)⟩, ⟨67, true, (6617/62500)⟩, ⟨467, true, (14337/125000)⟩, ⟨246, true, (45203/125000)⟩, ⟨267, true, (145777/1000000)⟩, ⟨36, true, (195601/1000000)⟩, ⟨567, true, (8437/62500)⟩, ⟨479, true, (244909/1000000)⟩, ⟨279, false, (258967/500000)⟩, ⟨248, true, (91263/500000)⟩, ⟨69, true, (28477/250000)⟩, ⟨256, true, (191331/1000000)⟩, ⟨469, true, (139981/500000)⟩, ⟨146, true, (43491/200000)⟩, ⟨57, true, (11599/62500)⟩, ⟨46, true, (143491/1000000)⟩, ⟨367, true, (12633/125000)⟩, ⟨369, true, (43159/250000)⟩, ⟨149, true, (52747/500000)⟩, ⟨468, true, (162181/500000)⟩, ⟨279, true, (174593/500000)⟩, ⟨17, true, (68903/200000)⟩, ⟨127, false, (130933/250000)⟩, ⟨347, true, (109551/1000000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (527105052727/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨34, true, (51091546439/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 23, 35, 37, 39, 40, 41, 42, 43, 44, 46, 54, 57, 58, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [44, 22, 76, 13, 44], ⟨469, false, (420167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [45, 23, 77, 14, 44, 37, 64], ⟨156, false, (19869/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [46, 19, 32, 82, 48, 30], ⟨147, false, (13193/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [21, 11, 79, 17, 91, 34, 85], ⟨16, true, (138161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 21, 72, 37, 73, 27, 64], ⟨167, true, (21461/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 21, 31, 75, 77, 71, 34], ⟨478, true, (31469/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 65, 68, 22, 91, 21, 40], ⟨37, true, (192531/1000000)⟩⟩, ⟨.polynomial 45, [19, 2], ⟨124, true, (728851/1000000)⟩⟩]
def state18 : List Endpoint := [⟨124, true, (728851/1000000)⟩, ⟨37, true, (192531/1000000)⟩, ⟨478, true, (31469/250000)⟩, ⟨167, true, (21461/200000)⟩, ⟨16, true, (138161/1000000)⟩, ⟨147, false, (13193/31250)⟩, ⟨156, false, (19869/50000)⟩, ⟨469, false, (420167/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [20, 16], ⟨249, true, (75653/100000)⟩⟩, ⟨.polynomial 47, [14, 93, 89], ⟨24, true, (165197/500000)⟩⟩, ⟨.polynomial 48, [25, 6, 79], ⟨13, true, (213381/500000)⟩⟩, ⟨.polynomial 70, [36, 7, 34], ⟨14, true, (499107/1000000)⟩⟩, ⟨.polynomial 71, [95, 32, 21], ⟨59, true, (16571/40000)⟩⟩, ⟨.polynomial 1, [9, 24, 8], ⟨17, true, (175669/500000)⟩⟩, ⟨.polynomial 2, [15, 14, 83], ⟨123, true, (107233/250000)⟩⟩, ⟨.polynomial 3, [16, 91, 42], ⟨239, true, (479467/1000000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (479467/1000000)⟩, ⟨123, true, (107233/250000)⟩, ⟨17, true, (175669/500000)⟩, ⟨59, true, (16571/40000)⟩, ⟨14, true, (499107/1000000)⟩, ⟨13, true, (213381/500000)⟩, ⟨24, true, (165197/500000)⟩, ⟨249, true, (75653/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [96, 94, 18], ⟨245, true, (282013/1000000)⟩⟩, ⟨.polynomial 72, [38, 93, 26], ⟨259, true, (245849/500000)⟩⟩, ⟨.polynomial 73, [18, 32, 13], ⟨127, true, (375183/1000000)⟩⟩, ⟨.polynomial 50, [33, 95, 27], ⟨279, true, (373761/1000000)⟩⟩, ⟨.polynomial 52, [53, 88, 37], ⟨349, true, (22373/50000)⟩⟩, ⟨.polynomial 54, [33, 15, 80], ⟨468, true, (83393/250000)⟩⟩, ⟨.polynomial 55, [107, 18, 11, 105, 75], ⟨36, true, (200061/1000000)⟩⟩, ⟨.polynomial 57, [13, 100, 111, 14, 69], ⟨29, true, (30333/250000)⟩⟩]
def state20 : List Endpoint := [⟨29, true, (30333/250000)⟩, ⟨36, true, (200061/1000000)⟩, ⟨468, true, (83393/250000)⟩, ⟨349, true, (22373/50000)⟩, ⟨279, true, (373761/1000000)⟩, ⟨127, true, (375183/1000000)⟩, ⟨259, true, (245849/500000)⟩, ⟨245, true, (282013/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 74, [105, 15, 8, 43, 64], ⟨234, true, (181443/1000000)⟩⟩, ⟨.polynomial 8, [17, 101, 38, 102, 69], ⟨126, true, (122497/1000000)⟩⟩, ⟨.polynomial 10, [11, 98, 107, 100, 76], ⟨138, true, (5747/40000)⟩⟩, ⟨.polynomial 11, [108, 6, 11, 99, 77], ⟨389, true, (132731/1000000)⟩⟩, ⟨.polynomial 12, [114, 108, 112, 3, 85], ⟨347, true, (56379/500000)⟩⟩, ⟨.polynomial 13, [17, 109, 113, 21, 86], ⟨147, true, (58653/250000)⟩⟩, ⟨.polynomial 59, [13, 42, 110, 40, 75], ⟨457, true, (96427/1000000)⟩⟩, ⟨.polynomial 16, [110, 100, 5, 102, 79], ⟨156, true, (100467/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (100467/500000)⟩, ⟨457, true, (96427/1000000)⟩, ⟨147, true, (58653/250000)⟩, ⟨347, true, (56379/500000)⟩, ⟨389, true, (132731/1000000)⟩, ⟨138, true, (5747/40000)⟩, ⟨126, true, (122497/1000000)⟩, ⟨234, true, (181443/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [103, 92, 101, 95, 30], ⟨139, true, (177507/1000000)⟩⟩, ⟨.polynomial 75, [97, 93, 96, 94, 31], ⟨189, true, (27947/250000)⟩⟩, ⟨.polynomial 76, [47, 61, 110, 107, 33], ⟨236, true, (8951/40000)⟩⟩, ⟨.polynomial 77, [48, 95, 111, 58, 34], ⟨126, true, (128173/1000000)⟩⟩, ⟨.polynomial 78, [49, 43, 112, 14, 35], ⟨268, true, (213119/1000000)⟩⟩, ⟨.polynomial 18, [121, 18, 23, 117, 34], ⟨27, true, (160043/1000000)⟩⟩, ⟨.polynomial 19, [29, 101, 115, 103, 80], ⟨149, true, (53491/500000)⟩⟩, ⟨.polynomial 23, [108, 26, 99, 124, 6, 122, 92], ⟨369, true, (177709/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (177709/1000000)⟩, ⟨149, true, (53491/500000)⟩, ⟨27, true, (160043/1000000)⟩, ⟨268, true, (213119/1000000)⟩, ⟨126, true, (128173/1000000)⟩, ⟨236, true, (8951/40000)⟩, ⟨189, true, (27947/250000)⟩, ⟨139, true, (177507/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [99, 125, 44, 123, 46, 64, 92], ⟨367, true, (26247/250000)⟩⟩, ⟨.polynomial 25, [24, 61, 106, 128, 32, 124, 83], ⟨46, true, (147717/1000000)⟩⟩, ⟨.polynomial 26, [25, 28, 109, 4, 121, 126, 88], ⟨57, true, (95797/500000)⟩⟩, ⟨.polynomial 60, [38, 34, 55, 120, 13, 119, 61], ⟨146, true, (222977/1000000)⟩⟩, ⟨.polynomial 30, [57, 11, 120, 118, 35, 113, 92], ⟨469, true, (57867/200000)⟩⟩, ⟨.polynomial 31, [66, 12, 121, 116, 27, 114, 93], ⟨569, true, (27241/125000)⟩⟩, ⟨.polynomial 33, [36, 14, 38, 129, 134, 56, 100], ⟨256, true, (196769/1000000)⟩⟩, ⟨.polynomial 35, [37, 107, 35, 123, 135, 2, 93], ⟨69, true, (14841/125000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (14841/125000)⟩, ⟨256, true, (196769/1000000)⟩, ⟨569, true, (27241/125000)⟩, ⟨469, true, (57867/200000)⟩, ⟨146, true, (222977/1000000)⟩, ⟨57, true, (95797/500000)⟩, ⟨46, true, (147717/1000000)⟩, ⟨367, true, (26247/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨69, true, (14841/125000)⟩, ⟨256, true, (196769/1000000)⟩, ⟨569, true, (27241/125000)⟩, ⟨469, true, (57867/200000)⟩, ⟨146, true, (222977/1000000)⟩, ⟨57, true, (95797/500000)⟩, ⟨46, true, (147717/1000000)⟩, ⟨367, true, (26247/250000)⟩, ⟨369, true, (177709/1000000)⟩, ⟨149, true, (53491/500000)⟩, ⟨27, true, (160043/1000000)⟩, ⟨268, true, (213119/1000000)⟩, ⟨126, true, (128173/1000000)⟩, ⟨236, true, (8951/40000)⟩, ⟨189, true, (27947/250000)⟩, ⟨139, true, (177507/1000000)⟩, ⟨156, true, (100467/500000)⟩, ⟨457, true, (96427/1000000)⟩, ⟨347, true, (56379/500000)⟩, ⟨389, true, (132731/1000000)⟩, ⟨138, true, (5747/40000)⟩, ⟨234, true, (181443/1000000)⟩, ⟨29, true, (30333/250000)⟩, ⟨36, true, (200061/1000000)⟩, ⟨468, true, (83393/250000)⟩, ⟨279, true, (373761/1000000)⟩, ⟨17, true, (175669/500000)⟩, ⟨249, true, (75653/100000)⟩, ⟨124, true, (728851/1000000)⟩, ⟨37, true, (192531/1000000)⟩, ⟨478, true, (31469/250000)⟩, ⟨167, true, (21461/200000)⟩, ⟨16, true, (138161/1000000)⟩, ⟨156, false, (19869/50000)⟩, ⟨267, false, (268733/1000000)⟩, ⟨378, true, (48967/500000)⟩, ⟨689, true, (40459/250000)⟩, ⟨456, true, (146183/1000000)⟩, ⟨267, true, (145777/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (527105052727/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 34, 39, 40, 41, 42, 43, 44, 46, 51, 52, 55, 58, 62, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [91, 65, 89, 35, 23, 68, 44], ⟨78, true, (68453/500000)⟩⟩, ⟨.polynomial 36, [11, 91, 87], ⟨24, true, (346043/1000000)⟩⟩, ⟨.polynomial 63, [8, 34, 6], ⟨14, true, (101771/200000)⟩⟩, ⟨.polynomial 38, [9, 3, 6], ⟨49, true, (27789/50000)⟩⟩, ⟨.polynomial 64, [94, 3, 34], ⟨48, true, (177891/500000)⟩⟩, ⟨.polynomial 65, [94, 37, 21], ⟨15, true, (86419/200000)⟩⟩, ⟨.polynomial 39, [95, 6, 8], ⟨59, true, (53707/125000)⟩⟩, ⟨.polynomial 41, [20, 89, 15], ⟨239, true, (123621/250000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (123621/250000)⟩, ⟨59, true, (53707/125000)⟩, ⟨15, true, (86419/200000)⟩, ⟨48, true, (177891/500000)⟩, ⟨49, true, (27789/50000)⟩, ⟨14, true, (101771/200000)⟩, ⟨24, true, (346043/1000000)⟩, ⟨78, true, (68453/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [94, 92, 25], ⟨245, true, (282427/1000000)⟩⟩, ⟨.polynomial 42, [10, 91, 11], ⟨259, true, (507697/1000000)⟩⟩, ⟨.polynomial 43, [22, 48, 41], ⟨127, true, (76251/200000)⟩⟩, ⟨.polynomial 79, [22, 93, 47], ⟨289, true, (93591/200000)⟩⟩, ⟨.polynomial 67, [89, 87, 45], ⟨356, true, (361091/1000000)⟩⟩, ⟨.polynomial 68, [8, 76], ⟨248, true, (93247/500000)⟩⟩, ⟨.polynomial 44, [27, 48], ⟨237, true, (164991/1000000)⟩⟩, ⟨.polynomial 69, [9], ⟨13, true, (86419/200000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (86419/200000)⟩, ⟨237, true, (164991/1000000)⟩, ⟨248, true, (93247/500000)⟩, ⟨356, true, (361091/1000000)⟩, ⟨289, true, (93591/200000)⟩, ⟨127, true, (76251/200000)⟩, ⟨259, true, (507697/1000000)⟩, ⟨245, true, (282427/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [79, 102, 106, 26, 38, 66], ⟨279, false, (517337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [80, 103, 107, 27, 14, 45], ⟨147, true, (118237/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [81, 104, 108, 28, 14, 45], ⟨479, true, (31341/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [81, 37, 109, 48, 108, 6, 56], ⟨567, true, (34241/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 96, 25, 49, 108, 35, 89], ⟨179, true, (111479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [80, 37, 53, 110, 112, 5], ⟨36, true, (40163/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [79, 24, 22, 111, 20, 13, 49], ⟨246, true, (185257/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [80, 25, 23, 112, 33, 107, 48], ⟨267, true, (154893/1000000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (154893/1000000)⟩, ⟨246, true, (185257/500000)⟩, ⟨36, true, (40163/200000)⟩, ⟨179, true, (111479/1000000)⟩, ⟨567, true, (34241/250000)⟩, ⟨479, true, (31341/125000)⟩, ⟨147, true, (118237/500000)⟩, ⟨279, false, (517337/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [81, 26, 24, 113, 114, 41, 5], ⟨467, true, (115913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [80, 101, 109, 10, 117, 3, 114], ⟨67, true, (53263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [80, 101, 38, 39, 17, 107, 99], ⟨456, true, (146489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [81, 102, 39, 40, 112, 104], ⟨156, true, (51687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 103, 40, 41, 53, 102, 7], ⟨679, true, (34889/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 104, 41, 42, 17, 48, 43], ⟨689, true, (33381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 34, 42, 7, 117, 108, 50], ⟨368, true, (14303/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [83, 13, 20, 117, 118, 109, 51], ⟨378, true, (98377/1000000)⟩⟩]
def state27 : List Endpoint := [⟨378, true, (98377/1000000)⟩, ⟨368, true, (14303/125000)⟩, ⟨689, true, (33381/200000)⟩, ⟨679, true, (34889/250000)⟩, ⟨156, true, (51687/250000)⟩, ⟨456, true, (146489/1000000)⟩, ⟨67, true, (53263/500000)⟩, ⟨467, true, (115913/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨378, true, (98377/1000000)⟩, ⟨368, true, (14303/125000)⟩, ⟨689, true, (33381/200000)⟩, ⟨679, true, (34889/250000)⟩, ⟨156, true, (51687/250000)⟩, ⟨456, true, (146489/1000000)⟩, ⟨67, true, (53263/500000)⟩, ⟨467, true, (115913/1000000)⟩, ⟨267, true, (154893/1000000)⟩, ⟨246, true, (185257/500000)⟩, ⟨36, true, (40163/200000)⟩, ⟨567, true, (34241/250000)⟩, ⟨479, true, (31341/125000)⟩, ⟨279, false, (517337/1000000)⟩, ⟨248, true, (93247/500000)⟩, ⟨356, true, (361091/1000000)⟩, ⟨289, true, (93591/200000)⟩, ⟨259, true, (507697/1000000)⟩, ⟨245, true, (282427/1000000)⟩, ⟨239, true, (123621/250000)⟩, ⟨59, true, (53707/125000)⟩, ⟨24, true, (346043/1000000)⟩, ⟨69, true, (14841/125000)⟩, ⟨256, true, (196769/1000000)⟩, ⟨469, true, (57867/200000)⟩, ⟨146, true, (222977/1000000)⟩, ⟨57, true, (95797/500000)⟩, ⟨46, true, (147717/1000000)⟩, ⟨367, true, (26247/250000)⟩, ⟨369, true, (177709/1000000)⟩, ⟨149, true, (53491/500000)⟩, ⟨126, true, (128173/1000000)⟩, ⟨347, true, (56379/500000)⟩, ⟨234, true, (181443/1000000)⟩, ⟨29, true, (30333/250000)⟩, ⟨468, true, (83393/250000)⟩, ⟨279, true, (373761/1000000)⟩, ⟨17, true, (175669/500000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨234, false, (649465058157/1000000000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 19, 20, 22, 23, 24, 25, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 44, 50, 53, 54, 56, 57, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [50, 7, 8, 84, 50], ⟨267, false, (66879/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [51, 8, 9, 85, 19, 6], ⟨457, true, (24327/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [51, 26, 83, 11, 35, 21], ⟨236, true, (114363/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [52, 27, 84, 12, 17, 19], ⟨268, true, (109013/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [53, 28, 85, 13, 55, 34], ⟨146, false, (366713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [54, 29, 86, 14, 54], ⟨469, false, (411277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [55, 30, 87, 15, 54, 47, 74], ⟨156, false, (388171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, false⟩, [56, 19, 43, 91, 28, 41], ⟨27, true, (40187/250000)⟩⟩]
def state28 : List Endpoint := [⟨27, true, (40187/250000)⟩, ⟨156, false, (388171/1000000)⟩, ⟨469, false, (411277/1000000)⟩, ⟨146, false, (366713/1000000)⟩, ⟨268, true, (109013/500000)⟩, ⟨236, true, (114363/500000)⟩, ⟨457, true, (24327/250000)⟩, ⟨267, false, (66879/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [57, 20, 44, 92, 59, 38], ⟨147, false, (198699/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [22, 12, 90, 17, 100, 46, 95], ⟨16, true, (1743/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 22, 83, 42, 84, 35, 75], ⟨167, true, (5397/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [54, 22, 39, 86, 88, 82, 46], ⟨478, true, (7949/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [52, 76, 79, 23, 101, 22, 51], ⟨37, true, (24161/125000)⟩⟩, ⟨.polynomial 45, [20, 2], ⟨124, true, (730703/1000000)⟩⟩, ⟨.polynomial 46, [21, 17], ⟨249, true, (762319/1000000)⟩⟩, ⟨.polynomial 47, [7, 103, 99], ⟨24, true, (86687/250000)⟩⟩]
def state29 : List Endpoint := [⟨24, true, (86687/250000)⟩, ⟨249, true, (762319/1000000)⟩, ⟨124, true, (730703/1000000)⟩, ⟨37, true, (24161/125000)⟩, ⟨478, true, (7949/62500)⟩, ⟨167, true, (5397/50000)⟩, ⟨16, true, (1743/12500)⟩, ⟨147, false, (198699/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 70, [43, 6, 41], ⟨14, true, (255067/500000)⟩⟩, ⟨.polynomial 1, [7, 23, 6], ⟨17, true, (176953/500000)⟩⟩, ⟨.polynomial 2, [15, 49, 92], ⟨123, true, (449899/1000000)⟩⟩, ⟨.polynomial 3, [16, 100, 48], ⟨239, true, (99887/200000)⟩⟩, ⟨.polynomial 49, [104, 103, 18], ⟨245, true, (70827/250000)⟩⟩, ⟨.polynomial 80, [44, 52, 25], ⟨125, true, (53169/100000)⟩⟩, ⟨.polynomial 73, [53, 30, 11], ⟨127, true, (195503/500000)⟩⟩, ⟨.polynomial 50, [31, 104, 26], ⟨279, true, (387449/1000000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (387449/1000000)⟩, ⟨127, true, (195503/500000)⟩, ⟨125, true, (53169/100000)⟩, ⟨245, true, (70827/250000)⟩, ⟨239, true, (99887/200000)⟩, ⟨123, true, (449899/1000000)⟩, ⟨17, true, (176953/500000)⟩, ⟨14, true, (255067/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [20, 105, 26], ⟨289, true, (477931/1000000)⟩⟩, ⟨.polynomial 52, [57, 98, 37], ⟨349, true, (228243/500000)⟩⟩, ⟨.polynomial 54, [33, 14, 90], ⟨468, true, (336097/1000000)⟩⟩, ⟨.polynomial 57, [11, 109, 118, 12, 78], ⟨29, true, (61989/500000)⟩⟩, ⟨.polynomial 74, [113, 13, 8, 42, 73], ⟨234, true, (188529/1000000)⟩⟩, ⟨.polynomial 10, [10, 106, 114, 108, 84], ⟨138, true, (73339/500000)⟩⟩, ⟨.polynomial 11, [115, 4, 10, 107, 85], ⟨389, true, (68441/500000)⟩⟩, ⟨.polynomial 13, [14, 115, 119, 17, 93], ⟨147, true, (14817/62500)⟩⟩]
def state31 : List Endpoint := [⟨147, true, (14817/62500)⟩, ⟨389, true, (68441/500000)⟩, ⟨138, true, (73339/500000)⟩, ⟨234, true, (188529/1000000)⟩, ⟨29, true, (61989/500000)⟩, ⟨468, true, (336097/1000000)⟩, ⟨349, true, (228243/500000)⟩, ⟨289, true, (477931/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [11, 39, 116, 37, 82], ⟨457, true, (48761/500000)⟩⟩, ⟨.polynomial 16, [11, 107, 64, 109, 86], ⟨156, true, (51851/250000)⟩⟩, ⟨.polynomial 17, [110, 99, 108, 102, 27], ⟨139, true, (90859/500000)⟩⟩, ⟨.polynomial 75, [104, 100, 103, 101, 28], ⟨189, true, (2861/25000)⟩⟩, ⟨.polynomial 81, [63, 102, 26, 9, 31], ⟨68, true, (8263/50000)⟩⟩, ⟨.polynomial 76, [46, 66, 118, 115, 31], ⟨236, true, (118457/500000)⟩⟩, ⟨.polynomial 77, [47, 103, 119, 63, 32], ⟨126, true, (134203/1000000)⟩⟩, ⟨.polynomial 78, [48, 41, 120, 12, 33], ⟨268, true, (113181/500000)⟩⟩]
def state32 : List Endpoint := [⟨268, true, (113181/500000)⟩, ⟨126, true, (134203/1000000)⟩, ⟨236, true, (118457/500000)⟩, ⟨68, true, (8263/50000)⟩, ⟨189, true, (2861/25000)⟩, ⟨139, true, (90859/500000)⟩, ⟨156, true, (51851/250000)⟩, ⟨457, true, (48761/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [128, 17, 22, 124, 31], ⟨27, true, (87163/500000)⟩⟩, ⟨.polynomial 19, [26, 109, 123, 111, 88], ⟨149, true, (107697/1000000)⟩⟩, ⟨.polynomial 23, [116, 62, 107, 131, 7, 129, 100], ⟨369, true, (180479/1000000)⟩⟩, ⟨.polynomial 24, [107, 132, 43, 130, 44, 69, 100], ⟨367, true, (13287/125000)⟩⟩, ⟨.polynomial 25, [23, 66, 114, 134, 29, 131, 91], ⟨46, true, (37611/250000)⟩⟩, ⟨.polynomial 26, [24, 27, 117, 4, 23, 133, 96], ⟨57, true, (195447/1000000)⟩⟩, ⟨.polynomial 82, [52, 60, 110, 30, 9, 130, 96], ⟨78, true, (141643/1000000)⟩⟩, ⟨.polynomial 27, [136, 128, 62, 19, 134, 27, 94], ⟨36, true, (203511/1000000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (203511/1000000)⟩, ⟨78, true, (141643/1000000)⟩, ⟨57, true, (195447/1000000)⟩, ⟨46, true, (37611/250000)⟩, ⟨367, true, (13287/125000)⟩, ⟨369, true, (180479/1000000)⟩, ⟨149, true, (107697/1000000)⟩, ⟨27, true, (87163/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨36, true, (203511/1000000)⟩, ⟨78, true, (141643/1000000)⟩, ⟨57, true, (195447/1000000)⟩, ⟨46, true, (37611/250000)⟩, ⟨367, true, (13287/125000)⟩, ⟨369, true, (180479/1000000)⟩, ⟨149, true, (107697/1000000)⟩, ⟨27, true, (87163/500000)⟩, ⟨268, true, (113181/500000)⟩, ⟨126, true, (134203/1000000)⟩, ⟨236, true, (118457/500000)⟩, ⟨189, true, (2861/25000)⟩, ⟨139, true, (90859/500000)⟩, ⟨156, true, (51851/250000)⟩, ⟨457, true, (48761/500000)⟩, ⟨147, true, (14817/62500)⟩, ⟨389, true, (68441/500000)⟩, ⟨138, true, (73339/500000)⟩, ⟨234, true, (188529/1000000)⟩, ⟨29, true, (61989/500000)⟩, ⟨468, true, (336097/1000000)⟩, ⟨289, true, (477931/1000000)⟩, ⟨279, true, (387449/1000000)⟩, ⟨17, true, (176953/500000)⟩, ⟨14, true, (255067/500000)⟩, ⟨24, true, (86687/250000)⟩, ⟨249, true, (762319/1000000)⟩, ⟨124, true, (730703/1000000)⟩, ⟨37, true, (24161/125000)⟩, ⟨478, true, (7949/62500)⟩, ⟨167, true, (5397/50000)⟩, ⟨16, true, (1743/12500)⟩, ⟨156, false, (388171/1000000)⟩, ⟨469, false, (411277/1000000)⟩, ⟨267, false, (66879/250000)⟩, ⟨689, true, (33381/200000)⟩, ⟨456, true, (146489/1000000)⟩, ⟨467, true, (115913/1000000)⟩, ⟨267, true, (154893/1000000)⟩, ⟨246, true, (185257/500000)⟩, ⟨279, false, (517337/1000000)⟩, ⟨259, true, (507697/1000000)⟩, ⟨256, true, (196769/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 47, 50, 53, 55, 56, 57, 61, 65, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [30, 26, 37, 85, 15, 84, 40], ⟨146, true, (226069/1000000)⟩⟩, ⟨.polynomial 30, [40, 13, 85, 83, 27, 78, 59], ⟨469, true, (147497/500000)⟩⟩, ⟨.polynomial 30, [41, 14, 86, 84, 28, 79, 35], ⟨123, true, (232989/500000)⟩⟩, ⟨.polynomial 31, [45, 15, 87, 82, 44, 80, 61], ⟨569, true, (222979/1000000)⟩⟩, ⟨.polynomial 83, [1, 33, 21, 91, 92, 19, 55], ⟨347, true, (115943/1000000)⟩⟩, ⟨.polynomial 33, [30, 18, 32, 95, 99, 41, 68], ⟨256, true, (511/2500)⟩⟩, ⟨.polynomial 84, [94, 75, 22, 15, 27, 83, 63], ⟨168, true, (96411/1000000)⟩⟩, ⟨.polynomial 35, [32, 76, 31, 91, 101, 5, 63], ⟨69, true, (24447/200000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (24447/200000)⟩, ⟨168, true, (96411/1000000)⟩, ⟨256, true, (511/2500)⟩, ⟨347, true, (115943/1000000)⟩, ⟨569, true, (222979/1000000)⟩, ⟨123, true, (232989/500000)⟩, ⟨469, true, (147497/500000)⟩, ⟨146, true, (226069/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 85, [75, 33, 73], ⟨234, false, (32347/50000)⟩⟩, ⟨.polynomial 36, [16, 100, 96], ⟨24, true, (180163/500000)⟩⟩, ⟨.polynomial 63, [13, 41, 9], ⟨14, true, (515953/1000000)⟩⟩, ⟨.polynomial 38, [14, 3, 9], ⟨49, true, (567673/1000000)⟩⟩, ⟨.polynomial 64, [103, 13, 41], ⟨48, true, (361827/1000000)⟩⟩, ⟨.polynomial 39, [103, 5, 9], ⟨59, true, (219107/500000)⟩⟩, ⟨.polynomial 41, [24, 98, 19], ⟨239, true, (510393/1000000)⟩⟩, ⟨.polynomial 66, [102, 101, 29], ⟨245, true, (141761/500000)⟩⟩]
def state35 : List Endpoint := [⟨245, true, (141761/500000)⟩, ⟨239, true, (510393/1000000)⟩, ⟨59, true, (219107/500000)⟩, ⟨48, true, (361827/1000000)⟩, ⟨49, true, (567673/1000000)⟩, ⟨14, true, (515953/1000000)⟩, ⟨24, true, (180163/500000)⟩, ⟨234, false, (32347/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 86, [55, 25, 15], ⟨124, true, (365393/500000)⟩⟩, ⟨.polynomial 87, [11, 26, 30], ⟨125, true, (546007/1000000)⟩⟩, ⟨.polynomial 42, [12, 102, 14], ⟨259, true, (520379/1000000)⟩⟩, ⟨.polynomial 43, [28, 57, 49], ⟨127, true, (99259/250000)⟩⟩, ⟨.polynomial 79, [28, 104, 55], ⟨289, true, (486267/1000000)⟩⟩, ⟨.polynomial 67, [100, 98, 53], ⟨356, true, (3703/10000)⟩⟩, ⟨.polynomial 68, [9, 88], ⟨248, true, (189663/1000000)⟩⟩, ⟨.polynomial 44, [33, 57], ⟨237, true, (2187/12500)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (2187/12500)⟩, ⟨248, true, (189663/1000000)⟩, ⟨356, true, (3703/10000)⟩, ⟨289, true, (486267/1000000)⟩, ⟨127, true, (99259/250000)⟩, ⟨259, true, (520379/1000000)⟩, ⟨125, true, (546007/1000000)⟩, ⟨124, true, (365393/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [90, 111, 115, 31, 43, 78], ⟨279, false, (516831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [91, 112, 116, 32, 14, 8], ⟨147, true, (1191/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [92, 113, 117, 33, 14, 52], ⟨479, true, (127053/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [92, 22, 118, 55, 117, 5, 63], ⟨567, true, (138159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 106, 30, 56, 117, 40, 99], ⟨179, true, (11279/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [89, 25, 21, 119, 19, 13, 55], ⟨246, true, (377231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [90, 26, 22, 120, 37, 116, 52], ⟨267, true, (162183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [91, 27, 23, 121, 122, 45, 4], ⟨467, true, (29153/250000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (29153/250000)⟩, ⟨267, true, (162183/1000000)⟩, ⟨246, true, (377231/1000000)⟩, ⟨179, true, (11279/100000)⟩, ⟨567, true, (138159/1000000)⟩, ⟨479, true, (127053/500000)⟩, ⟨147, true, (1191/5000)⟩, ⟨279, false, (516831/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨467, true, (29153/250000)⟩, ⟨267, true, (162183/1000000)⟩, ⟨246, true, (377231/1000000)⟩, ⟨179, true, (11279/100000)⟩, ⟨567, true, (138159/1000000)⟩, ⟨479, true, (127053/500000)⟩, ⟨147, true, (1191/5000)⟩, ⟨279, false, (516831/1000000)⟩, ⟨237, true, (2187/12500)⟩, ⟨248, true, (189663/1000000)⟩, ⟨356, true, (3703/10000)⟩, ⟨289, true, (486267/1000000)⟩, ⟨127, true, (99259/250000)⟩, ⟨259, true, (520379/1000000)⟩, ⟨125, true, (546007/1000000)⟩, ⟨245, true, (141761/500000)⟩, ⟨239, true, (510393/1000000)⟩, ⟨59, true, (219107/500000)⟩, ⟨24, true, (180163/500000)⟩, ⟨234, false, (32347/50000)⟩, ⟨69, true, (24447/200000)⟩, ⟨168, true, (96411/1000000)⟩, ⟨256, true, (511/2500)⟩, ⟨347, true, (115943/1000000)⟩, ⟨469, true, (147497/500000)⟩, ⟨146, true, (226069/1000000)⟩, ⟨36, true, (203511/1000000)⟩, ⟨57, true, (195447/1000000)⟩, ⟨46, true, (37611/250000)⟩, ⟨367, true, (13287/125000)⟩, ⟨369, true, (180479/1000000)⟩, ⟨149, true, (107697/1000000)⟩, ⟨126, true, (134203/1000000)⟩, ⟨236, true, (118457/500000)⟩, ⟨189, true, (2861/25000)⟩, ⟨389, true, (68441/500000)⟩, ⟨138, true, (73339/500000)⟩, ⟨234, true, (188529/1000000)⟩, ⟨468, true, (336097/1000000)⟩, ⟨279, true, (387449/1000000)⟩, ⟨17, true, (176953/500000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨349, false, (809078873237/1000000000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 37, 38, 41, 42, 43, 48, 49, 50, 52, 54, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [57, 76, 84, 8, 91, 26, 88], ⟨67, true, (6679/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 76, 33, 34, 16, 82, 74], ⟨456, true, (146647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [58, 77, 34, 35, 16, 79], ⟨156, true, (215631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 78, 35, 36, 42, 77, 6], ⟨679, true, (142367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 79, 36, 37, 15, 39, 38], ⟨689, true, (172303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,2, false⟩, [59, 30, 37, 7, 23, 97], ⟨26, true, (11901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 31, 38, 8, 92, 84, 42], ⟨368, true, (23221/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 13, 19, 92, 93, 85, 43], ⟨378, true, (12337/125000)⟩⟩]
def state38 : List Endpoint := [⟨378, true, (12337/125000)⟩, ⟨368, true, (23221/200000)⟩, ⟨26, true, (11901/125000)⟩, ⟨689, true, (172303/1000000)⟩, ⟨679, true, (142367/1000000)⟩, ⟨156, true, (215631/1000000)⟩, ⟨456, true, (146647/1000000)⟩, ⟨67, true, (6679/62500)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [61, 8, 9, 93, 61], ⟨267, false, (266817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [62, 9, 10, 94, 24, 7], ⟨457, true, (98021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [62, 34, 92, 12, 47, 26], ⟨236, true, (30017/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 35, 93, 13, 20, 22], ⟨268, true, (229853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [64, 36, 94, 14, 66, 43], ⟨146, false, (179427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [65, 37, 95, 15, 65], ⟨469, false, (5057/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [66, 38, 96, 16, 65, 58, 83], ⟨156, false, (381213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [67, 20, 54, 100, 69, 46], ⟨147, false, (383609/1000000)⟩⟩]
def state39 : List Endpoint := [⟨147, false, (383609/1000000)⟩, ⟨156, false, (381213/1000000)⟩, ⟨469, false, (5057/12500)⟩, ⟨146, false, (179427/500000)⟩, ⟨268, true, (229853/1000000)⟩, ⟨236, true, (30017/125000)⟩, ⟨457, true, (98021/1000000)⟩, ⟨267, false, (266817/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [23, 12, 98, 17, 108, 56, 103], ⟨16, true, (34987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 22, 91, 40, 92, 42, 84], ⟨167, true, (21659/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 22, 47, 94, 96, 90, 56], ⟨478, true, (127543/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [62, 85, 87, 23, 109, 45, 61], ⟨37, true, (193679/1000000)⟩⟩, ⟨.polynomial 46, [20, 16], ⟨249, true, (765829/1000000)⟩⟩, ⟨.polynomial 70, [49, 4, 46], ⟨14, true, (516461/1000000)⟩⟩, ⟨.polynomial 1, [5, 21, 4], ⟨17, true, (355107/1000000)⟩⟩, ⟨.polynomial 2, [12, 55, 98], ⟨123, true, (467339/1000000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (467339/1000000)⟩, ⟨17, true, (355107/1000000)⟩, ⟨14, true, (516461/1000000)⟩, ⟨249, true, (765829/1000000)⟩, ⟨37, true, (193679/1000000)⟩, ⟨478, true, (127543/1000000)⟩, ⟨167, true, (21659/200000)⟩, ⟨16, true, (34987/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 3, [13, 106, 54], ⟨239, true, (102723/200000)⟩⟩, ⟨.polynomial 49, [110, 109, 15], ⟨245, true, (284021/1000000)⟩⟩, ⟨.polynomial 88, [28, 58, 51], ⟨124, true, (737503/1000000)⟩⟩, ⟨.polynomial 80, [49, 59, 24], ⟨125, true, (277117/500000)⟩⟩, ⟨.polynomial 73, [60, 29, 10], ⟨127, true, (404681/1000000)⟩⟩, ⟨.polynomial 89, [61, 17, 50], ⟨128, true, (460467/1000000)⟩⟩, ⟨.polynomial 50, [31, 112, 26], ⟨279, true, (7951/20000)⟩⟩, ⟨.polynomial 51, [19, 113, 26], ⟨289, true, (123789/250000)⟩⟩]
def state41 : List Endpoint := [⟨289, true, (123789/250000)⟩, ⟨279, true, (7951/20000)⟩, ⟨128, true, (460467/1000000)⟩, ⟨127, true, (404681/1000000)⟩, ⟨125, true, (277117/500000)⟩, ⟨124, true, (737503/1000000)⟩, ⟨245, true, (284021/1000000)⟩, ⟨239, true, (102723/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [55, 106, 37], ⟨349, true, (463049/1000000)⟩⟩, ⟨.polynomial 54, [33, 14, 99], ⟨468, true, (67431/200000)⟩⟩, ⟨.polynomial 57, [52, 117, 126, 13, 88], ⟨29, true, (63019/500000)⟩⟩, ⟨.polynomial 74, [121, 14, 10, 44, 83], ⟨234, true, (96907/500000)⟩⟩, ⟨.polynomial 10, [12, 114, 122, 116, 55], ⟨138, true, (149757/1000000)⟩⟩, ⟨.polynomial 11, [123, 4, 12, 115, 56], ⟨389, true, (140399/1000000)⟩⟩, ⟨.polynomial 13, [16, 123, 127, 11, 102], ⟨147, true, (11979/50000)⟩⟩, ⟨.polynomial 59, [13, 39, 124, 37, 92], ⟨457, true, (98143/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (98143/1000000)⟩, ⟨147, true, (11979/50000)⟩, ⟨389, true, (140399/1000000)⟩, ⟨138, true, (149757/1000000)⟩, ⟨234, true, (96907/500000)⟩, ⟨29, true, (63019/500000)⟩, ⟨468, true, (67431/200000)⟩, ⟨349, true, (463049/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨457, true, (98143/1000000)⟩, ⟨147, true, (11979/50000)⟩, ⟨389, true, (140399/1000000)⟩, ⟨138, true, (149757/1000000)⟩, ⟨234, true, (96907/500000)⟩, ⟨29, true, (63019/500000)⟩, ⟨468, true, (67431/200000)⟩, ⟨289, true, (123789/250000)⟩, ⟨279, true, (7951/20000)⟩, ⟨128, true, (460467/1000000)⟩, ⟨127, true, (404681/1000000)⟩, ⟨125, true, (277117/500000)⟩, ⟨124, true, (737503/1000000)⟩, ⟨245, true, (284021/1000000)⟩, ⟨123, true, (467339/1000000)⟩, ⟨17, true, (355107/1000000)⟩, ⟨14, true, (516461/1000000)⟩, ⟨249, true, (765829/1000000)⟩, ⟨37, true, (193679/1000000)⟩, ⟨478, true, (127543/1000000)⟩, ⟨167, true, (21659/200000)⟩, ⟨16, true, (34987/250000)⟩, ⟨147, false, (383609/1000000)⟩, ⟨156, false, (381213/1000000)⟩, ⟨469, false, (5057/12500)⟩, ⟨146, false, (179427/500000)⟩, ⟨267, false, (266817/1000000)⟩, ⟨378, true, (12337/125000)⟩, ⟨368, true, (23221/200000)⟩, ⟨26, true, (11901/125000)⟩, ⟨689, true, (172303/1000000)⟩, ⟨456, true, (146647/1000000)⟩, ⟨67, true, (6679/62500)⟩, ⟨467, true, (29153/250000)⟩, ⟨267, true, (162183/1000000)⟩, ⟨246, true, (377231/1000000)⟩, ⟨279, false, (516831/1000000)⟩, ⟨248, true, (189663/1000000)⟩, ⟨356, true, (3703/10000)⟩, ⟨259, true, (520379/1000000)⟩, ⟨59, true, (219107/500000)⟩, ⟨24, true, (180163/500000)⟩, ⟨69, true, (24447/200000)⟩, ⟨256, true, (511/2500)⟩, ⟨146, true, (226069/1000000)⟩, ⟨57, true, (195447/1000000)⟩, ⟨46, true, (37611/250000)⟩, ⟨369, true, (180479/1000000)⟩, ⟨126, true, (134203/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96165483867/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (67943759661/200000000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 47, 49, 50, 53, 57, 58, 60, 62, 65, 67, 68, 70, 72, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 16, [11, 82, 48, 84, 63], ⟨156, true, (27101/125000)⟩⟩, ⟨.polynomial 90, [49, 4, 10, 83, 64], ⟨168, true, (24213/250000)⟩⟩, ⟨.polynomial 17, [86, 76, 84, 78, 25], ⟨139, true, (37007/200000)⟩⟩, ⟨.polynomial 75, [80, 77, 79, 1, 26], ⟨189, true, (117469/1000000)⟩⟩, ⟨.polynomial 81, [50, 2, 25, 10, 29], ⟨68, true, (172089/1000000)⟩⟩, ⟨.polynomial 76, [40, 52, 94, 91, 29], ⟨236, true, (246381/1000000)⟩⟩, ⟨.polynomial 77, [41, 80, 95, 50, 30], ⟨126, true, (69343/500000)⟩⟩, ⟨.polynomial 78, [42, 37, 96, 13, 31], ⟨268, true, (29771/125000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (29771/125000)⟩, ⟨126, true, (69343/500000)⟩, ⟨236, true, (246381/1000000)⟩, ⟨68, true, (172089/1000000)⟩, ⟨189, true, (117469/1000000)⟩, ⟨139, true, (37007/200000)⟩, ⟨168, true, (24213/250000)⟩, ⟨156, true, (27101/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 18, [104, 18, 23, 100, 30], ⟨27, true, (92099/500000)⟩⟩, ⟨.polynomial 19, [26, 85, 99, 87, 66], ⟨149, true, (108131/1000000)⟩⟩, ⟨.polynomial 23, [92, 50, 84, 107, 7, 105, 77], ⟨369, true, (182157/1000000)⟩⟩, ⟨.polynomial 24, [84, 108, 38, 106, 39, 56, 77], ⟨367, true, (10721/100000)⟩⟩, ⟨.polynomial 25, [25, 54, 90, 41, 29, 107, 69], ⟨46, true, (38147/250000)⟩⟩, ⟨.polynomial 26, [26, 28, 93, 4, 24, 109, 74], ⟨57, true, (19991/100000)⟩⟩, ⟨.polynomial 82, [46, 51, 87, 55, 9, 106, 74], ⟨78, true, (14647/100000)⟩⟩, ⟨.polynomial 91, [112, 8, 53, 113, 110, 29, 73], ⟨36, true, (26161/125000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (26161/125000)⟩, ⟨78, true, (14647/100000)⟩, ⟨57, true, (19991/100000)⟩, ⟨46, true, (38147/250000)⟩, ⟨367, true, (10721/100000)⟩, ⟨369, true, (182157/1000000)⟩, ⟨149, true, (108131/1000000)⟩, ⟨27, true, (92099/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [36, 33, 49, 106, 17, 105, 52], ⟨146, true, (57037/250000)⟩⟩, ⟨.polynomial 30, [52, 14, 106, 104, 34, 99, 80], ⟨469, true, (149651/500000)⟩⟩, ⟨.polynomial 30, [53, 15, 107, 105, 35, 100, 42], ⟨123, true, (60079/125000)⟩⟩, ⟨.polynomial 31, [62, 16, 108, 103, 58, 101, 82], ⟨569, true, (227973/1000000)⟩⟩, ⟨.polynomial 92, [118, 53, 13, 116, 41, 112, 42], ⟨26, true, (95821/1000000)⟩⟩, ⟨.polynomial 83, [2, 40, 24, 113, 114, 22, 77], ⟨347, true, (14883/125000)⟩⟩, ⟨.polynomial 33, [63, 21, 34, 117, 120, 53, 90], ⟨256, true, (53381/250000)⟩⟩, ⟨.polynomial 84, [116, 97, 25, 16, 30, 105, 85], ⟨168, true, (100057/1000000)⟩⟩]
def state45 : List Endpoint := [⟨168, true, (100057/1000000)⟩, ⟨256, true, (53381/250000)⟩, ⟨347, true, (14883/125000)⟩, ⟨26, true, (95821/1000000)⟩, ⟨569, true, (227973/1000000)⟩, ⟨123, true, (60079/125000)⟩, ⟨469, true, (149651/500000)⟩, ⟨146, true, (57037/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨168, true, (100057/1000000)⟩, ⟨256, true, (53381/250000)⟩, ⟨347, true, (14883/125000)⟩, ⟨26, true, (95821/1000000)⟩, ⟨569, true, (227973/1000000)⟩, ⟨123, true, (60079/125000)⟩, ⟨469, true, (149651/500000)⟩, ⟨146, true, (57037/250000)⟩, ⟨36, true, (26161/125000)⟩, ⟨78, true, (14647/100000)⟩, ⟨57, true, (19991/100000)⟩, ⟨46, true, (38147/250000)⟩, ⟨367, true, (10721/100000)⟩, ⟨369, true, (182157/1000000)⟩, ⟨149, true, (108131/1000000)⟩, ⟨27, true, (92099/500000)⟩, ⟨268, true, (29771/125000)⟩, ⟨126, true, (69343/500000)⟩, ⟨236, true, (246381/1000000)⟩, ⟨189, true, (117469/1000000)⟩, ⟨139, true, (37007/200000)⟩, ⟨156, true, (27101/125000)⟩, ⟨457, true, (98143/1000000)⟩, ⟨389, true, (140399/1000000)⟩, ⟨138, true, (149757/1000000)⟩, ⟨234, true, (96907/500000)⟩, ⟨29, true, (63019/500000)⟩, ⟨468, true, (67431/200000)⟩, ⟨279, true, (7951/20000)⟩, ⟨17, true, (355107/1000000)⟩, ⟨14, true, (516461/1000000)⟩, ⟨37, true, (193679/1000000)⟩, ⟨478, true, (127543/1000000)⟩, ⟨167, true, (21659/200000)⟩, ⟨16, true, (34987/250000)⟩, ⟨156, false, (381213/1000000)⟩, ⟨267, false, (266817/1000000)⟩, ⟨689, true, (172303/1000000)⟩, ⟨456, true, (146647/1000000)⟩, ⟨267, true, (162183/1000000)⟩, ⟨246, true, (377231/1000000)⟩, ⟨24, true, (180163/500000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨345, true, (123847/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 29, 30, 32, 39, 40, 42, 43, 44, 45, 47, 50, 54, 55, 58, 59, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [41, 67, 30, 80, 89, 6, 54], ⟨69, true, (31201/250000)⟩⟩, ⟨.polynomial 85, [66, 42, 64], ⟨234, false, (316681/500000)⟩⟩, ⟨.polynomial 36, [17, 89, 85], ⟨24, true, (185099/500000)⟩⟩, ⟨.polynomial 63, [14, 37, 10], ⟨14, true, (130171/250000)⟩⟩, ⟨.polynomial 38, [15, 3, 10], ⟨49, true, (288347/500000)⟩⟩, ⟨.polynomial 64, [92, 14, 37], ⟨48, true, (367013/1000000)⟩⟩, ⟨.polynomial 39, [92, 5, 10], ⟨59, true, (445777/1000000)⟩⟩, ⟨.polynomial 41, [25, 87, 20], ⟨239, true, (260769/500000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (260769/500000)⟩, ⟨59, true, (445777/1000000)⟩, ⟨48, true, (367013/1000000)⟩, ⟨49, true, (288347/500000)⟩, ⟨14, true, (130171/250000)⟩, ⟨24, true, (185099/500000)⟩, ⟨234, false, (316681/500000)⟩, ⟨69, true, (31201/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [91, 90, 30], ⟨245, true, (284143/1000000)⟩⟩, ⟨.polynomial 86, [49, 26, 16], ⟨124, true, (148813/200000)⟩⟩, ⟨.polynomial 93, [50, 90, 16], ⟨249, true, (769533/1000000)⟩⟩, ⟨.polynomial 87, [12, 28, 32], ⟨125, true, (284509/500000)⟩⟩, ⟨.polynomial 42, [13, 92, 16], ⟨259, true, (534497/1000000)⟩⟩, ⟨.polynomial 43, [30, 52, 46], ⟨127, true, (102291/250000)⟩⟩, ⟨.polynomial 94, [31, 30, 14], ⟨128, true, (476911/1000000)⟩⟩, ⟨.polynomial 79, [31, 95, 52], ⟨289, true, (503471/1000000)⟩⟩]
def state47 : List Endpoint := [⟨289, true, (503471/1000000)⟩, ⟨128, true, (476911/1000000)⟩, ⟨127, true, (102291/250000)⟩, ⟨259, true, (534497/1000000)⟩, ⟨125, true, (284509/500000)⟩, ⟨249, true, (769533/1000000)⟩, ⟨124, true, (148813/200000)⟩, ⟨245, true, (284143/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 67, [92, 90, 51], ⟨356, true, (188629/500000)⟩⟩, ⟨.polynomial 68, [11, 81], ⟨248, true, (192381/1000000)⟩⟩, ⟨.polynomial 44, [36, 54], ⟨237, true, (4553/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [83, 102, 106, 34, 45, 71], ⟨279, false, (258219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [84, 103, 107, 35, 16, 10], ⟨147, true, (241641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [85, 104, 108, 36, 16, 10], ⟨479, true, (32151/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [86, 105, 109, 37, 15, 9, 92], ⟨579, true, (15297/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [86, 25, 110, 54, 109, 6, 61], ⟨567, true, (17379/125000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (17379/125000)⟩, ⟨579, true, (15297/62500)⟩, ⟨479, true, (32151/125000)⟩, ⟨147, true, (241641/1000000)⟩, ⟨279, false, (258219/500000)⟩, ⟨237, true, (4553/25000)⟩, ⟨248, true, (192381/1000000)⟩, ⟨356, true, (188629/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 99, 34, 55, 109, 44, 93], ⟨179, true, (113999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [85, 46, 59, 111, 40, 107, 11], ⟨267, true, (8387/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [84, 30, 25, 112, 23, 17, 15], ⟨246, true, (95643/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [85, 31, 26, 113, 114, 49, 5], ⟨467, true, (58593/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [85, 103, 110, 9, 31, 36, 114], ⟨67, true, (107943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [85, 103, 46, 47, 20, 108, 101], ⟨456, true, (146737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [86, 104, 47, 48, 20, 108], ⟨146, true, (229139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [87, 105, 48, 49, 19, 107], ⟨156, true, (223517/1000000)⟩⟩]
def state49 : List Endpoint := [⟨156, true, (223517/1000000)⟩, ⟨146, true, (229139/1000000)⟩, ⟨456, true, (146737/1000000)⟩, ⟨67, true, (107943/1000000)⟩, ⟨467, true, (58593/500000)⟩, ⟨246, true, (95643/250000)⟩, ⟨267, true, (8387/50000)⟩, ⟨179, true, (113999/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨156, true, (223517/1000000)⟩, ⟨146, true, (229139/1000000)⟩, ⟨456, true, (146737/1000000)⟩, ⟨67, true, (107943/1000000)⟩, ⟨467, true, (58593/500000)⟩, ⟨246, true, (95643/250000)⟩, ⟨267, true, (8387/50000)⟩, ⟨179, true, (113999/1000000)⟩, ⟨567, true, (17379/125000)⟩, ⟨579, true, (15297/62500)⟩, ⟨479, true, (32151/125000)⟩, ⟨147, true, (241641/1000000)⟩, ⟨279, false, (258219/500000)⟩, ⟨248, true, (192381/1000000)⟩, ⟨356, true, (188629/500000)⟩, ⟨289, true, (503471/1000000)⟩, ⟨128, true, (476911/1000000)⟩, ⟨127, true, (102291/250000)⟩, ⟨259, true, (534497/1000000)⟩, ⟨245, true, (284143/1000000)⟩, ⟨239, true, (260769/500000)⟩, ⟨24, true, (185099/500000)⟩, ⟨234, false, (316681/500000)⟩, ⟨69, true, (31201/250000)⟩, ⟨256, true, (53381/250000)⟩, ⟨347, true, (14883/125000)⟩, ⟨123, true, (60079/125000)⟩, ⟨469, true, (149651/500000)⟩, ⟨36, true, (26161/125000)⟩, ⟨57, true, (19991/100000)⟩, ⟨46, true, (38147/250000)⟩, ⟨367, true, (10721/100000)⟩, ⟨369, true, (182157/1000000)⟩, ⟨149, true, (108131/1000000)⟩, ⟨126, true, (69343/500000)⟩, ⟨236, true, (246381/1000000)⟩, ⟨189, true, (117469/1000000)⟩, ⟨389, true, (140399/1000000)⟩, ⟨138, true, (149757/1000000)⟩, ⟨234, true, (96907/500000)⟩, ⟨468, true, (67431/200000)⟩, ⟨279, true, (7951/20000)⟩, ⟨17, true, (355107/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨38, true, (47579/500000)⟩, ⟨568, false, (640629171969/1000000000000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 23, 24, 29, 30, 31, 33, 34, 37, 38, 40, 42, 43, 44, 45, 46, 49, 50, 51, 55, 56, 57, 59, 60, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 1,8, true⟩, [57, 75, 34, 35, 16, 38], ⟨168, true, (1253/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 76, 35, 36, 42, 75, 8], ⟨679, true, (1807/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 77, 36, 37, 17, 39, 38], ⟨689, true, (8881/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,2, false⟩, [58, 4, 37, 8, 24, 92], ⟨26, true, (99181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 5, 38, 9, 88, 82, 42], ⟨368, true, (7361/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 16, 22, 88, 89, 83, 43], ⟨378, true, (49511/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [60, 10, 12, 89, 60], ⟨267, false, (266243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [61, 11, 13, 90, 26, 9], ⟨457, true, (98533/1000000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (98533/1000000)⟩, ⟨267, false, (266243/1000000)⟩, ⟨378, true, (49511/500000)⟩, ⟨368, true, (7361/62500)⟩, ⟨26, true, (99181/1000000)⟩, ⟨689, true, (8881/50000)⟩, ⟨679, true, (1807/12500)⟩, ⟨168, true, (1253/12500)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [61, 35, 88, 13, 47, 28], ⟨236, true, (15543/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [62, 36, 89, 14, 22, 24], ⟨268, true, (48127/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 37, 90, 15, 65, 43], ⟨146, false, (22041/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [64, 38, 91, 16, 64], ⟨469, false, (399219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [65, 39, 92, 17, 64, 58, 82], ⟨156, false, (1174/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [66, 23, 54, 96, 68, 46], ⟨147, false, (93361/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [26, 12, 94, 20, 103, 56, 99], ⟨16, true, (701/5000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, false⟩, [27, 13, 95, 21, 34, 7, 86], ⟨456, true, (59/400)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (59/400)⟩, ⟨16, true, (701/5000)⟩, ⟨147, false, (93361/250000)⟩, ⟨156, false, (1174/3125)⟩, ⟨469, false, (399219/1000000)⟩, ⟨146, false, (22041/62500)⟩, ⟨268, true, (48127/200000)⟩, ⟨236, true, (15543/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 24, 47, 92, 94, 88, 56], ⟨478, true, (127693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [64, 26, 91, 93, 92, 17, 85], ⟨167, true, (54567/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 85, 87, 26, 106, 46, 62], ⟨37, true, (97259/500000)⟩⟩, ⟨.polynomial 70, [49, 4, 20], ⟨14, true, (521927/1000000)⟩⟩, ⟨.polynomial 1, [5, 23, 2], ⟨17, true, (357277/1000000)⟩⟩, ⟨.polynomial 3, [12, 101, 53], ⟨239, true, (104769/200000)⟩⟩, ⟨.polynomial 49, [105, 104, 14], ⟨245, true, (284533/1000000)⟩⟩, ⟨.polynomial 88, [28, 57, 24], ⟨124, true, (750397/1000000)⟩⟩]
def state52 : List Endpoint := [⟨124, true, (750397/1000000)⟩, ⟨245, true, (284533/1000000)⟩, ⟨239, true, (104769/200000)⟩, ⟨17, true, (357277/1000000)⟩, ⟨14, true, (521927/1000000)⟩, ⟨37, true, (97259/500000)⟩, ⟨167, true, (54567/500000)⟩, ⟨478, true, (127693/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 95, [29, 104, 51], ⟨249, true, (387437/500000)⟩⟩, ⟨.polynomial 80, [49, 59, 25], ⟨125, true, (575727/1000000)⟩⟩, ⟨.polynomial 73, [60, 32, 8], ⟨127, true, (10389/25000)⟩⟩, ⟨.polynomial 89, [61, 17, 26], ⟨128, true, (479561/1000000)⟩⟩, ⟨.polynomial 50, [34, 108, 26], ⟨279, true, (4053/10000)⟩⟩, ⟨.polynomial 51, [19, 109, 26], ⟨289, true, (102251/200000)⟩⟩, ⟨.polynomial 96, [55, 61, 34], ⟨346, true, (17173/50000)⟩⟩, ⟨.polynomial 52, [56, 105, 41], ⟨349, true, (58659/125000)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (58659/125000)⟩, ⟨346, true, (17173/50000)⟩, ⟨289, true, (102251/200000)⟩, ⟨279, true, (4053/10000)⟩, ⟨128, true, (479561/1000000)⟩, ⟨127, true, (10389/25000)⟩, ⟨125, true, (575727/1000000)⟩, ⟨249, true, (387437/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨349, true, (58659/125000)⟩, ⟨346, true, (17173/50000)⟩, ⟨289, true, (102251/200000)⟩, ⟨279, true, (4053/10000)⟩, ⟨128, true, (479561/1000000)⟩, ⟨127, true, (10389/25000)⟩, ⟨125, true, (575727/1000000)⟩, ⟨249, true, (387437/500000)⟩, ⟨124, true, (750397/1000000)⟩, ⟨245, true, (284533/1000000)⟩, ⟨239, true, (104769/200000)⟩, ⟨17, true, (357277/1000000)⟩, ⟨14, true, (521927/1000000)⟩, ⟨37, true, (97259/500000)⟩, ⟨167, true, (54567/500000)⟩, ⟨478, true, (127693/1000000)⟩, ⟨456, true, (59/400)⟩, ⟨16, true, (701/5000)⟩, ⟨147, false, (93361/250000)⟩, ⟨156, false, (1174/3125)⟩, ⟨469, false, (399219/1000000)⟩, ⟨146, false, (22041/62500)⟩, ⟨267, false, (266243/1000000)⟩, ⟨378, true, (49511/500000)⟩, ⟨368, true, (7361/62500)⟩, ⟨26, true, (99181/1000000)⟩, ⟨689, true, (8881/50000)⟩, ⟨67, true, (107943/1000000)⟩, ⟨467, true, (58593/500000)⟩, ⟨246, true, (95643/250000)⟩, ⟨267, true, (8387/50000)⟩, ⟨279, false, (258219/500000)⟩, ⟨248, true, (192381/1000000)⟩, ⟨356, true, (188629/500000)⟩, ⟨259, true, (534497/1000000)⟩, ⟨24, true, (185099/500000)⟩, ⟨234, false, (316681/500000)⟩, ⟨69, true, (31201/250000)⟩, ⟨256, true, (53381/250000)⟩, ⟨123, true, (60079/125000)⟩, ⟨57, true, (19991/100000)⟩, ⟨46, true, (38147/250000)⟩, ⟨369, true, (182157/1000000)⟩, ⟨126, true, (69343/500000)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨289, false, (108761269499/125000000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨239, false, (741269/1000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 35, 36, 37, 38, 44, 45, 46, 50, 53, 54, 55, 56, 58, 61, 62, 64, 66, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [28, 15, 66], ⟨468, true, (337879/1000000)⟩⟩, ⟨.polynomial 57, [36, 80, 88, 8, 55], ⟨29, true, (4007/31250)⟩⟩, ⟨.polynomial 74, [84, 9, 12, 34, 50], ⟨234, true, (198647/1000000)⟩⟩, ⟨.polynomial 10, [42, 79, 85, 80, 39], ⟨138, true, (154919/1000000)⟩⟩, ⟨.polynomial 11, [86, 4, 14, 80, 40], ⟨389, true, (4557/31250)⟩⟩, ⟨.polynomial 13, [17, 86, 90, 13, 69], ⟨147, true, (15193/62500)⟩⟩, ⟨.polynomial 59, [15, 34, 87, 22, 59], ⟨457, true, (49389/500000)⟩⟩, ⟨.polynomial 97, [15, 80, 50, 84, 63], ⟨146, true, (115023/500000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (115023/500000)⟩, ⟨457, true, (49389/500000)⟩, ⟨147, true, (15193/62500)⟩, ⟨389, true, (4557/31250)⟩, ⟨138, true, (154919/1000000)⟩, ⟨234, true, (198647/1000000)⟩, ⟨29, true, (4007/31250)⟩, ⟨468, true, (337879/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 16, [14, 81, 51, 83, 64], ⟨156, true, (224477/1000000)⟩⟩, ⟨.polynomial 90, [52, 5, 13, 82, 65], ⟨168, true, (101721/1000000)⟩⟩, ⟨.polynomial 17, [85, 77, 83, 78, 29], ⟨139, true, (2347/12500)⟩⟩, ⟨.polynomial 81, [52, 1, 28, 10, 32], ⟨68, true, (89169/500000)⟩⟩, ⟨.polynomial 76, [41, 54, 90, 13, 32], ⟨236, true, (254571/1000000)⟩⟩, ⟨.polynomial 77, [42, 80, 91, 5, 33], ⟨126, true, (17839/125000)⟩⟩, ⟨.polynomial 78, [43, 40, 92, 13, 34], ⟨268, true, (248923/1000000)⟩⟩, ⟨.polynomial 18, [100, 20, 26, 96, 33], ⟨27, true, (96231/500000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (96231/500000)⟩, ⟨268, true, (248923/1000000)⟩, ⟨126, true, (17839/125000)⟩, ⟨236, true, (254571/1000000)⟩, ⟨68, true, (89169/500000)⟩, ⟨139, true, (2347/12500)⟩, ⟨168, true, (101721/1000000)⟩, ⟨156, true, (224477/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 24, [82, 102, 39, 100, 40, 56, 75], ⟨367, true, (108219/1000000)⟩⟩, ⟨.polynomial 25, [26, 54, 86, 42, 24, 101, 67], ⟨46, true, (38813/250000)⟩⟩, ⟨.polynomial 26, [27, 29, 89, 2, 24, 103, 72], ⟨57, true, (20427/100000)⟩⟩, ⟨.polynomial 82, [46, 51, 85, 54, 7, 100, 72], ⟨78, true, (75331/500000)⟩⟩, ⟨.polynomial 98, [93, 27, 87, 17, 9, 49, 74], ⟨369, true, (23159/125000)⟩⟩, ⟨.polynomial 91, [107, 7, 54, 108, 105, 60, 72], ⟨36, true, (214899/1000000)⟩⟩, ⟨.polynomial 60, [36, 29, 50, 101, 16, 100, 53], ⟨146, true, (23223/100000)⟩⟩, ⟨.polynomial 30, [52, 12, 101, 100, 30, 96, 79], ⟨469, true, (151861/500000)⟩⟩]
def state56 : List Endpoint := [⟨469, true, (151861/500000)⟩, ⟨146, true, (23223/100000)⟩, ⟨36, true, (214899/1000000)⟩, ⟨369, true, (23159/125000)⟩, ⟨78, true, (75331/500000)⟩, ⟨57, true, (20427/100000)⟩, ⟨46, true, (38813/250000)⟩, ⟨367, true, (108219/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [53, 13, 102, 101, 31, 97, 44], ⟨123, true, (30891/62500)⟩⟩, ⟨.polynomial 31, [63, 14, 103, 100, 59, 98, 81], ⟨569, true, (14593/62500)⟩⟩, ⟨.polynomial 92, [113, 54, 12, 111, 43, 107, 44], ⟨26, true, (99637/1000000)⟩⟩, ⟨.polynomial 83, [2, 42, 23, 108, 109, 21, 76], ⟨347, true, (122261/1000000)⟩⟩, ⟨.polynomial 33, [63, 19, 36, 112, 115, 44, 89], ⟨256, true, (221857/1000000)⟩⟩, ⟨.polynomial 84, [111, 96, 24, 15, 31, 102, 84], ⟨168, true, (25971/250000)⟩⟩, ⟨.polynomial 35, [65, 97, 42, 108, 117, 6, 84], ⟨69, true, (126901/1000000)⟩⟩, ⟨.polynomial 85, [96, 66, 94], ⟨234, false, (62349/100000)⟩⟩]
def state57 : List Endpoint := [⟨234, false, (62349/100000)⟩, ⟨69, true, (126901/1000000)⟩, ⟨168, true, (25971/250000)⟩, ⟨256, true, (221857/1000000)⟩, ⟨347, true, (122261/1000000)⟩, ⟨26, true, (99637/1000000)⟩, ⟨569, true, (14593/62500)⟩, ⟨123, true, (30891/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨234, false, (62349/100000)⟩, ⟨69, true, (126901/1000000)⟩, ⟨168, true, (25971/250000)⟩, ⟨256, true, (221857/1000000)⟩, ⟨347, true, (122261/1000000)⟩, ⟨26, true, (99637/1000000)⟩, ⟨569, true, (14593/62500)⟩, ⟨123, true, (30891/62500)⟩, ⟨469, true, (151861/500000)⟩, ⟨146, true, (23223/100000)⟩, ⟨36, true, (214899/1000000)⟩, ⟨369, true, (23159/125000)⟩, ⟨78, true, (75331/500000)⟩, ⟨57, true, (20427/100000)⟩, ⟨46, true, (38813/250000)⟩, ⟨367, true, (108219/1000000)⟩, ⟨27, true, (96231/500000)⟩, ⟨268, true, (248923/1000000)⟩, ⟨126, true, (17839/125000)⟩, ⟨236, true, (254571/1000000)⟩, ⟨139, true, (2347/12500)⟩, ⟨156, true, (224477/1000000)⟩, ⟨457, true, (49389/500000)⟩, ⟨138, true, (154919/1000000)⟩, ⟨29, true, (4007/31250)⟩, ⟨468, true, (337879/1000000)⟩, ⟨279, true, (4053/10000)⟩, ⟨17, true, (357277/1000000)⟩, ⟨37, true, (97259/500000)⟩, ⟨167, true, (54567/500000)⟩, ⟨478, true, (127693/1000000)⟩, ⟨456, true, (59/400)⟩, ⟨16, true, (701/5000)⟩, ⟨156, false, (1174/3125)⟩, ⟨267, false, (266243/1000000)⟩, ⟨689, true, (8881/50000)⟩, ⟨246, true, (95643/250000)⟩, ⟨267, true, (8387/50000)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 28, 30, 31, 35, 43, 45, 46, 47, 48, 49, 51, 54, 58, 61, 62, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 36, [16, 77, 73], ⟨24, true, (189231/500000)⟩⟩, ⟨.polynomial 63, [15, 33, 10], ⟨14, true, (263841/500000)⟩⟩, ⟨.polynomial 38, [16, 3, 10], ⟨49, true, (4687/8000)⟩⟩, ⟨.polynomial 64, [80, 15, 33], ⟨48, true, (74271/200000)⟩⟩, ⟨.polynomial 39, [80, 5, 10], ⟨59, true, (453389/1000000)⟩⟩, ⟨.polynomial 66, [78, 77, 27], ⟨245, true, (142389/500000)⟩⟩, ⟨.polynomial 86, [42, 24, 15], ⟨124, true, (378757/500000)⟩⟩, ⟨.polynomial 93, [43, 77, 15], ⟨249, true, (389647/500000)⟩⟩]
def state58 : List Endpoint := [⟨249, true, (389647/500000)⟩, ⟨124, true, (378757/500000)⟩, ⟨245, true, (142389/500000)⟩, ⟨59, true, (453389/1000000)⟩, ⟨48, true, (74271/200000)⟩, ⟨49, true, (4687/8000)⟩, ⟨14, true, (263841/500000)⟩, ⟨24, true, (189231/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 87, [11, 26, 29], ⟨125, true, (294523/500000)⟩⟩, ⟨.polynomial 42, [12, 79, 15], ⟨259, true, (109669/200000)⟩⟩, ⟨.polynomial 43, [28, 47, 39], ⟨127, true, (209793/500000)⟩⟩, ⟨.polynomial 94, [29, 28, 13], ⟨128, true, (495519/1000000)⟩⟩, ⟨.polynomial 79, [29, 82, 47], ⟨289, true, (519543/1000000)⟩⟩, ⟨.polynomial 67, [80, 78, 46], ⟨356, true, (382791/1000000)⟩⟩, ⟨.polynomial 68, [10, 70], ⟨248, true, (194657/1000000)⟩⟩, ⟨.polynomial 44, [34, 49], ⟨237, true, (188317/1000000)⟩⟩]
def state59 : List Endpoint := [⟨237, true, (188317/1000000)⟩, ⟨248, true, (194657/1000000)⟩, ⟨356, true, (382791/1000000)⟩, ⟨289, true, (519543/1000000)⟩, ⟨128, true, (495519/1000000)⟩, ⟨127, true, (209793/500000)⟩, ⟨259, true, (109669/200000)⟩, ⟨125, true, (294523/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [72, 89, 93, 32, 40, 61], ⟨279, false, (25801/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [73, 90, 94, 33, 15, 10], ⟨147, true, (245547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [74, 91, 95, 34, 15, 10], ⟨479, true, (260827/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [75, 92, 96, 35, 14, 9, 80], ⟨579, true, (248853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [75, 24, 97, 48, 96, 6, 51], ⟨567, true, (139939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 87, 34, 49, 96, 41, 81], ⟨179, true, (28773/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [74, 43, 54, 98, 38, 94, 11], ⟨267, true, (21637/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [73, 29, 24, 99, 22, 17, 15], ⟨246, true, (193963/500000)⟩⟩]
def state60 : List Endpoint := [⟨246, true, (193963/500000)⟩, ⟨267, true, (21637/125000)⟩, ⟨179, true, (28773/250000)⟩, ⟨567, true, (139939/1000000)⟩, ⟨579, true, (248853/1000000)⟩, ⟨479, true, (260827/1000000)⟩, ⟨147, true, (245547/1000000)⟩, ⟨279, false, (25801/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [74, 30, 25, 100, 101, 46, 5], ⟨467, true, (117837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [74, 91, 97, 9, 30, 35, 101], ⟨67, true, (54563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [74, 91, 44, 45, 19, 95], ⟨146, true, (3666/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [75, 92, 45, 46, 18, 94], ⟨156, true, (57627/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,8, true⟩, [76, 93, 46, 47, 16, 51], ⟨168, true, (20993/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 94, 47, 48, 55, 93, 7], ⟨679, true, (146363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,2, false⟩, [77, 3, 48, 6, 29, 109], ⟨26, true, (20559/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 4, 49, 7, 105, 99, 54], ⟨368, true, (15051/125000)⟩⟩]
def state61 : List Endpoint := [⟨368, true, (15051/125000)⟩, ⟨26, true, (20559/200000)⟩, ⟨679, true, (146363/1000000)⟩, ⟨168, true, (20993/200000)⟩, ⟨156, true, (57627/250000)⟩, ⟨146, true, (3666/15625)⟩, ⟨67, true, (54563/500000)⟩, ⟨467, true, (117837/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨368, true, (15051/125000)⟩, ⟨26, true, (20559/200000)⟩, ⟨679, true, (146363/1000000)⟩, ⟨168, true, (20993/200000)⟩, ⟨156, true, (57627/250000)⟩, ⟨146, true, (3666/15625)⟩, ⟨67, true, (54563/500000)⟩, ⟨467, true, (117837/1000000)⟩, ⟨246, true, (193963/500000)⟩, ⟨267, true, (21637/125000)⟩, ⟨567, true, (139939/1000000)⟩, ⟨579, true, (248853/1000000)⟩, ⟨147, true, (245547/1000000)⟩, ⟨279, false, (25801/50000)⟩, ⟨237, true, (188317/1000000)⟩, ⟨248, true, (194657/1000000)⟩, ⟨356, true, (382791/1000000)⟩, ⟨289, true, (519543/1000000)⟩, ⟨127, true, (209793/500000)⟩, ⟨259, true, (109669/200000)⟩, ⟨245, true, (142389/500000)⟩, ⟨24, true, (189231/500000)⟩, ⟨234, false, (62349/100000)⟩, ⟨69, true, (126901/1000000)⟩, ⟨256, true, (221857/1000000)⟩, ⟨347, true, (122261/1000000)⟩, ⟨123, true, (30891/62500)⟩, ⟨469, true, (151861/500000)⟩, ⟨369, true, (23159/125000)⟩, ⟨57, true, (20427/100000)⟩, ⟨46, true, (38813/250000)⟩, ⟨367, true, (108219/1000000)⟩, ⟨126, true, (17839/125000)⟩, ⟨138, true, (154919/1000000)⟩, ⟨468, true, (337879/1000000)⟩, ⟨17, true, (357277/1000000)⟩, ⟨456, true, (59/400)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 26, 31, 32, 33, 35, 36, 39, 40, 43, 45, 46, 47, 50, 55, 57, 59, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [46, 5, 32, 8, 46], ⟨146, false, (345743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 13, 19, 73, 74, 68, 34], ⟨378, true, (9957/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [48, 14, 20, 74, 48], ⟨147, false, (72759/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [48, 10, 12, 75, 48], ⟨267, false, (33199/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [49, 11, 13, 76, 24, 40], ⟨457, true, (99227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [49, 32, 74, 13, 20, 22], ⟨268, true, (50217/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [50, 33, 75, 14, 50], ⟨469, false, (78773/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [51, 34, 76, 15, 50, 45, 66], ⟨156, false, (185067/500000)⟩⟩]
def state62 : List Endpoint := [⟨156, false, (185067/500000)⟩, ⟨469, false, (78773/200000)⟩, ⟨268, true, (50217/200000)⟩, ⟨457, true, (99227/1000000)⟩, ⟨267, false, (33199/125000)⟩, ⟨147, false, (72759/200000)⟩, ⟨378, true, (9957/100000)⟩, ⟨146, false, (345743/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [21, 10, 77, 17, 86, 43, 82], ⟨16, true, (140629/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, false⟩, [22, 11, 78, 18, 29, 4, 69], ⟨456, true, (148517/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 20, 41, 75, 77, 71, 44], ⟨478, true, (31949/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [50, 22, 74, 76, 75, 15, 69], ⟨167, true, (54999/500000)⟩⟩, ⟨.polynomial 70, [42, 3, 17], ⟨14, true, (106101/200000)⟩⟩, ⟨.polynomial 1, [4, 19, 1], ⟨17, true, (359753/1000000)⟩⟩, ⟨.polynomial 49, [86, 85, 9], ⟨245, true, (285227/1000000)⟩⟩, ⟨.polynomial 88, [23, 47, 20], ⟨124, true, (382631/500000)⟩⟩]
def state63 : List Endpoint := [⟨124, true, (382631/500000)⟩, ⟨245, true, (285227/1000000)⟩, ⟨17, true, (359753/1000000)⟩, ⟨14, true, (106101/200000)⟩, ⟨167, true, (54999/500000)⟩, ⟨478, true, (31949/250000)⟩, ⟨456, true, (148517/1000000)⟩, ⟨16, true, (140629/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 95, [24, 85, 43], ⟨249, true, (98081/125000)⟩⟩, ⟨.polynomial 80, [41, 49, 21], ⟨125, true, (595077/1000000)⟩⟩, ⟨.polynomial 73, [50, 27, 6], ⟨127, true, (212903/500000)⟩⟩, ⟨.polynomial 89, [51, 13, 22], ⟨128, true, (249381/500000)⟩⟩, ⟨.polynomial 50, [29, 89, 22], ⟨279, true, (412459/1000000)⟩⟩, ⟨.polynomial 96, [46, 52, 28], ⟨346, true, (348317/1000000)⟩⟩, ⟨.polynomial 54, [29, 11, 79], ⟨468, true, (338633/1000000)⟩⟩, ⟨.polynomial 57, [44, 93, 101, 6, 69], ⟨29, true, (8143/62500)⟩⟩]
def state64 : List Endpoint := [⟨29, true, (8143/62500)⟩, ⟨468, true, (338633/1000000)⟩, ⟨346, true, (348317/1000000)⟩, ⟨279, true, (412459/1000000)⟩, ⟨128, true, (249381/500000)⟩, ⟨127, true, (212903/500000)⟩, ⟨125, true, (595077/1000000)⟩, ⟨249, true, (98081/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 99, [50, 39, 97, 8, 65], ⟨234, true, (204379/1000000)⟩⟩, ⟨.polynomial 10, [51, 92, 98, 93, 47], ⟨138, true, (31881/200000)⟩⟩, ⟨.polynomial 13, [13, 98, 102, 10, 81], ⟨147, true, (247567/1000000)⟩⟩, ⟨.polynomial 59, [12, 34, 99, 17, 72], ⟨457, true, (99537/1000000)⟩⟩, ⟨.polynomial 97, [12, 92, 60, 96, 75], ⟨146, true, (235733/1000000)⟩⟩, ⟨.polynomial 16, [11, 93, 61, 95, 76], ⟨156, true, (231371/1000000)⟩⟩, ⟨.polynomial 90, [62, 4, 10, 94, 77], ⟨168, true, (21283/200000)⟩⟩, ⟨.polynomial 17, [97, 89, 95, 90, 23], ⟨139, true, (190573/1000000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (190573/1000000)⟩, ⟨168, true, (21283/200000)⟩, ⟨156, true, (231371/1000000)⟩, ⟨146, true, (235733/1000000)⟩, ⟨457, true, (99537/1000000)⟩, ⟨147, true, (247567/1000000)⟩, ⟨138, true, (31881/200000)⟩, ⟨234, true, (204379/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 81, [62, 1, 23, 9, 31], ⟨68, true, (185521/1000000)⟩⟩, ⟨.polynomial 76, [41, 61, 102, 11, 26], ⟨236, true, (264723/1000000)⟩⟩, ⟨.polynomial 77, [42, 92, 103, 5, 27], ⟨126, true, (147259/1000000)⟩⟩, ⟨.polynomial 18, [111, 16, 21, 107, 32], ⟨27, true, (200819/1000000)⟩⟩, ⟨.polynomial 19, [19, 95, 106, 96, 78], ⟨149, true, (55229/500000)⟩⟩, ⟨.polynomial 24, [94, 114, 35, 112, 37, 66, 87], ⟨367, true, (109479/1000000)⟩⟩, ⟨.polynomial 25, [23, 61, 98, 39, 21, 113, 80], ⟨46, true, (157817/1000000)⟩⟩, ⟨.polynomial 26, [24, 25, 101, 3, 21, 115, 85], ⟨57, true, (13037/62500)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (13037/62500)⟩, ⟨46, true, (157817/1000000)⟩, ⟨367, true, (109479/1000000)⟩, ⟨149, true, (55229/500000)⟩, ⟨27, true, (200819/1000000)⟩, ⟨126, true, (147259/1000000)⟩, ⟨236, true, (264723/1000000)⟩, ⟨68, true, (185521/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨57, true, (13037/62500)⟩, ⟨46, true, (157817/1000000)⟩, ⟨367, true, (109479/1000000)⟩, ⟨149, true, (55229/500000)⟩, ⟨27, true, (200819/1000000)⟩, ⟨126, true, (147259/1000000)⟩, ⟨236, true, (264723/1000000)⟩, ⟨68, true, (185521/1000000)⟩, ⟨139, true, (190573/1000000)⟩, ⟨156, true, (231371/1000000)⟩, ⟨457, true, (99537/1000000)⟩, ⟨147, true, (247567/1000000)⟩, ⟨138, true, (31881/200000)⟩, ⟨234, true, (204379/1000000)⟩, ⟨29, true, (8143/62500)⟩, ⟨468, true, (338633/1000000)⟩, ⟨279, true, (412459/1000000)⟩, ⟨249, true, (98081/125000)⟩, ⟨124, true, (382631/500000)⟩, ⟨17, true, (359753/1000000)⟩, ⟨14, true, (106101/200000)⟩, ⟨167, true, (54999/500000)⟩, ⟨478, true, (31949/250000)⟩, ⟨456, true, (148517/1000000)⟩, ⟨16, true, (140629/1000000)⟩, ⟨156, false, (185067/500000)⟩, ⟨469, false, (78773/200000)⟩, ⟨267, false, (33199/125000)⟩, ⟨147, false, (72759/200000)⟩, ⟨67, true, (54563/500000)⟩, ⟨467, true, (117837/1000000)⟩, ⟨246, true, (193963/500000)⟩, ⟨267, true, (21637/125000)⟩, ⟨279, false, (25801/50000)⟩, ⟨237, true, (188317/1000000)⟩, ⟨248, true, (194657/1000000)⟩, ⟨356, true, (382791/1000000)⟩, ⟨259, true, (109669/200000)⟩, ⟨24, true, (189231/500000)⟩, ⟨256, true, (221857/1000000)⟩, ⟨123, true, (30891/62500)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨246, false, (476428579957/1000000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27222255657/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 46, 47, 48, 49, 53, 54, 55, 56, 59, 61, 64, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 82, [29, 35, 61, 38, 7, 76, 49], ⟨78, true, (154677/1000000)⟩⟩, ⟨.polynomial 98, [69, 18, 63, 14, 9, 32, 51], ⟨369, true, (18931/100000)⟩⟩, ⟨.polynomial 91, [83, 7, 38, 84, 81, 42, 49], ⟨36, true, (22081/100000)⟩⟩, ⟨.polynomial 60, [24, 20, 33, 77, 14, 76, 36], ⟨146, true, (236743/1000000)⟩⟩, ⟨.polynomial 30, [35, 12, 77, 76, 21, 72, 55], ⟨469, true, (308349/1000000)⟩⟩, ⟨.polynomial 30, [36, 13, 78, 77, 22, 73, 31], ⟨123, true, (254303/500000)⟩⟩, ⟨.polynomial 31, [45, 14, 79, 76, 43, 74, 57], ⟨569, true, (5971/25000)⟩⟩, ⟨.polynomial 92, [89, 37, 12, 87, 31, 83, 35], ⟨26, true, (51859/500000)⟩⟩]
def state67 : List Endpoint := [⟨26, true, (51859/500000)⟩, ⟨569, true, (5971/25000)⟩, ⟨123, true, (254303/500000)⟩, ⟨469, true, (308349/1000000)⟩, ⟨146, true, (236743/1000000)⟩, ⟨36, true, (22081/100000)⟩, ⟨369, true, (18931/100000)⟩, ⟨78, true, (154677/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 83, [2, 30, 20, 84, 85, 19, 53], ⟨347, true, (6279/50000)⟩⟩, ⟨.polynomial 33, [47, 18, 27, 88, 91, 32, 65], ⟨256, true, (229769/1000000)⟩⟩, ⟨.polynomial 35, [48, 72, 30, 83, 92, 5, 60], ⟨69, true, (129179/1000000)⟩⟩, ⟨.polynomial 85, [71, 49, 69], ⟨234, false, (307613/500000)⟩⟩, ⟨.polynomial 100, [72, 16, 46], ⟨37, true, (48863/250000)⟩⟩, ⟨.polynomial 36, [17, 93, 89], ⟨24, true, (386819/1000000)⟩⟩, ⟨.polynomial 63, [15, 38, 10], ⟨14, true, (535189/1000000)⟩⟩, ⟨.polynomial 38, [16, 4, 10], ⟨49, true, (119069/200000)⟩⟩]
def state68 : List Endpoint := [⟨49, true, (119069/200000)⟩, ⟨14, true, (535189/1000000)⟩, ⟨24, true, (386819/1000000)⟩, ⟨37, true, (48863/250000)⟩, ⟨234, false, (307613/500000)⟩, ⟨69, true, (129179/1000000)⟩, ⟨256, true, (229769/1000000)⟩, ⟨347, true, (6279/50000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 64, [96, 15, 38], ⟨48, true, (375473/1000000)⟩⟩, ⟨.polynomial 39, [96, 6, 10], ⟨59, true, (461019/1000000)⟩⟩, ⟨.polynomial 66, [94, 93, 28], ⟨245, true, (285537/1000000)⟩⟩, ⟨.polynomial 86, [50, 24, 15], ⟨124, true, (96491/125000)⟩⟩, ⟨.polynomial 93, [68, 93, 15], ⟨246, false, (236721/500000)⟩⟩, ⟨.polynomial 93, [52, 94, 16], ⟨249, true, (31571/40000)⟩⟩, ⟨.polynomial 87, [12, 27, 31], ⟨125, true, (608399/1000000)⟩⟩, ⟨.polynomial 42, [13, 96, 16], ⟨259, true, (561609/1000000)⟩⟩]
def state69 : List Endpoint := [⟨259, true, (561609/1000000)⟩, ⟨125, true, (608399/1000000)⟩, ⟨249, true, (31571/40000)⟩, ⟨246, false, (236721/500000)⟩, ⟨124, true, (96491/125000)⟩, ⟨245, true, (285537/1000000)⟩, ⟨59, true, (461019/1000000)⟩, ⟨48, true, (375473/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 43, [29, 56, 45], ⟨127, true, (430353/1000000)⟩⟩, ⟨.polynomial 67, [95, 93, 50], ⟨356, true, (388337/1000000)⟩⟩, ⟨.polynomial 68, [9, 85], ⟨248, true, (12301/62500)⟩⟩, ⟨.polynomial 44, [33, 54], ⟨237, true, (39199/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [87, 104, 108, 32, 42, 76], ⟨279, false, (257813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [88, 105, 109, 33, 14, 9], ⟨147, true, (31217/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [89, 106, 110, 34, 14, 8], ⟨479, true, (264543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [90, 107, 111, 35, 110, 21, 54], ⟨567, true, (28407/200000)⟩⟩]
def state70 : List Endpoint := [⟨567, true, (28407/200000)⟩, ⟨479, true, (264543/1000000)⟩, ⟨147, true, (31217/125000)⟩, ⟨279, false, (257813/500000)⟩, ⟨237, true, (39199/200000)⟩, ⟨248, true, (12301/62500)⟩, ⟨356, true, (388337/1000000)⟩, ⟨127, true, (430353/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨567, true, (28407/200000)⟩, ⟨479, true, (264543/1000000)⟩, ⟨147, true, (31217/125000)⟩, ⟨279, false, (257813/500000)⟩, ⟨237, true, (39199/200000)⟩, ⟨248, true, (12301/62500)⟩, ⟨356, true, (388337/1000000)⟩, ⟨127, true, (430353/1000000)⟩, ⟨259, true, (561609/1000000)⟩, ⟨125, true, (608399/1000000)⟩, ⟨249, true, (31571/40000)⟩, ⟨246, false, (236721/500000)⟩, ⟨124, true, (96491/125000)⟩, ⟨245, true, (285537/1000000)⟩, ⟨59, true, (461019/1000000)⟩, ⟨24, true, (386819/1000000)⟩, ⟨37, true, (48863/250000)⟩, ⟨234, false, (307613/500000)⟩, ⟨69, true, (129179/1000000)⟩, ⟨256, true, (229769/1000000)⟩, ⟨347, true, (6279/50000)⟩, ⟨26, true, (51859/500000)⟩, ⟨569, true, (5971/25000)⟩, ⟨123, true, (254303/500000)⟩, ⟨469, true, (308349/1000000)⟩, ⟨36, true, (22081/100000)⟩, ⟨369, true, (18931/100000)⟩, ⟨57, true, (13037/62500)⟩, ⟨46, true, (157817/1000000)⟩, ⟨367, true, (109479/1000000)⟩, ⟨149, true, (55229/500000)⟩, ⟨27, true, (200819/1000000)⟩, ⟨126, true, (147259/1000000)⟩, ⟨236, true, (264723/1000000)⟩, ⟨139, true, (190573/1000000)⟩, ⟨156, true, (231371/1000000)⟩, ⟨457, true, (99537/1000000)⟩, ⟨138, true, (31881/200000)⟩, ⟨468, true, (338633/1000000)⟩, ⟨279, true, (412459/1000000)⟩, ⟨17, true, (359753/1000000)⟩, ⟨456, true, (148517/1000000)⟩, ⟨16, true, (140629/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨356, false, (654477/1000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 47, 48, 51, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [60, 76, 80, 31, 14, 8, 65], ⟨579, true, (50569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 71, 28, 17, 79, 35, 65], ⟨179, true, (116229/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [58, 37, 44, 81, 33, 77, 9], ⟨267, true, (89299/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [57, 25, 21, 82, 18, 16, 13], ⟨246, true, (393509/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [58, 26, 22, 83, 84, 40, 5], ⟨467, true, (118531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [58, 75, 80, 9, 26, 30, 84], ⟨67, true, (110379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [58, 75, 38, 39, 18, 79], ⟨146, true, (60177/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [59, 76, 39, 40, 16, 78], ⟨156, true, (14871/62500)⟩⟩]
def state71 : List Endpoint := [⟨156, true, (14871/62500)⟩, ⟨146, true, (60177/250000)⟩, ⟨67, true, (110379/1000000)⟩, ⟨467, true, (118531/1000000)⟩, ⟨246, true, (393509/1000000)⟩, ⟨267, true, (89299/500000)⟩, ⟨179, true, (116229/1000000)⟩, ⟨579, true, (50569/200000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 77, 40, 41, 47, 76, 6], ⟨679, true, (37049/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,2, false⟩, [60, 2, 41, 5, 24, 91], ⟨26, true, (26689/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 3, 42, 6, 87, 82, 47], ⟨368, true, (1919/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [62, 4, 43, 7, 62], ⟨146, false, (335613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 14, 19, 88, 89, 84, 49], ⟨378, true, (50023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [64, 15, 20, 89, 64], ⟨147, false, (88257/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [25, 9, 11, 90, 27, 55], ⟨457, true, (5033/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [65, 39, 89, 11, 65], ⟨469, false, (194141/500000)⟩⟩]
def state72 : List Endpoint := [⟨469, false, (194141/500000)⟩, ⟨457, true, (5033/50000)⟩, ⟨147, false, (88257/250000)⟩, ⟨378, true, (50023/500000)⟩, ⟨146, false, (335613/1000000)⟩, ⟨368, true, (1919/15625)⟩, ⟨26, true, (26689/250000)⟩, ⟨679, true, (37049/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [66, 40, 90, 12, 65, 60, 80], ⟨156, false, (364351/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [20, 8, 91, 14, 99, 57, 95], ⟨16, true, (17639/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, false⟩, [21, 9, 92, 15, 31, 3, 83], ⟨456, true, (74859/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [65, 19, 48, 89, 91, 85, 57], ⟨478, true, (3997/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [65, 19, 88, 90, 89, 12, 83], ⟨167, true, (27729/250000)⟩⟩, ⟨.polynomial 70, [49, 3, 14], ⟨14, true, (539637/1000000)⟩⟩, ⟨.polynomial 1, [4, 16, 1], ⟨17, true, (362407/1000000)⟩⟩, ⟨.polynomial 49, [99, 98, 8], ⟨245, true, (14333/50000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (14333/50000)⟩, ⟨17, true, (362407/1000000)⟩, ⟨14, true, (539637/1000000)⟩, ⟨167, true, (27729/250000)⟩, ⟨478, true, (3997/31250)⟩, ⟨456, true, (74859/500000)⟩, ⟨16, true, (17639/125000)⟩, ⟨156, false, (364351/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨245, true, (14333/50000)⟩, ⟨17, true, (362407/1000000)⟩, ⟨14, true, (539637/1000000)⟩, ⟨167, true, (27729/250000)⟩, ⟨478, true, (3997/31250)⟩, ⟨456, true, (74859/500000)⟩, ⟨16, true, (17639/125000)⟩, ⟨156, false, (364351/1000000)⟩, ⟨469, false, (194141/500000)⟩, ⟨147, false, (88257/250000)⟩, ⟨378, true, (50023/500000)⟩, ⟨146, false, (335613/1000000)⟩, ⟨368, true, (1919/15625)⟩, ⟨26, true, (26689/250000)⟩, ⟨679, true, (37049/250000)⟩, ⟨156, true, (14871/62500)⟩, ⟨146, true, (60177/250000)⟩, ⟨467, true, (118531/1000000)⟩, ⟨246, true, (393509/1000000)⟩, ⟨267, true, (89299/500000)⟩, ⟨237, true, (39199/200000)⟩, ⟨248, true, (12301/62500)⟩, ⟨356, true, (388337/1000000)⟩, ⟨259, true, (561609/1000000)⟩, ⟨246, false, (236721/500000)⟩, ⟨24, true, (386819/1000000)⟩, ⟨234, false, (307613/500000)⟩, ⟨69, true, (129179/1000000)⟩, ⟨256, true, (229769/1000000)⟩, ⟨347, true, (6279/50000)⟩, ⟨123, true, (254303/500000)⟩, ⟨469, true, (308349/1000000)⟩, ⟨369, true, (18931/100000)⟩, ⟨57, true, (13037/62500)⟩, ⟨367, true, (109479/1000000)⟩, ⟨149, true, (55229/500000)⟩, ⟨126, true, (147259/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨128, false, (10237043863/12500000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨58, false, (43727/50000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (665471/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 28, 29, 30, 32, 35, 39, 41, 42, 43, 44, 47, 48, 50, 51, 53, 54, 56, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 88, [18, 36, 16], ⟨124, true, (195369/250000)⟩⟩, ⟨.polynomial 95, [19, 67, 32], ⟨249, true, (397429/500000)⟩⟩, ⟨.polynomial 80, [30, 38, 17], ⟨125, true, (153741/250000)⟩⟩, ⟨.polynomial 73, [39, 22, 6], ⟨127, true, (436773/1000000)⟩⟩, ⟨.polynomial 96, [33, 38, 21], ⟨346, true, (35359/100000)⟩⟩, ⟨.polynomial 99, [35, 26, 74, 4, 45], ⟨234, true, (52743/250000)⟩⟩, ⟨.polynomial 10, [36, 70, 75, 71, 32], ⟨138, true, (32743/200000)⟩⟩, ⟨.polynomial 13, [9, 75, 79, 6, 60], ⟨147, true, (25241/100000)⟩⟩]
def state74 : List Endpoint := [⟨147, true, (25241/100000)⟩, ⟨138, true, (32743/200000)⟩, ⟨234, true, (52743/250000)⟩, ⟨346, true, (35359/100000)⟩, ⟨127, true, (436773/1000000)⟩, ⟨125, true, (153741/250000)⟩, ⟨249, true, (397429/500000)⟩, ⟨124, true, (195369/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 59, [8, 25, 76, 13, 32], ⟨457, true, (101177/1000000)⟩⟩, ⟨.polynomial 101, [83, 44, 79, 8, 59], ⟨129, true, (110459/1000000)⟩⟩, ⟨.polynomial 97, [9, 71, 46, 75, 55], ⟨146, true, (9683/40000)⟩⟩, ⟨.polynomial 16, [8, 72, 47, 74, 56], ⟨156, true, (59719/250000)⟩⟩, ⟨.polynomial 17, [75, 68, 73, 69, 19], ⟨139, true, (96799/500000)⟩⟩, ⟨.polynomial 76, [31, 45, 79, 8, 21], ⟨236, true, (276549/1000000)⟩⟩, ⟨.polynomial 102, [32, 17, 50, 31, 25], ⟨267, true, (91029/500000)⟩⟩, ⟨.polynomial 77, [33, 71, 81, 4, 23], ⟨126, true, (19029/125000)⟩⟩]
def state75 : List Endpoint := [⟨126, true, (19029/125000)⟩, ⟨267, true, (91029/500000)⟩, ⟨236, true, (276549/1000000)⟩, ⟨139, true, (96799/500000)⟩, ⟨156, true, (59719/250000)⟩, ⟨146, true, (9683/40000)⟩, ⟨129, true, (110459/1000000)⟩, ⟨457, true, (101177/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 18, [88, 12, 17, 84, 25], ⟨27, true, (52633/250000)⟩⟩, ⟨.polynomial 19, [15, 74, 7, 75, 58], ⟨149, true, (55957/500000)⟩⟩, ⟨.polynomial 24, [73, 91, 28, 89, 30, 51, 66], ⟨367, true, (110699/1000000)⟩⟩, ⟨.polynomial 25, [19, 46, 77, 32, 17, 90, 60], ⟨46, true, (80339/500000)⟩⟩, ⟨.polynomial 26, [20, 21, 79, 3, 17, 92, 64], ⟨57, true, (213531/1000000)⟩⟩, ⟨.polynomial 98, [82, 19, 77, 15, 8, 39, 65], ⟨369, true, (38733/200000)⟩⟩, ⟨.polynomial 91, [95, 6, 44, 96, 93, 52, 64], ⟨36, true, (45431/200000)⟩⟩, ⟨.polynomial 30, [41, 10, 89, 88, 21, 84, 68], ⟨469, true, (979/3125)⟩⟩]
def state76 : List Endpoint := [⟨469, true, (979/3125)⟩, ⟨36, true, (45431/200000)⟩, ⟨369, true, (38733/200000)⟩, ⟨57, true, (213531/1000000)⟩, ⟨46, true, (80339/500000)⟩, ⟨367, true, (110699/1000000)⟩, ⟨149, true, (55957/500000)⟩, ⟨27, true, (52633/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 30, [42, 11, 90, 89, 22, 85, 32], ⟨123, true, (52417/100000)⟩⟩, ⟨.polynomial 31, [53, 12, 91, 88, 48, 86, 70], ⟨569, true, (244129/1000000)⟩⟩, ⟨.polynomial 92, [100, 43, 10, 98, 32, 94, 35], ⟨26, true, (54251/500000)⟩⟩, ⟨.polynomial 83, [2, 31, 20, 95, 96, 19, 67], ⟨347, true, (64559/500000)⟩⟩, ⟨.polynomial 33, [53, 16, 27, 99, 102, 33, 78], ⟨256, true, (119183/500000)⟩⟩, ⟨.polynomial 35, [54, 85, 31, 95, 103, 5, 73], ⟨69, true, (65779/500000)⟩⟩, ⟨.polynomial 100, [84, 13, 50], ⟨37, true, (212843/1000000)⟩⟩, ⟨.polynomial 36, [14, 103, 99], ⟨24, true, (99133/250000)⟩⟩]
def state77 : List Endpoint := [⟨24, true, (99133/250000)⟩, ⟨37, true, (212843/1000000)⟩, ⟨69, true, (65779/500000)⟩, ⟨256, true, (119183/500000)⟩, ⟨347, true, (64559/500000)⟩, ⟨26, true, (54251/500000)⟩, ⟨569, true, (244129/1000000)⟩, ⟨123, true, (52417/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨24, true, (99133/250000)⟩, ⟨37, true, (212843/1000000)⟩, ⟨69, true, (65779/500000)⟩, ⟨256, true, (119183/500000)⟩, ⟨347, true, (64559/500000)⟩, ⟨26, true, (54251/500000)⟩, ⟨569, true, (244129/1000000)⟩, ⟨469, true, (979/3125)⟩, ⟨36, true, (45431/200000)⟩, ⟨369, true, (38733/200000)⟩, ⟨57, true, (213531/1000000)⟩, ⟨46, true, (80339/500000)⟩, ⟨367, true, (110699/1000000)⟩, ⟨149, true, (55957/500000)⟩, ⟨27, true, (52633/250000)⟩, ⟨126, true, (19029/125000)⟩, ⟨267, true, (91029/500000)⟩, ⟨236, true, (276549/1000000)⟩, ⟨139, true, (96799/500000)⟩, ⟨156, true, (59719/250000)⟩, ⟨146, true, (9683/40000)⟩, ⟨457, true, (101177/1000000)⟩, ⟨17, true, (362407/1000000)⟩, ⟨167, true, (27729/250000)⟩, ⟨456, true, (74859/500000)⟩, ⟨16, true, (17639/125000)⟩, ⟨679, true, (37049/250000)⟩, ⟨467, true, (118531/1000000)⟩, ⟨246, true, (393509/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨235, false, (741269/1000000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 33, 35, 37, 38, 46, 49, 50, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 106] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 63, [11, 25, 20], ⟨14, true, (108773/200000)⟩⟩, ⟨.polynomial 38, [12, 3, 8], ⟨49, true, (151379/250000)⟩⟩, ⟨.polynomial 39, [60, 4, 8], ⟨59, true, (468687/1000000)⟩⟩, ⟨.polynomial 103, [39, 18, 53], ⟨236, false, (404429/1000000)⟩⟩, ⟨.polynomial 66, [60, 59, 25], ⟨245, true, (287177/1000000)⟩⟩, ⟨.polynomial 86, [33, 20, 25], ⟨124, true, (98477/125000)⟩⟩, ⟨.polynomial 104, [62, 22, 33], ⟨246, true, (393589/1000000)⟩⟩, ⟨.polynomial 93, [41, 61, 14], ⟨246, false, (468511/1000000)⟩⟩]
def state78 : List Endpoint := [⟨246, false, (468511/1000000)⟩, ⟨246, true, (393589/1000000)⟩, ⟨124, true, (98477/125000)⟩, ⟨245, true, (287177/1000000)⟩, ⟨236, false, (404429/1000000)⟩, ⟨59, true, (468687/1000000)⟩, ⟨49, true, (151379/250000)⟩, ⟨14, true, (108773/200000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 93, [1, 42, 15], ⟨269, false, (83961/500000)⟩⟩, ⟨.polynomial 93, [2, 63, 16], ⟨249, true, (799869/1000000)⟩⟩, ⟨.polynomial 87, [13, 25, 29], ⟨125, true, (314737/500000)⟩⟩, ⟨.polynomial 42, [14, 65, 17], ⟨259, true, (115099/200000)⟩⟩, ⟨.polynomial 43, [27, 41, 35], ⟨267, false, (32573/125000)⟩⟩, ⟨.polynomial 43, [28, 29, 36], ⟨127, true, (222603/500000)⟩⟩, ⟨.polynomial 105, [30, 68, 40], ⟨279, true, (211627/500000)⟩⟩, ⟨.polynomial 44, [32, 2], ⟨237, true, (25763/125000)⟩⟩]
def state79 : List Endpoint := [⟨237, true, (25763/125000)⟩, ⟨279, true, (211627/500000)⟩, ⟨127, true, (222603/500000)⟩, ⟨267, false, (32573/125000)⟩, ⟨259, true, (115099/200000)⟩, ⟨125, true, (314737/500000)⟩, ⟨249, true, (799869/1000000)⟩, ⟨269, false, (83961/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [59, 72, 75, 30, 15, 10], ⟨147, true, (254429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [60, 73, 76, 31, 15, 7], ⟨479, true, (268511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [61, 74, 77, 32, 15, 6, 65], ⟨579, true, (256963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 70, 29, 20, 76, 37, 65], ⟨179, true, (117517/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 39, 45, 78, 34, 75, 6], ⟨267, true, (92727/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [59, 27, 23, 79, 21, 16, 11], ⟨246, true, (12507/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [60, 28, 24, 80, 81, 43, 4], ⟨467, true, (29861/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [60, 74, 78, 7, 28, 31, 81], ⟨67, true, (3493/31250)⟩⟩]
def state80 : List Endpoint := [⟨67, true, (3493/31250)⟩, ⟨467, true, (29861/250000)⟩, ⟨246, true, (12507/31250)⟩, ⟨267, true, (92727/500000)⟩, ⟨179, true, (117517/1000000)⟩, ⟨579, true, (256963/1000000)⟩, ⟨479, true, (268511/1000000)⟩, ⟨147, true, (254429/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [60, 74, 39, 41, 18, 77], ⟨146, true, (12369/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [61, 75, 40, 42, 14, 77], ⟨156, true, (246047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 76, 41, 43, 11, 75, 6], ⟨679, true, (18839/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [62, 2, 42, 5, 62], ⟨146, false, (12957/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [63, 11, 14, 84, 28, 88], ⟨27, true, (211309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [64, 12, 15, 85, 64], ⟨147, false, (13527/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,9, false⟩, [22, 7, 9, 86, 64, 21], ⟨279, false, (255727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [23, 8, 10, 87, 26, 55], ⟨457, true, (102933/1000000)⟩⟩]
def state81 : List Endpoint := [⟨457, true, (102933/1000000)⟩, ⟨279, false, (255727/500000)⟩, ⟨147, false, (13527/40000)⟩, ⟨27, true, (211309/1000000)⟩, ⟨146, false, (12957/40000)⟩, ⟨679, true, (18839/125000)⟩, ⟨156, true, (246047/1000000)⟩, ⟨146, true, (12369/50000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨457, true, (102933/1000000)⟩, ⟨279, false, (255727/500000)⟩, ⟨147, false, (13527/40000)⟩, ⟨27, true, (211309/1000000)⟩, ⟨146, false, (12957/40000)⟩, ⟨679, true, (18839/125000)⟩, ⟨156, true, (246047/1000000)⟩, ⟨146, true, (12369/50000)⟩, ⟨67, true, (3493/31250)⟩, ⟨467, true, (29861/250000)⟩, ⟨246, true, (12507/31250)⟩, ⟨267, true, (92727/500000)⟩, ⟨579, true, (256963/1000000)⟩, ⟨237, true, (25763/125000)⟩, ⟨259, true, (115099/200000)⟩, ⟨246, false, (468511/1000000)⟩, ⟨245, true, (287177/1000000)⟩, ⟨236, false, (404429/1000000)⟩, ⟨69, true, (65779/500000)⟩, ⟨256, true, (119183/500000)⟩, ⟨347, true, (64559/500000)⟩, ⟨469, true, (979/3125)⟩, ⟨369, true, (38733/200000)⟩, ⟨46, true, (80339/500000)⟩, ⟨367, true, (110699/1000000)⟩, ⟨149, true, (55957/500000)⟩, ⟨126, true, (19029/125000)⟩, ⟨17, true, (362407/1000000)⟩, ⟨127, false, (130933/250000)⟩, ⟨145, false, (425573741617/1000000000000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨259, false, (752311/1000000)⟩, ⟨125, false, (12706146537/15625000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (123759018873/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 20, 24, 27, 28, 34, 35, 36, 39, 41, 43, 44, 45, 47, 54, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [33, 21, 52, 10, 33], ⟨469, false, (381567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [34, 22, 53, 11, 33, 30, 45], ⟨156, false, (178697/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [3, 7, 54, 13, 60, 29, 57], ⟨16, true, (141987/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, false⟩, [4, 8, 55, 14, 19, 3, 48], ⟨456, true, (6081/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [34, 16, 51, 53, 52, 10, 47], ⟨167, true, (111919/1000000)⟩⟩, ⟨.polynomial 47, [8, 62, 59], ⟨24, true, (397309/1000000)⟩⟩, ⟨.polynomial 70, [29, 3, 13], ⟨14, true, (110009/200000)⟩⟩, ⟨.polynomial 1, [4, 15, 2], ⟨17, true, (182841/500000)⟩⟩]
def state82 : List Endpoint := [⟨17, true, (182841/500000)⟩, ⟨14, true, (110009/200000)⟩, ⟨24, true, (397309/1000000)⟩, ⟨167, true, (111919/1000000)⟩, ⟨456, true, (6081/40000)⟩, ⟨16, true, (141987/1000000)⟩, ⟨156, false, (178697/500000)⟩, ⟨469, false, (381567/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 49, [62, 61, 8], ⟨245, true, (288933/1000000)⟩⟩, ⟨.polynomial 88, [19, 35, 16], ⟨124, true, (199959/250000)⟩⟩, ⟨.polynomial 95, [20, 62, 31], ⟨249, true, (100813/125000)⟩⟩, ⟨.polynomial 80, [30, 37, 17], ⟨125, true, (127329/200000)⟩⟩, ⟨.polynomial 73, [38, 23, 7], ⟨127, true, (89921/200000)⟩⟩, ⟨.polynomial 96, [33, 37, 22], ⟨346, true, (359261/1000000)⟩⟩, ⟨.polynomial 106, [8, 40, 72, 24, 48], ⟨26, true, (22297/200000)⟩⟩, ⟨.polynomial 13, [8, 69, 72, 5, 56], ⟨147, true, (128953/500000)⟩⟩]
def state83 : List Endpoint := [⟨147, true, (128953/500000)⟩, ⟨26, true, (22297/200000)⟩, ⟨346, true, (359261/1000000)⟩, ⟨127, true, (89921/200000)⟩, ⟨125, true, (127329/200000)⟩, ⟨249, true, (100813/125000)⟩, ⟨124, true, (199959/250000)⟩, ⟨245, true, (288933/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 59, [7, 25, 70, 12, 31], ⟨457, true, (51919/500000)⟩⟩, ⟨.polynomial 101, [75, 42, 72, 7, 55], ⟨129, true, (112913/1000000)⟩⟩, ⟨.polynomial 97, [8, 66, 44, 69, 53], ⟨146, true, (2491/10000)⟩⟩, ⟨.polynomial 16, [7, 67, 45, 69, 54], ⟨156, true, (247073/1000000)⟩⟩, ⟨.polynomial 17, [70, 63, 68, 64, 18], ⟨139, true, (197367/1000000)⟩⟩, ⟨.polynomial 107, [38, 25, 31, 69, 47], ⟨346, false, (616059/1000000)⟩⟩, ⟨.polynomial 76, [32, 44, 74, 8, 21], ⟨236, true, (290697/1000000)⟩⟩, ⟨.polynomial 102, [33, 18, 49, 32, 27], ⟨267, true, (97207/500000)⟩⟩]
def state84 : List Endpoint := [⟨267, true, (97207/500000)⟩, ⟨236, true, (290697/1000000)⟩, ⟨346, false, (616059/1000000)⟩, ⟨139, true, (197367/1000000)⟩, ⟨156, true, (247073/1000000)⟩, ⟨146, true, (2491/10000)⟩, ⟨129, true, (112913/1000000)⟩, ⟨457, true, (51919/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 77, [34, 67, 76, 5, 23], ⟨126, true, (7913/50000)⟩⟩, ⟨.polynomial 18, [82, 12, 17, 79, 27], ⟨27, true, (14013/62500)⟩⟩, ⟨.polynomial 19, [15, 70, 8, 71, 57], ⟨149, true, (113657/1000000)⟩⟩, ⟨.polynomial 25, [18, 45, 72, 12, 16, 83, 58], ⟨46, true, (164007/1000000)⟩⟩, ⟨.polynomial 26, [19, 20, 74, 2, 16, 85, 62], ⟨57, true, (109891/500000)⟩⟩, ⟨.polynomial 108, [1, 16, 38, 87, 86, 4, 63], ⟨67, true, (113609/1000000)⟩⟩, ⟨.polynomial 60, [25, 19, 39, 12, 14, 82, 31], ⟨146, true, (249749/1000000)⟩⟩, ⟨.polynomial 30, [30, 66, 83, 82, 20, 79, 41], ⟨139, false, (298489/1000000)⟩⟩]
def state85 : List Endpoint := [⟨139, false, (298489/1000000)⟩, ⟨146, true, (249749/1000000)⟩, ⟨67, true, (113609/1000000)⟩, ⟨57, true, (109891/500000)⟩, ⟨46, true, (164007/1000000)⟩, ⟨149, true, (113657/1000000)⟩, ⟨27, true, (14013/62500)⟩, ⟨126, true, (7913/50000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨139, false, (298489/1000000)⟩, ⟨146, true, (249749/1000000)⟩, ⟨67, true, (113609/1000000)⟩, ⟨57, true, (109891/500000)⟩, ⟨46, true, (164007/1000000)⟩, ⟨149, true, (113657/1000000)⟩, ⟨27, true, (14013/62500)⟩, ⟨126, true, (7913/50000)⟩, ⟨267, true, (97207/500000)⟩, ⟨236, true, (290697/1000000)⟩, ⟨346, false, (616059/1000000)⟩, ⟨139, true, (197367/1000000)⟩, ⟨156, true, (247073/1000000)⟩, ⟨457, true, (51919/500000)⟩, ⟨249, true, (100813/125000)⟩, ⟨124, true, (199959/250000)⟩, ⟨14, true, (110009/200000)⟩, ⟨24, true, (397309/1000000)⟩, ⟨167, true, (111919/1000000)⟩, ⟨456, true, (6081/40000)⟩, ⟨16, true, (141987/1000000)⟩, ⟨469, false, (381567/1000000)⟩, ⟨679, true, (18839/125000)⟩, ⟨467, true, (29861/250000)⟩, ⟨246, true, (12507/31250)⟩, ⟨237, true, (25763/125000)⟩, ⟨259, true, (115099/200000)⟩, ⟨256, true, (119183/500000)⟩, ⟨127, false, (130933/250000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨15, false, (164488088067/250000000000)⟩, ⟨14, false, (187739/250000)⟩, ⟨35, false, (876153/1000000)⟩, ⟨34, false, (400001845249/500000000000)⟩, ⟨24, false, (48676143653/100000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 21, 22, 25, 26, 27, 28, 29, 31, 37, 41, 42, 45, 46, 51, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 30, [24, 11, 48, 47, 14, 44, 32], ⟨469, true, (31927/100000)⟩⟩, ⟨.polynomial 30, [25, 12, 49, 48, 15, 45, 22], ⟨123, true, (543593/1000000)⟩⟩, ⟨.polynomial 31, [29, 13, 50, 48, 28, 46, 34], ⟨569, true, (125031/500000)⟩⟩, ⟨.polynomial 33, [20, 15, 18, 55, 57, 22, 38], ⟨256, true, (248599/1000000)⟩⟩, ⟨.polynomial 35, [21, 44, 20, 52, 58, 3, 35], ⟨69, true, (134411/1000000)⟩⟩, ⟨.polynomial 85, [44, 22, 42], ⟨234, false, (596379/1000000)⟩⟩, ⟨.polynomial 100, [45, 12, 31], ⟨37, true, (59157/250000)⟩⟩, ⟨.polynomial 36, [13, 60, 57], ⟨24, true, (12819/31250)⟩⟩]
def state86 : List Endpoint := [⟨24, true, (12819/31250)⟩, ⟨37, true, (59157/250000)⟩, ⟨234, false, (596379/1000000)⟩, ⟨69, true, (134411/1000000)⟩, ⟨256, true, (248599/1000000)⟩, ⟨569, true, (125031/500000)⟩, ⟨123, true, (543593/1000000)⟩, ⟨469, true, (31927/100000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 63, [12, 28, 9], ⟨14, true, (555743/1000000)⟩⟩, ⟨.polynomial 38, [13, 4, 8], ⟨49, true, (77211/125000)⟩⟩, ⟨.polynomial 65, [62, 30, 22], ⟨15, true, (24103/50000)⟩⟩, ⟨.polynomial 39, [63, 6, 8], ⟨59, true, (477473/1000000)⟩⟩, ⟨.polynomial 109, [32, 14, 30], ⟨17, true, (73503/200000)⟩⟩, ⟨.polynomial 110, [11, 44, 60], ⟨234, true, (120819/500000)⟩⟩, ⟨.polynomial 103, [46, 21, 58], ⟨236, false, (398401/1000000)⟩⟩, ⟨.polynomial 66, [65, 64, 28], ⟨245, true, (144919/500000)⟩⟩]
def state87 : List Endpoint := [⟨245, true, (144919/500000)⟩, ⟨236, false, (398401/1000000)⟩, ⟨234, true, (120819/500000)⟩, ⟨17, true, (73503/200000)⟩, ⟨59, true, (477473/1000000)⟩, ⟨15, true, (24103/50000)⟩, ⟨49, true, (77211/125000)⟩, ⟨14, true, (555743/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 86, [40, 23, 17], ⟨124, true, (808233/1000000)⟩⟩, ⟨.polynomial 86, [48, 41, 24], ⟨146, false, (317897/1000000)⟩⟩, ⟨.polynomial 104, [68, 26, 41], ⟨246, true, (203429/500000)⟩⟩, ⟨.polynomial 93, [0, 49, 18], ⟨269, false, (148663/1000000)⟩⟩, ⟨.polynomial 93, [1, 68, 19], ⟨249, true, (102391/125000)⟩⟩, ⟨.polynomial 93, [2, 51, 69], ⟨469, false, (374933/1000000)⟩⟩, ⟨.polynomial 87, [18, 29, 34], ⟨125, true, (163483/250000)⟩⟩, ⟨.polynomial 42, [19, 71, 20], ⟨259, true, (591661/1000000)⟩⟩]
def state88 : List Endpoint := [⟨259, true, (591661/1000000)⟩, ⟨125, true, (163483/250000)⟩, ⟨469, false, (374933/1000000)⟩, ⟨249, true, (102391/125000)⟩, ⟨269, false, (148663/1000000)⟩, ⟨246, true, (203429/500000)⟩, ⟨146, false, (317897/1000000)⟩, ⟨124, true, (808233/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 43, [31, 52, 42], ⟨267, false, (253553/1000000)⟩⟩, ⟨.polynomial 43, [32, 33, 43], ⟨127, true, (464593/1000000)⟩⟩, ⟨.polynomial 105, [34, 74, 48], ⟨279, true, (219063/500000)⟩⟩, ⟨.polynomial 111, [37, 71, 9], ⟨134, false, (210239/250000)⟩⟩, ⟨.polynomial 112, [74, 28, 69], ⟨359, true, (229991/500000)⟩⟩, ⟨.polynomial 44, [38, 4], ⟨237, true, (218647/1000000)⟩⟩, ⟨.polynomial 113, [38, 15], ⟨367, true, (1187/10000)⟩⟩, ⟨.polynomial 69, [20], ⟨13, true, (24103/50000)⟩⟩]
def state89 : List Endpoint := [⟨13, true, (24103/50000)⟩, ⟨367, true, (1187/10000)⟩, ⟨237, true, (218647/1000000)⟩, ⟨359, true, (229991/500000)⟩, ⟨134, false, (210239/250000)⟩, ⟨279, true, (219063/500000)⟩, ⟨127, true, (464593/1000000)⟩, ⟨267, false, (253553/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [70, 82, 85, 38, 23, 15], ⟨147, true, (260599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [71, 83, 86, 39, 23, 12], ⟨479, true, (68629/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [72, 84, 87, 40, 22, 10, 76], ⟨579, true, (26173/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 80, 38, 28, 86, 46, 76], ⟨179, true, (5959/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [70, 48, 56, 88, 42, 85, 10], ⟨267, true, (97397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [70, 34, 32, 89, 29, 21, 16], ⟨246, true, (102601/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [71, 35, 33, 90, 91, 51, 4], ⟨467, true, (15109/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [71, 83, 46, 48, 22, 86], ⟨146, true, (15977/62500)⟩⟩]
def state90 : List Endpoint := [⟨146, true, (15977/62500)⟩, ⟨467, true, (15109/125000)⟩, ⟨246, true, (102601/250000)⟩, ⟨267, true, (97397/500000)⟩, ⟨179, true, (5959/50000)⟩, ⟨579, true, (26173/100000)⟩, ⟨479, true, (68629/250000)⟩, ⟨147, true, (260599/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨146, true, (15977/62500)⟩, ⟨467, true, (15109/125000)⟩, ⟨246, true, (102601/250000)⟩, ⟨267, true, (97397/500000)⟩, ⟨179, true, (5959/50000)⟩, ⟨579, true, (26173/100000)⟩, ⟨147, true, (260599/1000000)⟩, ⟨13, true, (24103/50000)⟩, ⟨367, true, (1187/10000)⟩, ⟨237, true, (218647/1000000)⟩, ⟨359, true, (229991/500000)⟩, ⟨134, false, (210239/250000)⟩, ⟨279, true, (219063/500000)⟩, ⟨127, true, (464593/1000000)⟩, ⟨259, true, (591661/1000000)⟩, ⟨125, true, (163483/250000)⟩, ⟨469, false, (374933/1000000)⟩, ⟨269, false, (148663/1000000)⟩, ⟨124, true, (808233/1000000)⟩, ⟨245, true, (144919/500000)⟩, ⟨234, true, (120819/500000)⟩, ⟨17, true, (73503/200000)⟩, ⟨24, true, (12819/31250)⟩, ⟨234, false, (596379/1000000)⟩, ⟨69, true, (134411/1000000)⟩, ⟨256, true, (248599/1000000)⟩, ⟨469, true, (31927/100000)⟩, ⟨46, true, (164007/1000000)⟩, ⟨149, true, (113657/1000000)⟩, ⟨126, true, (7913/50000)⟩, ⟨236, true, (290697/1000000)⟩, ⟨167, true, (111919/1000000)⟩, ⟨456, true, (6081/40000)⟩, ⟨359, false, (752311/1000000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 26, 27, 32, 34, 35, 36, 39, 44, 45, 47, 49, 58, 59, 69, 70, 71, 72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [36, 43, 29, 30, 15, 45], ⟨156, true, (255723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [37, 44, 30, 31, 15, 11, 41], ⟨569, true, (126891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [38, 45, 31, 32, 14, 44, 6], ⟨679, true, (154119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [38, 3, 32, 5, 38], ⟨246, false, (462489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [39, 4, 33, 6, 39], ⟨126, false, (42069/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [40, 5, 34, 7, 40], ⟨146, false, (307717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [41, 12, 19, 55, 28, 59], ⟨27, true, (227331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, true⟩, [42, 13, 20, 56, 30, 18], ⟨347, false, (20151/62500)⟩⟩]
def state91 : List Endpoint := [⟨347, false, (20151/62500)⟩, ⟨27, true, (227331/1000000)⟩, ⟨146, false, (307717/1000000)⟩, ⟨126, false, (42069/200000)⟩, ⟨246, false, (462489/1000000)⟩, ⟨679, true, (154119/1000000)⟩, ⟨569, true, (126891/500000)⟩, ⟨156, true, (255723/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [43, 14, 21, 57, 43], ⟨147, false, (79697/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,4, true⟩, [5, 10, 12, 58, 5], ⟨247, false, (146823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [6, 11, 13, 59, 45, 5], ⟨127, false, (8022/15625)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,9, false⟩, [7, 12, 14, 60, 45, 28], ⟨279, false, (10003/20000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [8, 13, 15, 61, 31, 44], ⟨457, true, (106319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [9, 14, 16, 62, 31, 13], ⟨147, true, (65659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [10, 15, 17, 63, 61, 30], ⟨679, false, (35449/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 41, 62, 17, 49], ⟨469, false, (371387/1000000)⟩⟩]
def state92 : List Endpoint := [⟨469, false, (371387/1000000)⟩, ⟨679, false, (35449/200000)⟩, ⟨147, true, (65659/250000)⟩, ⟨457, true, (106319/1000000)⟩, ⟨279, false, (10003/20000)⟩, ⟨127, false, (8022/15625)⟩, ⟨247, false, (146823/1000000)⟩, ⟨147, false, (79697/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [5, 47, 19, 45, 51, 6], ⟨246, false, (14389/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [6, 48, 20, 46, 35, 3], ⟨146, true, (257147/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [6, 15, 65, 21, 71, 39, 68], ⟨16, true, (36011/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, false⟩, [7, 16, 66, 22, 38, 6, 60], ⟨456, true, (156131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 25, 62, 64, 63, 19, 59], ⟨167, true, (22623/200000)⟩⟩, ⟨.polynomial 47, [14, 73, 70], ⟨24, true, (413331/1000000)⟩⟩, ⟨.polynomial 49, [71, 70, 9], ⟨245, true, (292319/1000000)⟩⟩, ⟨.polynomial 88, [25, 52, 5], ⟨124, true, (825811/1000000)⟩⟩]
def state93 : List Endpoint := [⟨124, true, (825811/1000000)⟩, ⟨245, true, (292319/1000000)⟩, ⟨24, true, (413331/1000000)⟩, ⟨167, true, (22623/200000)⟩, ⟨456, true, (156131/1000000)⟩, ⟨16, true, (36011/250000)⟩, ⟨146, true, (257147/1000000)⟩, ⟨246, false, (14389/31250)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨124, true, (825811/1000000)⟩, ⟨245, true, (292319/1000000)⟩, ⟨24, true, (413331/1000000)⟩, ⟨167, true, (22623/200000)⟩, ⟨456, true, (156131/1000000)⟩, ⟨16, true, (36011/250000)⟩, ⟨146, true, (257147/1000000)⟩, ⟨246, false, (14389/31250)⟩, ⟨469, false, (371387/1000000)⟩, ⟨679, false, (35449/200000)⟩, ⟨127, false, (8022/15625)⟩, ⟨147, false, (79697/250000)⟩, ⟨347, false, (20151/62500)⟩, ⟨146, false, (307717/1000000)⟩, ⟨569, true, (126891/500000)⟩, ⟨467, true, (15109/125000)⟩, ⟨246, true, (102601/250000)⟩, ⟨267, true, (97397/500000)⟩, ⟨13, true, (24103/50000)⟩, ⟨367, true, (1187/10000)⟩, ⟨237, true, (218647/1000000)⟩, ⟨234, true, (120819/500000)⟩, ⟨69, true, (134411/1000000)⟩, ⟨256, true, (248599/1000000)⟩, ⟨469, true, (31927/100000)⟩, ⟨46, true, (164007/1000000)⟩, ⟨149, true, (113657/1000000)⟩, ⟨126, true, (7913/50000)⟩, ⟨249, false, (437395240713/500000000000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨23, false, (193683953203/1000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (665471/1000000)⟩, ⟨134, true, (574426258383/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22, 25, 26, 27, 31, 32, 33, 44, 48, 49, 50, 51, 52, 53, 58, 59, 60, 61, 62, 63, 66, 67, 69, 70, 71, 72, 73, 75, 76] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 95, [16, 38, 24], ⟨249, true, (411337/500000)⟩⟩, ⟨.polynomial 72, [24, 39, 15], ⟨259, true, (595381/1000000)⟩⟩, ⟨.polynomial 73, [29, 19, 5], ⟨127, true, (466169/1000000)⟩⟩, ⟨.polynomial 73, [13, 30, 6], ⟨267, false, (242033/1000000)⟩⟩, ⟨.polynomial 59, [5, 19, 44, 8, 11], ⟨457, true, (108271/1000000)⟩⟩, ⟨.polynomial 114, [5, 20, 45, 11, 12], ⟨147, true, (268721/1000000)⟩⟩, ⟨.polynomial 115, [43, 39, 41, 32, 19], ⟨139, true, (51989/250000)⟩⟩, ⟨.polynomial 116, [1, 40, 33, 10, 20], ⟨179, true, (61497/500000)⟩⟩]
def state94 : List Endpoint := [⟨179, true, (61497/500000)⟩, ⟨139, true, (51989/250000)⟩, ⟨147, true, (268721/1000000)⟩, ⟨457, true, (108271/1000000)⟩, ⟨267, false, (242033/1000000)⟩, ⟨127, true, (466169/1000000)⟩, ⟨259, true, (595381/1000000)⟩, ⟨249, true, (411337/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 117, [33, 11, 13, 23, 21], ⟨67, true, (29217/250000)⟩⟩, ⟨.polynomial 118, [0, 42, 31, 12, 18], ⟨16, true, (147099/1000000)⟩⟩, ⟨.polynomial 102, [26, 13, 37, 25, 23], ⟨267, true, (213027/1000000)⟩⟩, ⟨.polynomial 102, [27, 14, 38, 26, 7], ⟨146, true, (270839/1000000)⟩⟩, ⟨.polynomial 119, [1, 45, 50, 15, 21], ⟨126, true, (1369/8000)⟩⟩, ⟨.polynomial 120, [33, 28, 53, 32, 9], ⟨347, true, (77401/500000)⟩⟩, ⟨.polynomial 121, [54, 17, 11, 29, 10], ⟨147, true, (27627/100000)⟩⟩, ⟨.polynomial 122, [2, 57, 18, 17, 12, 40, 11], ⟨14, true, (143703/250000)⟩⟩]
def state95 : List Endpoint := [⟨14, true, (143703/250000)⟩, ⟨147, true, (27627/100000)⟩, ⟨347, true, (77401/500000)⟩, ⟨126, true, (1369/8000)⟩, ⟨146, true, (270839/1000000)⟩, ⟨267, true, (213027/1000000)⟩, ⟨16, true, (147099/1000000)⟩, ⟨67, true, (29217/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 123, [8, 37, 50, 16, 9, 56, 44], ⟨137, true, (71937/500000)⟩⟩, ⟨.polynomial 30, [33, 10, 55, 54, 16, 52, 47], ⟨469, true, (331367/1000000)⟩⟩, ⟨.polynomial 30, [34, 11, 56, 55, 17, 53, 26], ⟨123, true, (289827/500000)⟩⟩, ⟨.polynomial 31, [42, 12, 57, 55, 17, 54, 49], ⟨569, true, (260069/1000000)⟩⟩, ⟨.polynomial 124, [1, 62, 38, 60, 52, 31, 32], ⟨12, true, (114743/1000000)⟩⟩, ⟨.polynomial 125, [2, 36, 56, 61, 8, 7, 32], ⟨236, true, (33001/100000)⟩⟩, ⟨.polynomial 61, [24, 25, 62, 12, 64, 9, 35], ⟨27, true, (248113/1000000)⟩⟩, ⟨.polynomial 35, [25, 56, 7, 61, 2, 5, 52], ⟨69, true, (29649/200000)⟩⟩]
def state96 : List Endpoint := [⟨69, true, (29649/200000)⟩, ⟨27, true, (248113/1000000)⟩, ⟨236, true, (33001/100000)⟩, ⟨12, true, (114743/1000000)⟩, ⟨569, true, (260069/1000000)⟩, ⟨123, true, (289827/500000)⟩, ⟨469, true, (331367/1000000)⟩, ⟨137, true, (71937/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨69, true, (29649/200000)⟩, ⟨27, true, (248113/1000000)⟩, ⟨236, true, (33001/100000)⟩, ⟨569, true, (260069/1000000)⟩, ⟨469, true, (331367/1000000)⟩, ⟨137, true, (71937/500000)⟩, ⟨147, true, (27627/100000)⟩, ⟨347, true, (77401/500000)⟩, ⟨126, true, (1369/8000)⟩, ⟨146, true, (270839/1000000)⟩, ⟨267, true, (213027/1000000)⟩, ⟨457, true, (108271/1000000)⟩, ⟨167, true, (22623/200000)⟩, ⟨467, true, (15109/125000)⟩, ⟨246, true, (102601/250000)⟩, ⟨124, false, (219095131377/250000000000)⟩, ⟨123, false, (5075468843/7812500000)⟩, ⟨59, false, (32896303097/50000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 4, 6, 7, 9, 10, 11, 12, 13, 19, 27, 39, 40, 53, 54, 55, 59, 62, 63, 64, 65, 66] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 36, [1, 23, 21], ⟨24, true, (434113/1000000)⟩⟩, ⟨.polynomial 66, [22, 21, 12], ⟨245, true, (294271/1000000)⟩⟩, ⟨.polynomial 86, [16, 10, 11], ⟨124, true, (53273/62500)⟩⟩, ⟨.polynomial 86, [18, 11, 12], ⟨246, false, (434417/1000000)⟩⟩, ⟨.polynomial 104, [25, 14, 17], ⟨246, true, (426899/1000000)⟩⟩, ⟨.polynomial 104, [1, 26, 18], ⟨267, false, (44109/200000)⟩⟩, ⟨.polynomial 104, [2, 16, 19], ⟨247, false, (50259/500000)⟩⟩, ⟨.polynomial 93, [2, 26, 11], ⟨249, true, (425633/500000)⟩⟩]
def state97 : List Endpoint := [⟨249, true, (425633/500000)⟩, ⟨247, false, (50259/500000)⟩, ⟨267, false, (44109/200000)⟩, ⟨246, true, (426899/1000000)⟩, ⟨246, false, (434417/1000000)⟩, ⟨124, true, (53273/62500)⟩, ⟨245, true, (294271/1000000)⟩, ⟨24, true, (434113/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 43, [16, 18, 20], ⟨127, true, (497267/1000000)⟩⟩, ⟨.polynomial 126, [16, 14, 15], ⟨134, true, (287473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,4, false⟩, [27, 13, 10, 32, 9, 8, 2], ⟨246, true, (428281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [27, 29, 19, 13, 8, 1], ⟨146, true, (136731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,7, false⟩, [27, 0, 20, 1, 5, 3], ⟨267, true, (11149/50000)⟩⟩]
def state98 : List Endpoint := [⟨267, true, (11149/50000)⟩, ⟨146, true, (136731/500000)⟩, ⟨246, true, (428281/1000000)⟩, ⟨134, true, (287473/500000)⟩, ⟨127, true, (497267/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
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
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 7) (low := (11149/50000)) (high := (44109/200000))
    hstate98 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppmmpp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmppp
