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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmppmmp

/-! The scalar contradiction of the RE/HA route Rmpmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmmpm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (7,4,0) false, Bracket.fact (3,7,9) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-206740761719/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43354896937/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-81063315657/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-42850410429/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-559289183/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-208909751887/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((66012217773/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((10232193783/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-14370449761/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-77453149239/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-34247/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1256993991/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-213119537/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((33235448169/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-24229669031/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((15089888211/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (3,7,9) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((156575798651/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨139, false, (156575798651/250000000000)⟩, ⟨136, false, (542189649851/1000000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨245, false, (61529253761/125000000000)⟩, ⟨235, false, (654689/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨59, false, (36902104659/62500000000)⟩, ⟨58, false, (857969/1000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨14, false, (72283/100000)⟩, ⟨36, false, (572067155579/1000000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨25, false, (328820230453/500000000000)⟩, ⟨24, false, (160323826493/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (63470746239/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (193831632727/1000000000000)⟩, ⟨39, true, (174794003647/500000000000)⟩, ⟨13, true, (75009323421/500000000000)⟩, ⟨35, true, (339527/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (129937780437/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35291999769/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (156575798651/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((156575798651/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (542189649851/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((542189649851/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (871351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((871351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (864861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((864861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (822513522207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((822513522207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (864861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((864861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (61529253761/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((61529253761/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (654689/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((654689/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (566214983229/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((566214983229/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (36902104659/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((36902104659/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (857969/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((857969/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (62983864333/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((62983864333/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (72283/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((72283/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (572067155579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((572067155579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (871351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((871351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (806168367273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((806168367273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (506008578681/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((506008578681/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (328820230453/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((328820230453/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (160323826493/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((160323826493/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (135139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-135139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (128649/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-128649/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (63470746239/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-63470746239/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (193831632727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-193831632727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (174794003647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-174794003647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (75009323421/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-75009323421/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (339527/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-339527/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (129937780437/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-129937780437/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (35291999769/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-35291999769/125000000000))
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
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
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
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 9 0 3 4 6
def clause : Clause := [[(1,[34, 569]), (-1,[346, 59]), (-1,[46, 359]), (-1,[36, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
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
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    signed_clause hs C71.terms (by
      have h := p.upper_area.1
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have h := p.upper_area.2
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 58, 48], ⟨24, true, (315937/1000000)⟩⟩, ⟨.polynomial 1, [3, 39, 37], ⟨156, false, (499351/1000000)⟩⟩, ⟨.polynomial 2, [4, 37, 28], ⟨357, false, (685351/1000000)⟩⟩, ⟨.polynomial 3, [66, 56, 64, 60, 12], ⟨37, true, (81011/500000)⟩⟩, ⟨.polynomial 4, [73, 43, 66, 56, 18], ⟨123, true, (61053/500000)⟩⟩, ⟨.polynomial 5, [68, 41, 67, 43, 7], ⟨36, true, (233439/1000000)⟩⟩, ⟨.polynomial 6, [48, 42, 47, 44, 8], ⟨346, true, (115263/1000000)⟩⟩, ⟨.polynomial 7, [66, 55, 65, 56, 25], ⟨146, true, (141103/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (141103/1000000)⟩, ⟨346, true, (115263/1000000)⟩, ⟨36, true, (233439/1000000)⟩, ⟨123, true, (61053/500000)⟩, ⟨37, true, (81011/500000)⟩, ⟨357, false, (685351/1000000)⟩, ⟨156, false, (499351/1000000)⟩, ⟨24, true, (315937/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 46, 71, 54, 15], ⟨56, true, (136567/1000000)⟩⟩, ⟨.polynomial 9, [50, 31, 44, 1, 10], ⟨147, true, (71621/500000)⟩⟩, ⟨.polynomial 10, [56, 46, 55, 48, 8], ⟨236, true, (51961/500000)⟩⟩, ⟨.polynomial 11, [56, 68, 33, 79, 55, 2, 22], ⟨267, true, (2061/20000)⟩⟩, ⟨.polynomial 12, [48, 69, 34, 75, 47, 3, 23], ⟨367, true, (40407/250000)⟩⟩, ⟨.polynomial 13, [63, 68, 45, 79, 60, 71, 18], ⟨56, true, (41227/250000)⟩⟩, ⟨.polynomial 14, [64, 68, 46, 79, 63, 71, 18], ⟨47, true, (25059/200000)⟩⟩, ⟨.polynomial 15, [14, 51, 63, 77, 73, 10, 18], ⟨26, true, (131181/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (131181/1000000)⟩, ⟨47, true, (25059/200000)⟩, ⟨56, true, (41227/250000)⟩, ⟨367, true, (40407/250000)⟩, ⟨267, true, (2061/20000)⟩, ⟨236, true, (51961/500000)⟩, ⟨147, true, (71621/500000)⟩, ⟨56, true, (136567/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 72, 74, 53, 10, 45, 31], ⟨569, true, (19801/200000)⟩⟩, ⟨.polynomial 17, [80, 39, 55, 71, 3, 52, 30], ⟨157, true, (476/3125)⟩⟩, ⟨.polynomial 18, [60, 40, 50, 5, 57, 46, 21], ⟨567, true, (28429/250000)⟩⟩, ⟨.polynomial 19, [82, 38, 76, 53, 15, 43, 16], ⟨68, true, (126751/1000000)⟩⟩, ⟨.polynomial 20, [89, 43, 72, 73, 83, 63, 37], ⟨379, true, (74317/500000)⟩⟩, ⟨.polynomial 21, [5, 79, 69], ⟨24, true, (317181/1000000)⟩⟩, ⟨.polynomial 22, [18, 75, 1], ⟨39, true, (50457/125000)⟩⟩, ⟨.polynomial 23, [8, 77, 13], ⟨14, true, (361537/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (361537/1000000)⟩, ⟨39, true, (50457/125000)⟩, ⟨24, true, (317181/1000000)⟩, ⟨379, true, (74317/500000)⟩, ⟨68, true, (126751/1000000)⟩, ⟨567, true, (28429/250000)⟩, ⟨157, true, (476/3125)⟩, ⟨569, true, (19801/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 78, 6], ⟨15, true, (4229/12500)⟩⟩, ⟨.polynomial 25, [14, 71, 63], ⟨235, true, (144961/500000)⟩⟩, ⟨.polynomial 26, [70, 14, 48], ⟨126, true, (5781/20000)⟩⟩, ⟨.polynomial 27, [30, 62, 17], ⟨347, false, (628619/1000000)⟩⟩, ⟨.polynomial 28, [21, 15, 56], ⟨347, true, (369891/1000000)⟩⟩, ⟨.polynomial 29, [67, 16, 10], ⟨357, true, (46043/125000)⟩⟩, ⟨.polynomial 30, [68, 63, 13], ⟨359, true, (57001/200000)⟩⟩, ⟨.polynomial 31, [66, 18, 53], ⟨136, true, (86907/250000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (86907/250000)⟩, ⟨359, true, (57001/200000)⟩, ⟨357, true, (46043/125000)⟩, ⟨347, true, (369891/1000000)⟩, ⟨347, false, (628619/1000000)⟩, ⟨126, true, (5781/20000)⟩, ⟨235, true, (144961/500000)⟩, ⟨15, true, (4229/12500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6, 38], ⟨234, true, (150421/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨123, true, (150421/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨13, true, (4229/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [53, 83, 93, 19, 11, 84], ⟨146, true, (9567/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [52, 79, 89, 101, 96, 86, 65], ⟨457, true, (145717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 30, 95, 31, 94, 7, 0], ⟨567, true, (35007/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [53, 31, 96, 32, 94, 7, 67], ⟨569, true, (141743/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 29, 93, 24, 95, 68, 64], ⟨579, true, (129859/1000000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (129859/1000000)⟩, ⟨569, true, (141743/1000000)⟩, ⟨567, true, (35007/250000)⟩, ⟨457, true, (145717/1000000)⟩, ⟨146, true, (9567/62500)⟩, ⟨13, true, (4229/12500)⟩, ⟨123, true, (150421/1000000)⟩, ⟨234, true, (150421/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (129859/1000000)⟩, ⟨569, true, (141743/1000000)⟩, ⟨567, true, (35007/250000)⟩, ⟨457, true, (145717/1000000)⟩, ⟨146, true, (9567/62500)⟩, ⟨13, true, (4229/12500)⟩, ⟨123, true, (150421/1000000)⟩, ⟨136, true, (86907/250000)⟩, ⟨359, true, (57001/200000)⟩, ⟨347, true, (369891/1000000)⟩, ⟨347, false, (628619/1000000)⟩, ⟨126, true, (5781/20000)⟩, ⟨235, true, (144961/500000)⟩, ⟨39, true, (50457/125000)⟩, ⟨24, true, (317181/1000000)⟩, ⟨379, true, (74317/500000)⟩, ⟨68, true, (126751/1000000)⟩, ⟨157, true, (476/3125)⟩, ⟨26, true, (131181/1000000)⟩, ⟨47, true, (25059/200000)⟩, ⟨56, true, (41227/250000)⟩, ⟨367, true, (40407/250000)⟩, ⟨147, true, (71621/500000)⟩, ⟨346, true, (115263/1000000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨136, false, (542189649851/1000000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨235, false, (654689/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨59, false, (36902104659/62500000000)⟩, ⟨58, false, (857969/1000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨24, false, (160323826493/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (193831632727/1000000000000)⟩, ⟨35, true, (339527/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 26, 27, 30, 33, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 67, 69, 70, 71, 72, 73, 75, 78, 79, 80, 81, 82, 83, 86, 88, 90, 91, 93, 94, 95, 97, 98, 100, 103, 104, 105, 107, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [34, 17, 63, 65, 18, 58, 11], ⟨267, true, (131181/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 18, 64, 66, 67, 49, 5], ⟨467, true, (10187/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [35, 45, 18, 22, 74, 14, 63], ⟨236, true, (30523/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [35, 3, 65, 68, 71, 16], ⟨37, true, (170539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [34, 56, 62, 1, 74, 0, 69], ⟨67, true, (52007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [32, 9, 12, 28, 77, 19, 76], ⟨26, true, (45777/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [33, 28, 57, 15, 62, 32], ⟨357, false, (619503/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 5, 28, 30, 60, 56, 24], ⟨156, true, (114427/500000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (114427/500000)⟩, ⟨357, false, (619503/1000000)⟩, ⟨26, true, (45777/250000)⟩, ⟨67, true, (52007/500000)⟩, ⟨37, true, (170539/1000000)⟩, ⟨236, true, (30523/250000)⟩, ⟨467, true, (10187/100000)⟩, ⟨267, true, (131181/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [34, 0, 15, 60, 76, 13], ⟨36, true, (307019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [35, 1, 16, 61, 21, 15], ⟨236, true, (131719/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 31, 62, 64, 57, 55], ⟨468, true, (60461/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [36, 53, 32, 62, 16, 75], ⟨17, true, (52943/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [37, 54, 33, 63, 67, 16], ⟨147, true, (29059/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [38, 55, 34, 64, 66, 5], ⟨157, true, (79147/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [39, 56, 35, 65, 22, 58, 15], ⟨579, true, (67147/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [39, 55, 30, 66, 87, 86, 84], ⟨27, true, (120619/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (120619/1000000)⟩, ⟨579, true, (67147/500000)⟩, ⟨157, true, (79147/500000)⟩, ⟨147, true, (29059/200000)⟩, ⟨17, true, (52943/500000)⟩, ⟨468, true, (60461/500000)⟩, ⟨236, true, (131719/1000000)⟩, ⟨36, true, (307019/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [14, 58], ⟨124, true, (17543/25000)⟩⟩, ⟨.polynomial 36, [15, 59], ⟨134, true, (17543/25000)⟩⟩, ⟨.polynomial 37, [20, 60], ⟨135, true, (369939/500000)⟩⟩, ⟨.polynomial 0, [13, 85, 78], ⟨24, true, (92277/250000)⟩⟩, ⟨.polynomial 38, [4, 82, 77], ⟨29, true, (306619/1000000)⟩⟩, ⟨.polynomial 39, [40, 9, 8], ⟨14, true, (94119/250000)⟩⟩, ⟨.polynomial 40, [87, 10, 8], ⟨15, true, (17859/50000)⟩⟩, ⟨.polynomial 41, [88, 85, 8], ⟨59, true, (160147/500000)⟩⟩]
def state7 : List Endpoint := [⟨59, true, (160147/500000)⟩, ⟨15, true, (17859/50000)⟩, ⟨14, true, (94119/250000)⟩, ⟨29, true, (306619/1000000)⟩, ⟨24, true, (92277/250000)⟩, ⟨135, true, (369939/500000)⟩, ⟨134, true, (17543/25000)⟩, ⟨124, true, (17543/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨59, true, (160147/500000)⟩, ⟨15, true, (17859/50000)⟩, ⟨14, true, (94119/250000)⟩, ⟨29, true, (306619/1000000)⟩, ⟨24, true, (92277/250000)⟩, ⟨135, true, (369939/500000)⟩, ⟨134, true, (17543/25000)⟩, ⟨124, true, (17543/25000)⟩, ⟨147, true, (29059/200000)⟩, ⟨17, true, (52943/500000)⟩, ⟨468, true, (60461/500000)⟩, ⟨236, true, (131719/1000000)⟩, ⟨36, true, (307019/1000000)⟩, ⟨156, true, (114427/500000)⟩, ⟨67, true, (52007/500000)⟩, ⟨467, true, (10187/100000)⟩, ⟨267, true, (131181/1000000)⟩, ⟨569, true, (141743/1000000)⟩, ⟨567, true, (35007/250000)⟩, ⟨457, true, (145717/1000000)⟩, ⟨13, true, (4229/12500)⟩, ⟨136, true, (86907/250000)⟩, ⟨56, true, (41227/250000)⟩, ⟨367, true, (40407/250000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨136, false, (542189649851/1000000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨235, false, (654689/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨24, false, (160323826493/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (193831632727/1000000000000)⟩, ⟨35, true, (339527/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 22, 23, 25, 26, 27, 29, 31, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 95, 96] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [9, 14, 40], ⟨16, true, (3029/10000)⟩⟩, ⟨.polynomial 43, [12, 53, 49], ⟨235, true, (317719/1000000)⟩⟩, ⟨.polynomial 44, [50, 25, 20], ⟨357, true, (12333/31250)⟩⟩, ⟨.polynomial 45, [51, 49, 20], ⟨359, true, (327743/1000000)⟩⟩, ⟨.polynomial 46, [19, 14, 41], ⟨478, true, (19737/62500)⟩⟩, ⟨.polynomial 4, [67, 10, 25, 3, 38], ⟨123, true, (25291/125000)⟩⟩, ⟨.polynomial 47, [66, 53, 26, 3, 32], ⟨37, true, (225709/1000000)⟩⟩, ⟨.polynomial 48, [5, 28, 1, 55, 33], ⟨236, true, (148349/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (148349/1000000)⟩, ⟨37, true, (225709/1000000)⟩, ⟨123, true, (25291/125000)⟩, ⟨478, true, (19737/62500)⟩, ⟨359, true, (327743/1000000)⟩, ⟨357, true, (12333/31250)⟩, ⟨235, true, (317719/1000000)⟩, ⟨16, true, (3029/10000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [58, 29, 14, 56, 34], ⟨346, true, (6311/50000)⟩⟩, ⟨.polynomial 7, [11, 62, 67, 16, 45], ⟨146, true, (78179/500000)⟩⟩, ⟨.polynomial 49, [30, 50, 9, 57, 35], ⟨17, true, (54993/500000)⟩⟩, ⟨.polynomial 50, [5, 19, 18, 58, 38], ⟨127, true, (109447/1000000)⟩⟩, ⟨.polynomial 9, [18, 52, 59, 2, 37], ⟨147, true, (147183/1000000)⟩⟩, ⟨.polynomial 51, [18, 53, 60, 26, 38], ⟨157, true, (166163/1000000)⟩⟩, ⟨.polynomial 12, [35, 71, 54, 74, 61, 36, 46], ⟨367, true, (87973/500000)⟩⟩, ⟨.polynomial 15, [19, 36, 68, 35, 73, 9, 42], ⟨26, true, (103249/500000)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (103249/500000)⟩, ⟨367, true, (87973/500000)⟩, ⟨157, true, (166163/1000000)⟩, ⟨147, true, (147183/1000000)⟩, ⟨127, true, (109447/1000000)⟩, ⟨17, true, (54993/500000)⟩, ⟨146, true, (78179/500000)⟩, ⟨346, true, (6311/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [67, 36, 72, 10, 19, 63, 40], ⟨27, true, (12581/100000)⟩⟩, ⟨.polynomial 53, [76, 38, 61, 37, 75, 22, 44], ⟨56, true, (3877/20000)⟩⟩, ⟨.polynomial 54, [77, 65, 37, 38, 75, 24, 44], ⟨47, true, (951/6250)⟩⟩, ⟨.polynomial 55, [1, 66, 37, 39, 76, 40, 45], ⟨67, true, (112161/1000000)⟩⟩, ⟨.polynomial 56, [25, 78, 21, 11, 40, 64, 53], ⟨146, true, (5213/31250)⟩⟩, ⟨.polynomial 21, [5, 79, 74], ⟨24, true, (196249/500000)⟩⟩, ⟨.polynomial 57, [5, 78, 73], ⟨29, true, (31181/100000)⟩⟩, ⟨.polynomial 24, [80, 12, 9], ⟨15, true, (369149/1000000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (369149/1000000)⟩, ⟨29, true, (31181/100000)⟩, ⟨24, true, (196249/500000)⟩, ⟨146, true, (5213/31250)⟩, ⟨67, true, (112161/1000000)⟩, ⟨47, true, (951/6250)⟩, ⟨56, true, (3877/20000)⟩, ⟨27, true, (12581/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [13, 4, 64], ⟨16, true, (315147/1000000)⟩⟩, ⟨.polynomial 25, [17, 77, 73], ⟨235, true, (334349/1000000)⟩⟩, ⟨.polynomial 26, [14, 42, 66], ⟨126, true, (83407/250000)⟩⟩, ⟨.polynomial 27, [54, 74, 14], ⟨347, false, (312339/500000)⟩⟩, ⟨.polynomial 59, [54, 75, 14], ⟨357, false, (153047/250000)⟩⟩, ⟨.polynomial 29, [77, 14, 47], ⟨357, true, (204487/500000)⟩⟩, ⟨.polynomial 31, [77, 15, 70], ⟨136, true, (180973/500000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (369149/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (369149/1000000)⟩, ⟨136, true, (180973/500000)⟩, ⟨357, true, (204487/500000)⟩, ⟨357, false, (153047/250000)⟩, ⟨347, false, (312339/500000)⟩, ⟨126, true, (83407/250000)⟩, ⟨235, true, (334349/1000000)⟩, ⟨16, true, (315147/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 85, 90, 16, 0, 26, 59], ⟨136, false, (66393/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 24, 91, 45, 90, 3, 52], ⟨567, true, (149527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [68, 25, 92, 46, 34, 30, 76], ⟨569, true, (77833/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 21, 24, 92, 19, 87, 8], ⟨267, true, (158473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 22, 25, 93, 94, 80, 15], ⟨467, true, (103899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 85, 89, 29, 20, 30, 94], ⟨67, true, (3641/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [65, 17, 7, 29, 100, 16, 99], ⟨26, true, (10917/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 2, 24, 30, 44, 84, 25], ⟨156, true, (24199/100000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (24199/100000)⟩, ⟨26, true, (10917/50000)⟩, ⟨67, true, (3641/31250)⟩, ⟨467, true, (103899/1000000)⟩, ⟨267, true, (158473/1000000)⟩, ⟨569, true, (77833/500000)⟩, ⟨567, true, (149527/1000000)⟩, ⟨136, false, (66393/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (24199/100000)⟩, ⟨26, true, (10917/50000)⟩, ⟨67, true, (3641/31250)⟩, ⟨467, true, (103899/1000000)⟩, ⟨267, true, (158473/1000000)⟩, ⟨569, true, (77833/500000)⟩, ⟨567, true, (149527/1000000)⟩, ⟨136, false, (66393/125000)⟩, ⟨13, true, (369149/1000000)⟩, ⟨136, true, (180973/500000)⟩, ⟨357, false, (153047/250000)⟩, ⟨235, true, (334349/1000000)⟩, ⟨16, true, (315147/1000000)⟩, ⟨29, true, (31181/100000)⟩, ⟨146, true, (5213/31250)⟩, ⟨47, true, (951/6250)⟩, ⟨56, true, (3877/20000)⟩, ⟨367, true, (87973/500000)⟩, ⟨123, true, (25291/125000)⟩, ⟨478, true, (19737/62500)⟩, ⟨359, true, (327743/1000000)⟩, ⟨135, true, (369939/500000)⟩, ⟨134, true, (17543/25000)⟩, ⟨457, true, (145717/1000000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨24, false, (160323826493/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 21, 22, 25, 34, 35, 36, 45, 46, 59, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [25, 0, 9, 46, 57, 8], ⟨36, true, (80367/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [26, 1, 10, 47, 12, 19], ⟨236, true, (80239/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 8, 19, 48, 49, 43, 21], ⟨468, true, (25369/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 41, 20, 48, 11, 15], ⟨17, true, (23963/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 42, 21, 49, 26, 18], ⟨147, true, (6083/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 43, 22, 50, 26, 5], ⟨157, true, (85959/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 44, 23, 51, 26, 45, 11], ⟨579, true, (72537/500000)⟩⟩, ⟨.polynomial 35, [10, 45], ⟨124, true, (703749/1000000)⟩⟩]
def state13 : List Endpoint := [⟨124, true, (703749/1000000)⟩, ⟨579, true, (72537/500000)⟩, ⟨157, true, (85959/500000)⟩, ⟨147, true, (6083/40000)⟩, ⟨17, true, (23963/200000)⟩, ⟨468, true, (25369/200000)⟩, ⟨236, true, (80239/500000)⟩, ⟨36, true, (80367/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [11, 46], ⟨134, true, (703749/1000000)⟩⟩, ⟨.polynomial 37, [15, 47], ⟨135, true, (749377/1000000)⟩⟩, ⟨.polynomial 0, [11, 66, 61], ⟨24, true, (20217/50000)⟩⟩, ⟨.polynomial 39, [26, 7, 6], ⟨14, true, (8481/20000)⟩⟩, ⟨.polynomial 40, [67, 8, 6], ⟨15, true, (384733/1000000)⟩⟩, ⟨.polynomial 41, [68, 67, 6], ⟨59, true, (165537/500000)⟩⟩, ⟨.polynomial 42, [10, 16, 52], ⟨16, true, (329327/1000000)⟩⟩, ⟨.polynomial 43, [13, 65, 61], ⟨235, true, (173239/500000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (173239/500000)⟩, ⟨16, true, (329327/1000000)⟩, ⟨59, true, (165537/500000)⟩, ⟨15, true, (384733/1000000)⟩, ⟨14, true, (8481/20000)⟩, ⟨24, true, (20217/50000)⟩, ⟨135, true, (749377/1000000)⟩, ⟨134, true, (703749/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [62, 60, 21], ⟨359, true, (170833/500000)⟩⟩, ⟨.polynomial 46, [20, 14, 52], ⟨478, true, (10117/31250)⟩⟩, ⟨.polynomial 4, [76, 8, 26, 2, 49], ⟨123, true, (226767/1000000)⟩⟩, ⟨.polynomial 48, [3, 28, 0, 65, 44], ⟨236, true, (42031/250000)⟩⟩, ⟨.polynomial 6, [68, 29, 11, 66, 45], ⟨346, true, (2571/20000)⟩⟩, ⟨.polynomial 60, [10, 64, 9, 73, 49], ⟨45, true, (24997/125000)⟩⟩, ⟨.polynomial 49, [30, 60, 7, 67, 29], ⟨17, true, (61149/500000)⟩⟩, ⟨.polynomial 50, [4, 18, 15, 68, 49], ⟨127, true, (115549/1000000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (115549/1000000)⟩, ⟨17, true, (61149/500000)⟩, ⟨45, true, (24997/125000)⟩, ⟨346, true, (2571/20000)⟩, ⟨236, true, (42031/250000)⟩, ⟨123, true, (226767/1000000)⟩, ⟨478, true, (10117/31250)⟩, ⟨359, true, (170833/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [15, 62, 69, 38, 31], ⟨147, true, (15243/100000)⟩⟩, ⟨.polynomial 51, [15, 63, 70, 25, 32], ⟨157, true, (86791/500000)⟩⟩, ⟨.polynomial 12, [35, 81, 64, 83, 71, 42, 56], ⟨367, true, (91167/500000)⟩⟩, ⟨.polynomial 15, [16, 36, 78, 35, 83, 8, 53], ⟨26, true, (14581/62500)⟩⟩, ⟨.polynomial 52, [77, 36, 82, 9, 41, 73, 52], ⟨27, true, (33697/250000)⟩⟩, ⟨.polynomial 53, [7, 38, 71, 37, 85, 19, 55], ⟨56, true, (203967/1000000)⟩⟩, ⟨.polynomial 54, [8, 75, 53, 38, 85, 21, 55], ⟨47, true, (39547/250000)⟩⟩, ⟨.polynomial 55, [1, 76, 37, 39, 86, 40, 56], ⟨67, true, (123747/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (123747/1000000)⟩, ⟨47, true, (39547/250000)⟩, ⟨56, true, (203967/1000000)⟩, ⟨27, true, (33697/250000)⟩, ⟨26, true, (14581/62500)⟩, ⟨367, true, (91167/500000)⟩, ⟨157, true, (86791/500000)⟩, ⟨147, true, (15243/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (123747/1000000)⟩, ⟨47, true, (39547/250000)⟩, ⟨56, true, (203967/1000000)⟩, ⟨27, true, (33697/250000)⟩, ⟨26, true, (14581/62500)⟩, ⟨367, true, (91167/500000)⟩, ⟨157, true, (86791/500000)⟩, ⟨147, true, (15243/100000)⟩, ⟨127, true, (115549/1000000)⟩, ⟨17, true, (61149/500000)⟩, ⟨45, true, (24997/125000)⟩, ⟨346, true, (2571/20000)⟩, ⟨236, true, (42031/250000)⟩, ⟨123, true, (226767/1000000)⟩, ⟨478, true, (10117/31250)⟩, ⟨359, true, (170833/500000)⟩, ⟨59, true, (165537/500000)⟩, ⟨15, true, (384733/1000000)⟩, ⟨135, true, (749377/1000000)⟩, ⟨134, true, (703749/1000000)⟩, ⟨36, true, (80367/250000)⟩, ⟨267, true, (158473/1000000)⟩, ⟨567, true, (149527/1000000)⟩, ⟨13, true, (369149/1000000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨24, false, (160323826493/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 31, 36, 38, 40, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [18, 56, 17, 11, 23, 42, 31], ⟨146, true, (8807/50000)⟩⟩, ⟨.polynomial 21, [5, 57, 52], ⟨24, true, (13103/31250)⟩⟩, ⟨.polynomial 57, [5, 56, 51], ⟨29, true, (80197/250000)⟩⟩, ⟨.polynomial 24, [58, 12, 9], ⟨15, true, (4861/12500)⟩⟩, ⟨.polynomial 58, [13, 4, 42], ⟨16, true, (67809/200000)⟩⟩, ⟨.polynomial 25, [17, 55, 51], ⟨235, true, (88531/250000)⟩⟩, ⟨.polynomial 26, [14, 27, 44], ⟨126, true, (183511/500000)⟩⟩, ⟨.polynomial 27, [33, 52, 14], ⟨347, false, (619431/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, false, (619431/1000000)⟩, ⟨126, true, (183511/500000)⟩, ⟨235, true, (88531/250000)⟩, ⟨16, true, (67809/200000)⟩, ⟨15, true, (4861/12500)⟩, ⟨29, true, (80197/250000)⟩, ⟨24, true, (13103/31250)⟩, ⟨146, true, (8807/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 59, [33, 53, 14], ⟨357, false, (604769/1000000)⟩⟩, ⟨.polynomial 29, [55, 14, 31], ⟨357, true, (424861/1000000)⟩⟩, ⟨.polynomial 31, [55, 15, 48], ⟨136, true, (184167/500000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (4861/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [46, 63, 68, 16, 0, 25, 38], ⟨136, false, (262369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [46, 62, 67, 16, 23, 65, 53], ⟨457, true, (73423/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 25, 70, 34, 69, 4, 0], ⟨567, true, (30551/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [47, 26, 71, 35, 31, 30, 55], ⟨569, true, (159649/1000000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (159649/1000000)⟩, ⟨567, true, (30551/200000)⟩, ⟨457, true, (73423/500000)⟩, ⟨136, false, (262369/500000)⟩, ⟨13, true, (4861/12500)⟩, ⟨136, true, (184167/500000)⟩, ⟨357, true, (424861/1000000)⟩, ⟨357, false, (604769/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 22, 25, 71, 20, 66, 9], ⟨267, true, (86063/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 23, 26, 72, 73, 59, 16], ⟨467, true, (26319/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [44, 17, 7, 29, 44], ⟨346, false, (320387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 1, 24, 30, 37, 62, 25], ⟨156, true, (24751/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 0, 9, 66, 77, 8], ⟨36, true, (41069/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [46, 1, 10, 67, 15, 34], ⟨236, true, (21737/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [13, 7, 27, 68, 69, 63, 36], ⟨468, true, (128483/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 61, 28, 68, 11, 18], ⟨17, true, (129011/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (129011/1000000)⟩, ⟨468, true, (128483/1000000)⟩, ⟨236, true, (21737/125000)⟩, ⟨36, true, (41069/125000)⟩, ⟨156, true, (24751/100000)⟩, ⟨346, false, (320387/1000000)⟩, ⟨467, true, (26319/250000)⟩, ⟨267, true, (86063/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [11, 62, 29, 69, 50, 5], ⟨347, false, (615083/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 63, 30, 70, 44, 24], ⟨147, true, (155943/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 64, 31, 71, 44, 6], ⟨157, true, (176679/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 65, 32, 72, 42, 66, 11], ⟨579, true, (148883/1000000)⟩⟩, ⟨.polynomial 35, [10, 66], ⟨124, true, (352563/500000)⟩⟩, ⟨.polynomial 36, [11, 67], ⟨134, true, (352563/500000)⟩⟩, ⟨.polynomial 37, [15, 68], ⟨135, true, (150521/200000)⟩⟩, ⟨.polynomial 39, [32, 7, 5], ⟨14, true, (221571/500000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (221571/500000)⟩, ⟨135, true, (150521/200000)⟩, ⟨134, true, (352563/500000)⟩, ⟨124, true, (352563/500000)⟩, ⟨579, true, (148883/1000000)⟩, ⟨157, true, (176679/1000000)⟩, ⟨147, true, (155943/1000000)⟩, ⟨347, false, (615083/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [87, 8, 5], ⟨15, true, (39869/100000)⟩⟩, ⟨.polynomial 41, [88, 87, 5], ⟨59, true, (334883/1000000)⟩⟩, ⟨.polynomial 42, [10, 34, 72], ⟨16, true, (172879/500000)⟩⟩, ⟨.polynomial 43, [13, 85, 81], ⟨235, true, (44987/125000)⟩⟩, ⟨.polynomial 45, [82, 80, 20], ⟨359, true, (345649/1000000)⟩⟩, ⟨.polynomial 46, [19, 14, 72], ⟨478, true, (326759/1000000)⟩⟩, ⟨.polynomial 4, [96, 7, 26, 2, 69], ⟨123, true, (120473/500000)⟩⟩, ⟨.polynomial 48, [3, 28, 0, 85, 64], ⟨236, true, (3557/20000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (3557/20000)⟩, ⟨123, true, (120473/500000)⟩, ⟨478, true, (326759/1000000)⟩, ⟨359, true, (345649/1000000)⟩, ⟨235, true, (44987/125000)⟩, ⟨16, true, (172879/500000)⟩, ⟨59, true, (334883/1000000)⟩, ⟨15, true, (39869/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (3557/20000)⟩, ⟨123, true, (120473/500000)⟩, ⟨478, true, (326759/1000000)⟩, ⟨359, true, (345649/1000000)⟩, ⟨16, true, (172879/500000)⟩, ⟨59, true, (334883/1000000)⟩, ⟨15, true, (39869/100000)⟩, ⟨14, true, (221571/500000)⟩, ⟨135, true, (150521/200000)⟩, ⟨134, true, (352563/500000)⟩, ⟨124, true, (352563/500000)⟩, ⟨147, true, (155943/1000000)⟩, ⟨347, false, (615083/1000000)⟩, ⟨36, true, (41069/125000)⟩, ⟨156, true, (24751/100000)⟩, ⟨267, true, (86063/500000)⟩, ⟨567, true, (30551/200000)⟩, ⟨457, true, (73423/500000)⟩, ⟨136, false, (262369/500000)⟩, ⟨13, true, (4861/12500)⟩, ⟨136, true, (184167/500000)⟩, ⟨29, true, (80197/250000)⟩, ⟨24, true, (13103/31250)⟩, ⟨56, true, (203967/1000000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨24, false, (160323826493/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 19, 20, 23, 25, 26, 27, 28, 29, 37, 38, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [48, 20, 9, 46, 25], ⟨346, true, (3241/25000)⟩⟩, ⟨.polynomial 60, [23, 44, 8, 53, 29], ⟨45, true, (26059/125000)⟩⟩, ⟨.polynomial 49, [21, 40, 6, 47, 20], ⟨17, true, (651/5000)⟩⟩, ⟨.polynomial 50, [4, 14, 13, 48, 29], ⟨127, true, (29817/250000)⟩⟩, ⟨.polynomial 51, [12, 42, 49, 18, 22], ⟨157, true, (177251/1000000)⟩⟩, ⟨.polynomial 12, [25, 60, 43, 62, 50, 28, 35], ⟨367, true, (184771/1000000)⟩⟩, ⟨.polynomial 15, [28, 26, 57, 25, 62, 7, 32], ⟨26, true, (246299/1000000)⟩⟩, ⟨.polynomial 52, [56, 26, 61, 8, 28, 52, 31], ⟨27, true, (141157/1000000)⟩⟩]
def state22 : List Endpoint := [⟨27, true, (141157/1000000)⟩, ⟨26, true, (246299/1000000)⟩, ⟨367, true, (184771/1000000)⟩, ⟨157, true, (177251/1000000)⟩, ⟨127, true, (29817/250000)⟩, ⟨17, true, (651/5000)⟩, ⟨45, true, (26059/125000)⟩, ⟨346, true, (3241/25000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [6, 28, 50, 27, 64, 16, 34], ⟨56, true, (211531/1000000)⟩⟩, ⟨.polynomial 54, [7, 54, 26, 28, 64, 18, 34], ⟨47, true, (32609/200000)⟩⟩, ⟨.polynomial 55, [1, 55, 26, 29, 65, 30, 35], ⟨67, true, (130063/1000000)⟩⟩, ⟨.polynomial 56, [19, 67, 17, 10, 30, 53, 42], ⟨146, true, (45287/250000)⟩⟩, ⟨.polynomial 21, [5, 68, 63], ⟨24, true, (432299/1000000)⟩⟩, ⟨.polynomial 57, [5, 67, 62], ⟨29, true, (327157/1000000)⟩⟩, ⟨.polynomial 24, [69, 11, 9], ⟨15, true, (400451/1000000)⟩⟩, ⟨.polynomial 58, [12, 4, 53], ⟨16, true, (353263/1000000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (353263/1000000)⟩, ⟨15, true, (400451/1000000)⟩, ⟨29, true, (327157/1000000)⟩, ⟨24, true, (432299/1000000)⟩, ⟨146, true, (45287/250000)⟩, ⟨67, true, (130063/1000000)⟩, ⟨47, true, (32609/200000)⟩, ⟨56, true, (211531/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [16, 66, 62], ⟨235, true, (7277/20000)⟩⟩, ⟨.polynomial 26, [13, 32, 55], ⟨126, true, (192197/500000)⟩⟩, ⟨.polynomial 59, [43, 63, 13], ⟨357, false, (6011/10000)⟩⟩, ⟨.polynomial 29, [65, 13, 35], ⟨357, true, (215263/500000)⟩⟩, ⟨.polynomial 31, [65, 14, 58], ⟨136, true, (370771/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (400451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 73, 78, 15, 0, 23, 48], ⟨136, false, (130251/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 72, 77, 15, 21, 75, 63], ⟨457, true, (148407/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (148407/1000000)⟩, ⟨136, false, (130251/250000)⟩, ⟨13, true, (400451/1000000)⟩, ⟨136, true, (370771/1000000)⟩, ⟨357, true, (215263/500000)⟩, ⟨357, false, (6011/10000)⟩, ⟨126, true, (192197/500000)⟩, ⟨235, true, (7277/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 23, 80, 37, 79, 4, 0], ⟨567, true, (77259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [57, 24, 81, 38, 30, 28, 65], ⟨569, true, (80521/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 21, 23, 81, 19, 76, 8], ⟨267, true, (5599/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 22, 24, 82, 83, 69, 15], ⟨467, true, (21203/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [54, 16, 7, 27, 54], ⟨346, false, (156471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [41, 1, 23, 28, 37, 72, 24], ⟨156, true, (6261/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 0, 9, 76, 87, 8], ⟨36, true, (165843/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [56, 1, 10, 77, 14, 32], ⟨236, true, (180539/1000000)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (180539/1000000)⟩, ⟨36, true, (165843/500000)⟩, ⟨156, true, (6261/25000)⟩, ⟨346, false, (156471/500000)⟩, ⟨467, true, (21203/200000)⟩, ⟨267, true, (5599/31250)⟩, ⟨569, true, (80521/500000)⟩, ⟨567, true, (77259/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨236, true, (180539/1000000)⟩, ⟨36, true, (165843/500000)⟩, ⟨156, true, (6261/25000)⟩, ⟨346, false, (156471/500000)⟩, ⟨467, true, (21203/200000)⟩, ⟨267, true, (5599/31250)⟩, ⟨569, true, (80521/500000)⟩, ⟨567, true, (77259/500000)⟩, ⟨457, true, (148407/1000000)⟩, ⟨136, false, (130251/250000)⟩, ⟨13, true, (400451/1000000)⟩, ⟨136, true, (370771/1000000)⟩, ⟨357, false, (6011/10000)⟩, ⟨16, true, (353263/1000000)⟩, ⟨29, true, (327157/1000000)⟩, ⟨24, true, (432299/1000000)⟩, ⟨146, true, (45287/250000)⟩, ⟨67, true, (130063/1000000)⟩, ⟨47, true, (32609/200000)⟩, ⟨56, true, (211531/1000000)⟩, ⟨367, true, (184771/1000000)⟩, ⟨478, true, (326759/1000000)⟩, ⟨359, true, (345649/1000000)⟩, ⟨135, true, (150521/200000)⟩, ⟨134, true, (352563/500000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 26, 34, 35, 40, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 7, 20, 46, 47, 41, 21], ⟨468, true, (64583/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 39, 21, 46, 11, 14], ⟨17, true, (134539/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [11, 40, 22, 47, 29, 5], ⟨347, false, (152991/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 41, 23, 48, 27, 19], ⟨147, true, (158201/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 42, 24, 49, 27, 6], ⟨157, true, (35809/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 43, 25, 50, 27, 44, 11], ⟨579, true, (150243/1000000)⟩⟩, ⟨.polynomial 35, [10, 44], ⟨124, true, (141173/200000)⟩⟩, ⟨.polynomial 36, [11, 45], ⟨134, true, (141173/200000)⟩⟩]
def state26 : List Endpoint := [⟨134, true, (141173/200000)⟩, ⟨124, true, (141173/200000)⟩, ⟨579, true, (150243/1000000)⟩, ⟨157, true, (35809/200000)⟩, ⟨147, true, (158201/1000000)⟩, ⟨347, false, (152991/250000)⟩, ⟨17, true, (134539/1000000)⟩, ⟨468, true, (64583/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [15, 46], ⟨135, true, (11787/15625)⟩⟩, ⟨.polynomial 39, [27, 7, 5], ⟨14, true, (91157/200000)⟩⟩, ⟨.polynomial 40, [65, 8, 5], ⟨15, true, (50823/125000)⟩⟩, ⟨.polynomial 41, [66, 65, 5], ⟨59, true, (336243/1000000)⟩⟩, ⟨.polynomial 42, [10, 29, 50], ⟨16, true, (178801/500000)⟩⟩, ⟨.polynomial 43, [13, 63, 59], ⟨235, true, (366539/1000000)⟩⟩, ⟨.polynomial 45, [60, 58, 20], ⟨359, true, (173521/500000)⟩⟩, ⟨.polynomial 46, [19, 14, 50], ⟨478, true, (328181/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (328181/1000000)⟩, ⟨359, true, (173521/500000)⟩, ⟨235, true, (366539/1000000)⟩, ⟨16, true, (178801/500000)⟩, ⟨59, true, (336243/1000000)⟩, ⟨15, true, (50823/125000)⟩, ⟨14, true, (91157/200000)⟩, ⟨135, true, (11787/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [74, 7, 26, 2, 48], ⟨123, true, (124483/500000)⟩⟩, ⟨.polynomial 48, [3, 28, 0, 63, 43], ⟨236, true, (182539/1000000)⟩⟩, ⟨.polynomial 6, [66, 29, 10, 64, 44], ⟨346, true, (130079/1000000)⟩⟩, ⟨.polynomial 60, [34, 62, 9, 71, 48], ⟨45, true, (214583/1000000)⟩⟩, ⟨.polynomial 49, [30, 58, 7, 65, 29], ⟨17, true, (135313/1000000)⟩⟩, ⟨.polynomial 50, [4, 17, 14, 66, 48], ⟨127, true, (121443/1000000)⟩⟩, ⟨.polynomial 51, [13, 60, 67, 24, 31], ⟨157, true, (179359/1000000)⟩⟩, ⟨.polynomial 12, [34, 78, 61, 80, 68, 42, 54], ⟨367, true, (186247/1000000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (186247/1000000)⟩, ⟨157, true, (179359/1000000)⟩, ⟨127, true, (121443/1000000)⟩, ⟨17, true, (135313/1000000)⟩, ⟨45, true, (214583/1000000)⟩, ⟨346, true, (130079/1000000)⟩, ⟨236, true, (182539/1000000)⟩, ⟨123, true, (124483/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [39, 35, 75, 34, 80, 7, 51], ⟨26, true, (127581/500000)⟩⟩, ⟨.polynomial 52, [74, 35, 79, 8, 39, 70, 50], ⟨27, true, (145011/1000000)⟩⟩, ⟨.polynomial 53, [6, 37, 68, 36, 82, 17, 53], ⟨56, true, (54043/250000)⟩⟩, ⟨.polynomial 54, [7, 72, 35, 37, 82, 19, 53], ⟨47, true, (41611/250000)⟩⟩, ⟨.polynomial 55, [1, 73, 35, 38, 83, 39, 54], ⟨67, true, (133657/1000000)⟩⟩, ⟨.polynomial 56, [20, 85, 18, 10, 39, 71, 61], ⟨146, true, (183951/1000000)⟩⟩, ⟨.polynomial 61, [16, 66, 21, 79, 13, 24, 58], ⟨379, true, (34443/200000)⟩⟩, ⟨.polynomial 21, [6, 87, 82], ⟨24, true, (220581/500000)⟩⟩]
def state29 : List Endpoint := [⟨24, true, (220581/500000)⟩, ⟨379, true, (34443/200000)⟩, ⟨146, true, (183951/1000000)⟩, ⟨67, true, (133657/1000000)⟩, ⟨47, true, (41611/250000)⟩, ⟨56, true, (54043/250000)⟩, ⟨27, true, (145011/1000000)⟩, ⟨26, true, (127581/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨24, true, (220581/500000)⟩, ⟨379, true, (34443/200000)⟩, ⟨146, true, (183951/1000000)⟩, ⟨67, true, (133657/1000000)⟩, ⟨47, true, (41611/250000)⟩, ⟨56, true, (54043/250000)⟩, ⟨27, true, (145011/1000000)⟩, ⟨26, true, (127581/500000)⟩, ⟨367, true, (186247/1000000)⟩, ⟨157, true, (179359/1000000)⟩, ⟨127, true, (121443/1000000)⟩, ⟨17, true, (135313/1000000)⟩, ⟨45, true, (214583/1000000)⟩, ⟨346, true, (130079/1000000)⟩, ⟨236, true, (182539/1000000)⟩, ⟨123, true, (124483/500000)⟩, ⟨478, true, (328181/1000000)⟩, ⟨359, true, (173521/500000)⟩, ⟨59, true, (336243/1000000)⟩, ⟨135, true, (11787/15625)⟩, ⟨134, true, (141173/200000)⟩, ⟨347, false, (152991/250000)⟩, ⟨36, true, (165843/500000)⟩, ⟨267, true, (5599/31250)⟩, ⟨567, true, (77259/500000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 29, 33, 37, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [6, 54, 49], ⟨29, true, (331011/1000000)⟩⟩, ⟨.polynomial 24, [56, 12, 10], ⟨15, true, (50959/125000)⟩⟩, ⟨.polynomial 58, [13, 5, 40], ⟨16, true, (36197/100000)⟩⟩, ⟨.polynomial 25, [17, 53, 49], ⟨235, true, (368539/1000000)⟩⟩, ⟨.polynomial 26, [14, 27, 42], ⟨126, true, (393611/1000000)⟩⟩, ⟨.polynomial 59, [31, 50, 14], ⟨357, false, (37437/62500)⟩⟩, ⟨.polynomial 29, [52, 14, 30], ⟨357, true, (86753/200000)⟩⟩, ⟨.polynomial 31, [52, 15, 45], ⟨136, true, (372247/1000000)⟩⟩]
def state30 : List Endpoint := [⟨136, true, (372247/1000000)⟩, ⟨357, true, (86753/200000)⟩, ⟨357, false, (37437/62500)⟩, ⟨126, true, (393611/1000000)⟩, ⟨235, true, (368539/1000000)⟩, ⟨16, true, (36197/100000)⟩, ⟨15, true, (50959/125000)⟩, ⟨29, true, (331011/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [53, 9, 44], ⟨139, true, (71643/200000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (50959/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [44, 59, 64, 16, 22, 62, 50], ⟨457, true, (149531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [44, 24, 67, 33, 66, 4, 0], ⟨567, true, (155569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [45, 25, 68, 34, 30, 29, 52], ⟨569, true, (80777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [45, 59, 18, 35, 3, 39], ⟨136, false, (129667/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 23, 25, 69, 21, 64, 9], ⟨267, true, (91783/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 24, 26, 70, 71, 57, 17], ⟨467, true, (106429/1000000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (106429/1000000)⟩, ⟨267, true, (91783/500000)⟩, ⟨136, false, (129667/250000)⟩, ⟨569, true, (80777/500000)⟩, ⟨567, true, (155569/1000000)⟩, ⟨457, true, (149531/1000000)⟩, ⟨13, true, (50959/125000)⟩, ⟨139, true, (71643/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [43, 18, 8, 29, 43], ⟨346, false, (308663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [38, 1, 25, 30, 36, 60, 26], ⟨156, true, (25223/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 0, 10, 64, 75, 8], ⟨36, true, (333607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [45, 1, 11, 65, 15, 34], ⟨236, true, (92007/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 8, 28, 66, 67, 61, 36], ⟨468, true, (64757/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [15, 9, 29, 67, 12, 60, 57], ⟨169, true, (161881/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 60, 30, 67, 12, 19], ⟨17, true, (138001/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 61, 31, 68, 50, 6], ⟨347, false, (305029/500000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (305029/500000)⟩, ⟨17, true, (138001/1000000)⟩, ⟨169, true, (161881/1000000)⟩, ⟨468, true, (64757/500000)⟩, ⟨236, true, (92007/500000)⟩, ⟨36, true, (333607/1000000)⟩, ⟨156, true, (25223/100000)⟩, ⟨346, false, (308663/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 62, 32, 69, 44, 26], ⟨147, true, (39887/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 63, 33, 70, 44, 7], ⟨157, true, (22561/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 64, 34, 71, 43, 65, 13], ⟨579, true, (150843/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [13, 65, 35, 72, 18, 5], ⟨179, true, (11657/125000)⟩⟩, ⟨.polynomial 35, [12, 66], ⟨124, true, (706279/1000000)⟩⟩, ⟨.polynomial 36, [13, 67], ⟨134, true, (706279/1000000)⟩⟩, ⟨.polynomial 37, [18, 68], ⟨135, true, (755419/1000000)⟩⟩, ⟨.polynomial 39, [35, 8, 6], ⟨14, true, (463993/1000000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (463993/1000000)⟩, ⟨135, true, (755419/1000000)⟩, ⟨134, true, (706279/1000000)⟩, ⟨124, true, (706279/1000000)⟩, ⟨179, true, (11657/125000)⟩, ⟨579, true, (150843/1000000)⟩, ⟨157, true, (22561/125000)⟩, ⟨147, true, (39887/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [87, 9, 6], ⟨15, true, (411489/1000000)⟩⟩, ⟨.polynomial 41, [88, 87, 6], ⟨59, true, (336843/1000000)⟩⟩, ⟨.polynomial 42, [11, 37, 72], ⟨16, true, (182329/500000)⟩⟩, ⟨.polynomial 43, [15, 85, 81], ⟨235, true, (185007/500000)⟩⟩, ⟨.polynomial 45, [82, 80, 23], ⟨359, true, (173777/500000)⟩⟩, ⟨.polynomial 63, [82, 38, 9], ⟨139, true, (358471/1000000)⟩⟩, ⟨.polynomial 46, [22, 17, 73], ⟨478, true, (328943/1000000)⟩⟩, ⟨.polynomial 4, [97, 8, 29, 3, 71], ⟨123, true, (253741/1000000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (253741/1000000)⟩, ⟨478, true, (328943/1000000)⟩, ⟨139, true, (358471/1000000)⟩, ⟨359, true, (173777/500000)⟩, ⟨235, true, (185007/500000)⟩, ⟨16, true, (182329/500000)⟩, ⟨59, true, (336843/1000000)⟩, ⟨15, true, (411489/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨123, true, (253741/1000000)⟩, ⟨478, true, (328943/1000000)⟩, ⟨139, true, (358471/1000000)⟩, ⟨359, true, (173777/500000)⟩, ⟨235, true, (185007/500000)⟩, ⟨16, true, (182329/500000)⟩, ⟨59, true, (336843/1000000)⟩, ⟨15, true, (411489/1000000)⟩, ⟨14, true, (463993/1000000)⟩, ⟨135, true, (755419/1000000)⟩, ⟨134, true, (706279/1000000)⟩, ⟨124, true, (706279/1000000)⟩, ⟨579, true, (150843/1000000)⟩, ⟨147, true, (39887/250000)⟩, ⟨347, false, (305029/500000)⟩, ⟨169, true, (161881/1000000)⟩, ⟨36, true, (333607/1000000)⟩, ⟨156, true, (25223/100000)⟩, ⟨267, true, (91783/500000)⟩, ⟨136, false, (129667/250000)⟩, ⟨567, true, (155569/1000000)⟩, ⟨457, true, (149531/1000000)⟩, ⟨13, true, (50959/125000)⟩, ⟨136, true, (372247/1000000)⟩, ⟨29, true, (331011/1000000)⟩, ⟨24, true, (220581/500000)⟩, ⟨56, true, (54043/250000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 21, 22, 25, 26, 28, 29, 30, 32, 39, 40, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [4, 23, 0, 47, 28], ⟨236, true, (92577/500000)⟩⟩, ⟨.polynomial 6, [50, 24, 11, 48, 29], ⟨346, true, (130341/1000000)⟩⟩, ⟨.polynomial 60, [27, 46, 10, 55, 33], ⟨45, true, (43723/200000)⟩⟩, ⟨.polynomial 49, [25, 42, 8, 49, 22], ⟨17, true, (69241/500000)⟩⟩, ⟨.polynomial 50, [4, 17, 15, 50, 33], ⟨127, true, (122757/1000000)⟩⟩, ⟨.polynomial 51, [14, 44, 51, 22, 24], ⟨157, true, (45169/250000)⟩⟩, ⟨.polynomial 64, [52, 21, 8, 45, 25], ⟨179, true, (93301/1000000)⟩⟩, ⟨.polynomial 12, [30, 63, 46, 65, 53, 33, 40], ⟨367, true, (187151/1000000)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (187151/1000000)⟩, ⟨179, true, (93301/1000000)⟩, ⟨157, true, (45169/250000)⟩, ⟨127, true, (122757/1000000)⟩, ⟨17, true, (69241/500000)⟩, ⟨45, true, (43723/200000)⟩, ⟨346, true, (130341/1000000)⟩, ⟨236, true, (92577/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [33, 31, 60, 30, 65, 8, 37], ⟨26, true, (65251/250000)⟩⟩, ⟨.polynomial 52, [59, 31, 64, 9, 33, 55, 36], ⟨27, true, (29473/200000)⟩⟩, ⟨.polynomial 53, [7, 33, 53, 32, 67, 19, 39], ⟨56, true, (219163/1000000)⟩⟩, ⟨.polynomial 54, [8, 57, 32, 33, 67, 21, 39], ⟨47, true, (84337/500000)⟩⟩, ⟨.polynomial 55, [1, 58, 32, 34, 68, 35, 40], ⟨67, true, (67953/500000)⟩⟩, ⟨.polynomial 56, [22, 70, 20, 11, 35, 56, 47], ⟨146, true, (18569/100000)⟩⟩, ⟨.polynomial 61, [18, 7, 23, 64, 14, 26, 44], ⟨379, true, (1087/6250)⟩⟩, ⟨.polynomial 21, [6, 72, 67], ⟨24, true, (111751/250000)⟩⟩]
def state36 : List Endpoint := [⟨24, true, (111751/250000)⟩, ⟨379, true, (1087/6250)⟩, ⟨146, true, (18569/100000)⟩, ⟨67, true, (67953/500000)⟩, ⟨47, true, (84337/500000)⟩, ⟨56, true, (219163/1000000)⟩, ⟨27, true, (29473/200000)⟩, ⟨26, true, (65251/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [6, 71, 66], ⟨29, true, (66673/200000)⟩⟩, ⟨.polynomial 24, [73, 13, 11], ⟨15, true, (206079/500000)⟩⟩, ⟨.polynomial 58, [14, 5, 57], ⟨16, true, (91847/250000)⟩⟩, ⟨.polynomial 25, [18, 70, 66], ⟨235, true, (185577/500000)⟩⟩, ⟨.polynomial 26, [15, 38, 59], ⟨126, true, (399323/1000000)⟩⟩, ⟨.polynomial 59, [49, 67, 15], ⟨357, false, (23907/40000)⟩⟩, ⟨.polynomial 29, [69, 14, 42], ⟨357, true, (10893/25000)⟩⟩, ⟨.polynomial 31, [69, 15, 62], ⟨136, true, (373151/1000000)⟩⟩]
def state37 : List Endpoint := [⟨136, true, (373151/1000000)⟩, ⟨357, true, (10893/25000)⟩, ⟨357, false, (23907/40000)⟩, ⟨126, true, (399323/1000000)⟩, ⟨235, true, (185577/500000)⟩, ⟨16, true, (91847/250000)⟩, ⟨15, true, (206079/500000)⟩, ⟨29, true, (66673/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [70, 9, 17], ⟨139, true, (360221/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (206079/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [62, 76, 81, 16, 23, 79, 67], ⟨457, true, (2348/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 25, 84, 43, 83, 4, 0], ⟨567, true, (39059/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [63, 26, 85, 44, 34, 31, 69], ⟨569, true, (161789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [63, 76, 18, 45, 3, 57], ⟨136, false, (515199/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 24, 26, 86, 21, 81, 9], ⟨267, true, (23303/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 25, 27, 87, 88, 74, 17], ⟨467, true, (53343/500000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (53343/500000)⟩, ⟨267, true, (23303/125000)⟩, ⟨136, false, (515199/1000000)⟩, ⟨569, true, (161789/1000000)⟩, ⟨567, true, (39059/250000)⟩, ⟨457, true, (2348/15625)⟩, ⟨13, true, (206079/500000)⟩, ⟨139, true, (360221/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [61, 18, 8, 30, 61], ⟨346, false, (15301/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [47, 1, 25, 31, 42, 77, 27], ⟨156, true, (253341/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 0, 10, 81, 92, 8], ⟨36, true, (33479/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [63, 1, 11, 82, 15, 35], ⟨236, true, (93013/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 8, 28, 83, 84, 78, 37], ⟨468, true, (129713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [15, 9, 29, 84, 12, 77, 30], ⟨169, true, (1629/10000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 77, 30, 84, 12, 19], ⟨17, true, (70359/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 78, 31, 85, 68, 6], ⟨347, false, (121573/200000)⟩⟩]
def state39 : List Endpoint := [⟨347, false, (121573/200000)⟩, ⟨17, true, (70359/500000)⟩, ⟨169, true, (1629/10000)⟩, ⟨468, true, (129713/1000000)⟩, ⟨236, true, (93013/500000)⟩, ⟨36, true, (33479/100000)⟩, ⟨156, true, (253341/1000000)⟩, ⟨346, false, (15301/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨347, false, (121573/200000)⟩, ⟨17, true, (70359/500000)⟩, ⟨169, true, (1629/10000)⟩, ⟨468, true, (129713/1000000)⟩, ⟨236, true, (93013/500000)⟩, ⟨36, true, (33479/100000)⟩, ⟨156, true, (253341/1000000)⟩, ⟨467, true, (53343/500000)⟩, ⟨267, true, (23303/125000)⟩, ⟨136, false, (515199/1000000)⟩, ⟨569, true, (161789/1000000)⟩, ⟨567, true, (39059/250000)⟩, ⟨457, true, (2348/15625)⟩, ⟨13, true, (206079/500000)⟩, ⟨139, true, (360221/1000000)⟩, ⟨136, true, (373151/1000000)⟩, ⟨29, true, (66673/200000)⟩, ⟨24, true, (111751/250000)⟩, ⟨379, true, (1087/6250)⟩, ⟨146, true, (18569/100000)⟩, ⟨67, true, (67953/500000)⟩, ⟨47, true, (84337/500000)⟩, ⟨56, true, (219163/1000000)⟩, ⟨367, true, (187151/1000000)⟩, ⟨359, true, (173777/500000)⟩, ⟨135, true, (755419/1000000)⟩, ⟨134, true, (706279/1000000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 32, 43, 49, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 39, 23, 46, 26, 19], ⟨147, true, (161011/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 40, 24, 47, 26, 7], ⟨157, true, (91047/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 41, 25, 48, 26, 42, 12], ⟨579, true, (151367/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [12, 42, 26, 49, 17, 5], ⟨179, true, (9443/100000)⟩⟩, ⟨.polynomial 35, [11, 43], ⟨124, true, (88317/125000)⟩⟩, ⟨.polynomial 36, [12, 44], ⟨134, true, (88317/125000)⟩⟩, ⟨.polynomial 37, [17, 45], ⟨135, true, (378043/500000)⟩⟩, ⟨.polynomial 39, [28, 8, 6], ⟨14, true, (470403/1000000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (470403/1000000)⟩, ⟨135, true, (378043/500000)⟩, ⟨134, true, (88317/125000)⟩, ⟨124, true, (88317/125000)⟩, ⟨179, true, (9443/100000)⟩, ⟨579, true, (151367/1000000)⟩, ⟨157, true, (91047/500000)⟩, ⟨147, true, (161011/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [64, 9, 6], ⟨15, true, (103953/250000)⟩⟩, ⟨.polynomial 41, [65, 64, 6], ⟨59, true, (337367/1000000)⟩⟩, ⟨.polynomial 42, [11, 30, 49], ⟨16, true, (46203/125000)⟩⟩, ⟨.polynomial 43, [15, 62, 58], ⟨235, true, (186013/500000)⟩⟩, ⟨.polynomial 45, [59, 57, 22], ⟨359, true, (347789/1000000)⟩⟩, ⟨.polynomial 63, [59, 31, 9], ⟨139, true, (7227/20000)⟩⟩, ⟨.polynomial 46, [21, 17, 51], ⟨478, true, (329399/1000000)⟩⟩, ⟨.polynomial 4, [74, 8, 28, 3, 49], ⟨123, true, (256669/1000000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (256669/1000000)⟩, ⟨478, true, (329399/1000000)⟩, ⟨139, true, (7227/20000)⟩, ⟨359, true, (347789/1000000)⟩, ⟨235, true, (186013/500000)⟩, ⟨16, true, (46203/125000)⟩, ⟨59, true, (337367/1000000)⟩, ⟨15, true, (103953/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [4, 31, 0, 63, 44], ⟨236, true, (23339/125000)⟩⟩, ⟨.polynomial 6, [66, 32, 11, 64, 45], ⟨346, true, (65251/500000)⟩⟩, ⟨.polynomial 60, [35, 62, 10, 71, 49], ⟨45, true, (55399/250000)⟩⟩, ⟨.polynomial 49, [32, 58, 8, 65, 28], ⟨17, true, (141121/1000000)⟩⟩, ⟨.polynomial 50, [4, 19, 15, 66, 49], ⟨127, true, (123759/1000000)⟩⟩, ⟨.polynomial 51, [14, 60, 67, 27, 30], ⟨157, true, (91107/500000)⟩⟩, ⟨.polynomial 64, [68, 24, 8, 61, 31], ⟨179, true, (94633/1000000)⟩⟩, ⟨.polynomial 12, [38, 79, 62, 81, 69, 45, 56], ⟨367, true, (93863/500000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (93863/500000)⟩, ⟨179, true, (94633/1000000)⟩, ⟨157, true, (91107/500000)⟩, ⟨127, true, (123759/1000000)⟩, ⟨17, true, (141121/1000000)⟩, ⟨45, true, (55399/250000)⟩, ⟨346, true, (65251/500000)⟩, ⟨236, true, (23339/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 15, [41, 39, 76, 37, 81, 8, 53], ⟨26, true, (264783/1000000)⟩⟩, ⟨.polynomial 52, [75, 38, 80, 9, 41, 71, 52], ⟨27, true, (29763/200000)⟩⟩, ⟨.polynomial 53, [7, 41, 69, 39, 83, 19, 55], ⟨56, true, (13827/62500)⟩⟩, ⟨.polynomial 54, [8, 73, 39, 40, 83, 21, 55], ⟨47, true, (8507/50000)⟩⟩, ⟨.polynomial 55, [1, 74, 39, 41, 84, 43, 56], ⟨67, true, (6867/50000)⟩⟩, ⟨.polynomial 56, [22, 86, 20, 11, 42, 72, 63], ⟨146, true, (186963/1000000)⟩⟩, ⟨.polynomial 61, [18, 7, 23, 80, 14, 27, 60], ⟨379, true, (87763/500000)⟩⟩, ⟨.polynomial 21, [6, 88, 83], ⟨24, true, (450783/1000000)⟩⟩]
def state43 : List Endpoint := [⟨24, true, (450783/1000000)⟩, ⟨379, true, (87763/500000)⟩, ⟨146, true, (186963/1000000)⟩, ⟨67, true, (6867/50000)⟩, ⟨47, true, (8507/50000)⟩, ⟨56, true, (13827/62500)⟩, ⟨27, true, (29763/200000)⟩, ⟨26, true, (264783/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨24, true, (450783/1000000)⟩, ⟨379, true, (87763/500000)⟩, ⟨146, true, (186963/1000000)⟩, ⟨67, true, (6867/50000)⟩, ⟨47, true, (8507/50000)⟩, ⟨56, true, (13827/62500)⟩, ⟨27, true, (29763/200000)⟩, ⟨26, true, (264783/1000000)⟩, ⟨367, true, (93863/500000)⟩, ⟨179, true, (94633/1000000)⟩, ⟨157, true, (91107/500000)⟩, ⟨127, true, (123759/1000000)⟩, ⟨17, true, (141121/1000000)⟩, ⟨45, true, (55399/250000)⟩, ⟨346, true, (65251/500000)⟩, ⟨236, true, (23339/125000)⟩, ⟨123, true, (256669/1000000)⟩, ⟨478, true, (329399/1000000)⟩, ⟨359, true, (347789/1000000)⟩, ⟨59, true, (337367/1000000)⟩, ⟨135, true, (378043/500000)⟩, ⟨134, true, (88317/125000)⟩, ⟨347, false, (121573/200000)⟩, ⟨36, true, (33479/100000)⟩, ⟨267, true, (23303/125000)⟩, ⟨567, true, (39059/250000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 26, 32, 37, 40, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [6, 54, 49], ⟨29, true, (66963/200000)⟩⟩, ⟨.polynomial 24, [56, 13, 11], ⟨15, true, (83267/200000)⟩⟩, ⟨.polynomial 58, [14, 5, 40], ⟨16, true, (371461/1000000)⟩⟩, ⟨.polynomial 25, [18, 53, 49], ⟨235, true, (46589/125000)⟩⟩, ⟨.polynomial 26, [15, 28, 42], ⟨126, true, (403183/1000000)⟩⟩, ⟨.polynomial 59, [32, 50, 15], ⟨357, false, (596137/1000000)⟩⟩, ⟨.polynomial 29, [52, 14, 31], ⟨357, true, (218481/500000)⟩⟩, ⟨.polynomial 31, [52, 15, 45], ⟨136, true, (186863/500000)⟩⟩]
def state44 : List Endpoint := [⟨136, true, (186863/500000)⟩, ⟨357, true, (218481/500000)⟩, ⟨357, false, (596137/1000000)⟩, ⟨126, true, (403183/1000000)⟩, ⟨235, true, (46589/125000)⟩, ⟨16, true, (371461/1000000)⟩, ⟨15, true, (83267/200000)⟩, ⟨29, true, (66963/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [53, 9, 17], ⟨139, true, (363159/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (83267/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [45, 59, 64, 16, 23, 62, 50], ⟨457, true, (7541/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [45, 25, 67, 34, 66, 4, 0], ⟨567, true, (156691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [46, 26, 68, 35, 31, 30, 52], ⟨569, true, (3239/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [46, 59, 18, 36, 3, 40], ⟨136, false, (128171/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 24, 26, 69, 21, 64, 9], ⟨267, true, (188497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 25, 27, 70, 71, 57, 17], ⟨467, true, (53437/500000)⟩⟩]
def state45 : List Endpoint := [⟨467, true, (53437/500000)⟩, ⟨267, true, (188497/1000000)⟩, ⟨136, false, (128171/250000)⟩, ⟨569, true, (3239/20000)⟩, ⟨567, true, (156691/1000000)⟩, ⟨457, true, (7541/50000)⟩, ⟨13, true, (83267/200000)⟩, ⟨139, true, (363159/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [44, 18, 8, 30, 44], ⟨346, false, (76043/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [39, 1, 25, 31, 37, 60, 27], ⟨156, true, (254419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 0, 10, 64, 75, 8], ⟨36, true, (83921/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [46, 1, 11, 65, 15, 35], ⟨236, true, (46813/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 8, 28, 66, 67, 61, 37], ⟨468, true, (129879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [15, 9, 29, 67, 12, 60, 30], ⟨169, true, (20533/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 60, 30, 67, 12, 19], ⟨17, true, (17863/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 61, 31, 68, 51, 6], ⟨347, false, (606269/1000000)⟩⟩]
def state46 : List Endpoint := [⟨347, false, (606269/1000000)⟩, ⟨17, true, (17863/125000)⟩, ⟨169, true, (20533/125000)⟩, ⟨468, true, (129879/1000000)⟩, ⟨236, true, (46813/250000)⟩, ⟨36, true, (83921/250000)⟩, ⟨156, true, (254419/1000000)⟩, ⟨346, false, (76043/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 62, 32, 69, 45, 26], ⟨147, true, (162079/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 63, 33, 70, 45, 7], ⟨157, true, (183303/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 64, 34, 71, 44, 65, 13], ⟨579, true, (6069/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [13, 65, 35, 72, 18, 5], ⟨179, true, (95673/1000000)⟩⟩, ⟨.polynomial 35, [12, 66], ⟨124, true, (176681/250000)⟩⟩, ⟨.polynomial 36, [13, 67], ⟨134, true, (176681/250000)⟩⟩, ⟨.polynomial 37, [18, 68], ⟨135, true, (756541/1000000)⟩⟩, ⟨.polynomial 39, [35, 8, 6], ⟨14, true, (475123/1000000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (475123/1000000)⟩, ⟨135, true, (756541/1000000)⟩, ⟨134, true, (176681/250000)⟩, ⟨124, true, (176681/250000)⟩, ⟨179, true, (95673/1000000)⟩, ⟨579, true, (6069/40000)⟩, ⟨157, true, (183303/1000000)⟩, ⟨147, true, (162079/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [87, 9, 6], ⟨15, true, (419207/1000000)⟩⟩, ⟨.polynomial 41, [88, 87, 6], ⟨59, true, (13509/40000)⟩⟩, ⟨.polynomial 42, [11, 37, 72], ⟨16, true, (93311/250000)⟩⟩, ⟨.polynomial 43, [15, 85, 81], ⟨235, true, (93313/250000)⟩⟩, ⟨.polynomial 45, [82, 80, 23], ⟨359, true, (6959/20000)⟩⟩, ⟨.polynomial 63, [82, 38, 9], ⟨139, true, (364199/1000000)⟩⟩, ⟨.polynomial 46, [22, 17, 74], ⟨478, true, (329753/1000000)⟩⟩, ⟨.polynomial 4, [97, 8, 29, 3, 72], ⟨123, true, (259087/1000000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (259087/1000000)⟩, ⟨478, true, (329753/1000000)⟩, ⟨139, true, (364199/1000000)⟩, ⟨359, true, (6959/20000)⟩, ⟨235, true, (93313/250000)⟩, ⟨16, true, (93311/250000)⟩, ⟨59, true, (13509/40000)⟩, ⟨15, true, (419207/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨123, true, (259087/1000000)⟩, ⟨478, true, (329753/1000000)⟩, ⟨139, true, (364199/1000000)⟩, ⟨359, true, (6959/20000)⟩, ⟨235, true, (93313/250000)⟩, ⟨16, true, (93311/250000)⟩, ⟨59, true, (13509/40000)⟩, ⟨15, true, (419207/1000000)⟩, ⟨14, true, (475123/1000000)⟩, ⟨135, true, (756541/1000000)⟩, ⟨134, true, (176681/250000)⟩, ⟨124, true, (176681/250000)⟩, ⟨579, true, (6069/40000)⟩, ⟨147, true, (162079/1000000)⟩, ⟨347, false, (606269/1000000)⟩, ⟨169, true, (20533/125000)⟩, ⟨36, true, (83921/250000)⟩, ⟨156, true, (254419/1000000)⟩, ⟨267, true, (188497/1000000)⟩, ⟨136, false, (128171/250000)⟩, ⟨567, true, (156691/1000000)⟩, ⟨457, true, (7541/50000)⟩, ⟨13, true, (83267/200000)⟩, ⟨136, true, (186863/500000)⟩, ⟨29, true, (66963/200000)⟩, ⟨24, true, (450783/1000000)⟩, ⟨56, true, (13827/62500)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 21, 22, 25, 26, 28, 29, 30, 32, 39, 40, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [4, 23, 0, 47, 28], ⟨236, true, (187741/1000000)⟩⟩, ⟨.polynomial 6, [50, 24, 11, 48, 29], ⟨346, true, (130607/1000000)⟩⟩, ⟨.polynomial 60, [27, 46, 10, 55, 33], ⟨45, true, (223709/1000000)⟩⟩, ⟨.polynomial 49, [25, 42, 8, 49, 22], ⟨17, true, (35807/250000)⟩⟩, ⟨.polynomial 50, [4, 17, 15, 50, 33], ⟨127, true, (124549/1000000)⟩⟩, ⟨.polynomial 51, [14, 44, 51, 22, 24], ⟨157, true, (91693/500000)⟩⟩, ⟨.polynomial 64, [52, 21, 8, 45, 25], ⟨179, true, (47931/500000)⟩⟩, ⟨.polynomial 12, [30, 63, 46, 65, 53, 33, 40], ⟨367, true, (47029/250000)⟩⟩]
def state49 : List Endpoint := [⟨367, true, (47029/250000)⟩, ⟨179, true, (47931/500000)⟩, ⟨157, true, (91693/500000)⟩, ⟨127, true, (124549/1000000)⟩, ⟨17, true, (35807/250000)⟩, ⟨45, true, (223709/1000000)⟩, ⟨346, true, (130607/1000000)⟩, ⟨236, true, (187741/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 15, [33, 31, 60, 30, 65, 8, 37], ⟨26, true, (133711/500000)⟩⟩, ⟨.polynomial 52, [59, 31, 64, 9, 33, 55, 36], ⟨27, true, (15001/100000)⟩⟩, ⟨.polynomial 53, [7, 33, 53, 32, 67, 19, 39], ⟨56, true, (222791/1000000)⟩⟩, ⟨.polynomial 54, [8, 57, 32, 33, 67, 21, 39], ⟨47, true, (21421/125000)⟩⟩, ⟨.polynomial 55, [1, 58, 32, 34, 68, 35, 40], ⟨67, true, (69267/500000)⟩⟩, ⟨.polynomial 56, [22, 70, 20, 11, 35, 56, 47], ⟨146, true, (188017/1000000)⟩⟩, ⟨.polynomial 61, [18, 7, 23, 64, 14, 26, 44], ⟨379, true, (88417/500000)⟩⟩, ⟨.polynomial 21, [6, 72, 67], ⟨24, true, (226711/500000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (226711/500000)⟩, ⟨379, true, (88417/500000)⟩, ⟨146, true, (188017/1000000)⟩, ⟨67, true, (69267/500000)⟩, ⟨47, true, (21421/125000)⟩, ⟨56, true, (222791/1000000)⟩, ⟨27, true, (15001/100000)⟩, ⟨26, true, (133711/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [6, 71, 66], ⟨29, true, (33601/100000)⟩⟩, ⟨.polynomial 24, [73, 13, 11], ⟨15, true, (209807/500000)⟩⟩, ⟨.polynomial 58, [14, 5, 57], ⟨16, true, (187381/500000)⟩⟩, ⟨.polynomial 25, [18, 70, 66], ⟨235, true, (373741/1000000)⟩⟩, ⟨.polynomial 26, [15, 38, 59], ⟨126, true, (203023/500000)⟩⟩, ⟨.polynomial 59, [49, 67, 15], ⟨357, false, (118993/200000)⟩⟩, ⟨.polynomial 29, [69, 14, 42], ⟨357, true, (437807/1000000)⟩⟩, ⟨.polynomial 31, [69, 15, 62], ⟨136, true, (93529/250000)⟩⟩]
def state51 : List Endpoint := [⟨136, true, (93529/250000)⟩, ⟨357, true, (437807/1000000)⟩, ⟨357, false, (118993/200000)⟩, ⟨126, true, (203023/500000)⟩, ⟨235, true, (373741/1000000)⟩, ⟨16, true, (187381/500000)⟩, ⟨15, true, (209807/500000)⟩, ⟨29, true, (33601/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [70, 9, 17], ⟨139, true, (5714/15625)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (209807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [62, 76, 81, 16, 23, 79, 67], ⟨457, true, (18901/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 25, 84, 43, 83, 4, 0], ⟨567, true, (78507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [63, 26, 85, 44, 34, 31, 69], ⟨569, true, (81029/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [63, 76, 18, 45, 3, 57], ⟨136, false, (20431/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 24, 26, 86, 21, 81, 9], ⟨267, true, (23751/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 25, 27, 87, 88, 74, 17], ⟨467, true, (107029/1000000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (107029/1000000)⟩, ⟨267, true, (23751/125000)⟩, ⟨136, false, (20431/40000)⟩, ⟨569, true, (81029/500000)⟩, ⟨567, true, (78507/500000)⟩, ⟨457, true, (18901/125000)⟩, ⟨13, true, (209807/500000)⟩, ⟨139, true, (5714/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [61, 18, 8, 30, 61], ⟨346, false, (37841/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [47, 1, 25, 31, 42, 77, 27], ⟨156, true, (255233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 0, 10, 81, 92, 8], ⟨36, true, (168169/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [63, 1, 11, 82, 15, 35], ⟨236, true, (94059/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 8, 28, 83, 84, 78, 37], ⟨468, true, (130007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [15, 9, 29, 84, 12, 77, 30], ⟨169, true, (165413/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 77, 30, 84, 12, 19], ⟨17, true, (144637/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 78, 31, 85, 68, 6], ⟨347, false, (7563/12500)⟩⟩]
def state53 : List Endpoint := [⟨347, false, (7563/12500)⟩, ⟨17, true, (144637/1000000)⟩, ⟨169, true, (165413/1000000)⟩, ⟨468, true, (130007/1000000)⟩, ⟨236, true, (94059/500000)⟩, ⟨36, true, (168169/500000)⟩, ⟨156, true, (255233/1000000)⟩, ⟨346, false, (37841/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨347, false, (7563/12500)⟩, ⟨17, true, (144637/1000000)⟩, ⟨169, true, (165413/1000000)⟩, ⟨468, true, (130007/1000000)⟩, ⟨236, true, (94059/500000)⟩, ⟨36, true, (168169/500000)⟩, ⟨156, true, (255233/1000000)⟩, ⟨467, true, (107029/1000000)⟩, ⟨267, true, (23751/125000)⟩, ⟨136, false, (20431/40000)⟩, ⟨569, true, (81029/500000)⟩, ⟨567, true, (78507/500000)⟩, ⟨457, true, (18901/125000)⟩, ⟨13, true, (209807/500000)⟩, ⟨139, true, (5714/15625)⟩, ⟨136, true, (93529/250000)⟩, ⟨29, true, (33601/100000)⟩, ⟨24, true, (226711/500000)⟩, ⟨379, true, (88417/500000)⟩, ⟨146, true, (188017/1000000)⟩, ⟨67, true, (69267/500000)⟩, ⟨47, true, (21421/125000)⟩, ⟨56, true, (222791/1000000)⟩, ⟨367, true, (47029/250000)⟩, ⟨359, true, (6959/20000)⟩, ⟨135, true, (756541/1000000)⟩, ⟨134, true, (176681/250000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨125, false, (822513522207/1000000000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨234, false, (566214983229/1000000000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 32, 43, 49, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 39, 23, 46, 26, 19], ⟨147, true, (162911/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 40, 24, 47, 26, 7], ⟨157, true, (9211/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 41, 25, 48, 26, 42, 12], ⟨579, true, (75997/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [12, 42, 26, 49, 17, 5], ⟨179, true, (48351/500000)⟩⟩, ⟨.polynomial 35, [11, 43], ⟨124, true, (706879/1000000)⟩⟩, ⟨.polynomial 36, [12, 44], ⟨134, true, (706879/1000000)⟩⟩, ⟨.polynomial 37, [17, 45], ⟨135, true, (11826/15625)⟩⟩, ⟨.polynomial 39, [28, 8, 6], ⟨14, true, (119729/250000)⟩⟩]
def state54 : List Endpoint := [⟨14, true, (119729/250000)⟩, ⟨135, true, (11826/15625)⟩, ⟨134, true, (706879/1000000)⟩, ⟨124, true, (706879/1000000)⟩, ⟨179, true, (48351/500000)⟩, ⟨579, true, (75997/500000)⟩, ⟨157, true, (9211/50000)⟩, ⟨147, true, (162911/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [64, 9, 6], ⟨15, true, (421857/1000000)⟩⟩, ⟨.polynomial 41, [65, 64, 6], ⟨59, true, (168997/500000)⟩⟩, ⟨.polynomial 42, [11, 30, 49], ⟨16, true, (376171/1000000)⟩⟩, ⟨.polynomial 43, [15, 62, 58], ⟨235, true, (187059/500000)⟩⟩, ⟨.polynomial 45, [59, 57, 22], ⟨359, true, (174029/500000)⟩⟩, ⟨.polynomial 63, [59, 31, 9], ⟨139, true, (45817/125000)⟩⟩, ⟨.polynomial 46, [21, 17, 51], ⟨478, true, (82509/250000)⟩⟩, ⟨.polynomial 4, [74, 8, 28, 3, 49], ⟨123, true, (260943/1000000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (260943/1000000)⟩, ⟨478, true, (82509/250000)⟩, ⟨139, true, (45817/125000)⟩, ⟨359, true, (174029/500000)⟩, ⟨235, true, (187059/500000)⟩, ⟨16, true, (376171/1000000)⟩, ⟨59, true, (168997/500000)⟩, ⟨15, true, (421857/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [0, 64, 70, 10, 48], ⟨138, true, (158963/1000000)⟩⟩, ⟨.polynomial 48, [5, 32, 1, 64, 45], ⟨236, true, (94239/500000)⟩⟩, ⟨.polynomial 6, [67, 33, 12, 65, 46], ⟨346, true, (130681/1000000)⟩⟩, ⟨.polynomial 60, [36, 63, 11, 72, 50], ⟨45, true, (45069/200000)⟩⟩, ⟨.polynomial 49, [33, 59, 9, 66, 29], ⟨17, true, (144893/1000000)⟩⟩, ⟨.polynomial 50, [5, 20, 16, 67, 50], ⟨127, true, (31291/250000)⟩⟩, ⟨.polynomial 51, [15, 61, 68, 28, 31], ⟨157, true, (92139/500000)⟩⟩, ⟨.polynomial 64, [69, 25, 9, 62, 32], ⟨179, true, (19371/200000)⟩⟩]
def state56 : List Endpoint := [⟨179, true, (19371/200000)⟩, ⟨157, true, (92139/500000)⟩, ⟨127, true, (31291/250000)⟩, ⟨17, true, (144893/1000000)⟩, ⟨45, true, (45069/200000)⟩, ⟨346, true, (130681/1000000)⟩, ⟨236, true, (94239/500000)⟩, ⟨138, true, (158963/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 12, [39, 80, 63, 82, 70, 46, 57], ⟨367, true, (47101/250000)⟩⟩, ⟨.polynomial 15, [42, 40, 77, 38, 82, 9, 54], ⟨26, true, (269319/1000000)⟩⟩, ⟨.polynomial 52, [76, 39, 81, 10, 42, 72, 53], ⟨27, true, (3019/20000)⟩⟩, ⟨.polynomial 53, [7, 42, 70, 40, 84, 20, 56], ⟨56, true, (223987/1000000)⟩⟩, ⟨.polynomial 54, [8, 74, 40, 41, 84, 22, 56], ⟨47, true, (172313/1000000)⟩⟩, ⟨.polynomial 55, [1, 75, 40, 42, 85, 44, 57], ⟨67, true, (17431/125000)⟩⟩, ⟨.polynomial 56, [23, 87, 21, 11, 43, 73, 64], ⟨146, true, (94417/500000)⟩⟩, ⟨.polynomial 61, [19, 7, 24, 81, 15, 28, 61], ⟨379, true, (177851/1000000)⟩⟩]
def state57 : List Endpoint := [⟨379, true, (177851/1000000)⟩, ⟨146, true, (94417/500000)⟩, ⟨67, true, (17431/125000)⟩, ⟨47, true, (172313/1000000)⟩, ⟨56, true, (223987/1000000)⟩, ⟨27, true, (3019/20000)⟩, ⟨26, true, (269319/1000000)⟩, ⟨367, true, (47101/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨379, true, (177851/1000000)⟩, ⟨146, true, (94417/500000)⟩, ⟨67, true, (17431/125000)⟩, ⟨47, true, (172313/1000000)⟩, ⟨56, true, (223987/1000000)⟩, ⟨27, true, (3019/20000)⟩, ⟨26, true, (269319/1000000)⟩, ⟨367, true, (47101/250000)⟩, ⟨179, true, (19371/200000)⟩, ⟨157, true, (92139/500000)⟩, ⟨127, true, (31291/250000)⟩, ⟨17, true, (144893/1000000)⟩, ⟨45, true, (45069/200000)⟩, ⟨346, true, (130681/1000000)⟩, ⟨236, true, (94239/500000)⟩, ⟨138, true, (158963/1000000)⟩, ⟨123, true, (260943/1000000)⟩, ⟨478, true, (82509/250000)⟩, ⟨359, true, (174029/500000)⟩, ⟨59, true, (168997/500000)⟩, ⟨135, true, (11826/15625)⟩, ⟨134, true, (706879/1000000)⟩, ⟨347, false, (7563/12500)⟩, ⟨36, true, (168169/500000)⟩, ⟨267, true, (23751/125000)⟩, ⟨567, true, (78507/500000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨34, false, (806168367273/1000000000000)⟩, ⟨29, false, (506008578681/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 26, 32, 37, 40, 43, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 21, [6, 53, 48], ⟨24, true, (455319/1000000)⟩⟩, ⟨.polynomial 57, [6, 52, 47], ⟨29, true, (6739/20000)⟩⟩, ⟨.polynomial 24, [54, 13, 11], ⟨15, true, (422171/1000000)⟩⟩, ⟨.polynomial 58, [14, 5, 39], ⟨16, true, (377341/1000000)⟩⟩, ⟨.polynomial 25, [18, 51, 47], ⟨235, true, (187239/500000)⟩⟩, ⟨.polynomial 26, [15, 29, 41], ⟨126, true, (102043/250000)⟩⟩, ⟨.polynomial 59, [33, 48, 15], ⟨357, false, (594073/1000000)⟩⟩, ⟨.polynomial 29, [50, 14, 32], ⟨357, true, (219209/500000)⟩⟩]
def state58 : List Endpoint := [⟨357, true, (219209/500000)⟩, ⟨357, false, (594073/1000000)⟩, ⟨126, true, (102043/250000)⟩, ⟨235, true, (187239/500000)⟩, ⟨16, true, (377341/1000000)⟩, ⟨15, true, (422171/1000000)⟩, ⟨29, true, (6739/20000)⟩, ⟨24, true, (455319/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 31, [50, 15, 44], ⟨136, true, (93601/250000)⟩⟩, ⟨.polynomial 62, [51, 9, 17], ⟨139, true, (183853/500000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (422171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [44, 57, 62, 16, 23, 60, 49], ⟨457, true, (151509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [44, 25, 65, 35, 64, 4, 0], ⟨567, true, (157257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [45, 26, 66, 36, 32, 31, 51], ⟨569, true, (162137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [45, 57, 18, 37, 3, 41], ⟨136, false, (254653/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 24, 26, 67, 68, 55, 16], ⟨467, true, (2143/20000)⟩⟩]
def state59 : List Endpoint := [⟨467, true, (2143/20000)⟩, ⟨136, false, (254653/500000)⟩, ⟨569, true, (162137/1000000)⟩, ⟨567, true, (157257/1000000)⟩, ⟨457, true, (151509/1000000)⟩, ⟨13, true, (422171/1000000)⟩, ⟨139, true, (183853/500000)⟩, ⟨136, true, (93601/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 17, 10, 64, 66, 60, 31], ⟨368, true, (100093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [39, 1, 24, 30, 37, 58, 26], ⟨156, true, (255857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 0, 9, 61, 72, 7], ⟨36, true, (84209/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [46, 1, 10, 62, 14, 35], ⟨236, true, (188757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [47, 2, 11, 63, 65, 41], ⟨346, true, (130723/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 8, 28, 64, 65, 60, 38], ⟨468, true, (130107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [15, 9, 29, 65, 12, 59, 30], ⟨169, true, (2079/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 59, 30, 65, 12, 19], ⟨17, true, (18249/125000)⟩⟩]
def state60 : List Endpoint := [⟨17, true, (18249/125000)⟩, ⟨169, true, (2079/12500)⟩, ⟨468, true, (130107/1000000)⟩, ⟨346, true, (130723/1000000)⟩, ⟨236, true, (188757/1000000)⟩, ⟨36, true, (84209/250000)⟩, ⟨156, true, (255857/1000000)⟩, ⟨368, true, (100093/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 60, 31, 66, 45, 25], ⟨147, true, (81779/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 61, 32, 67, 45, 7], ⟨157, true, (46231/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 62, 33, 68, 44, 63, 12], ⟨579, true, (76099/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [12, 63, 34, 69, 17, 4], ⟨179, true, (97513/1000000)⟩⟩, ⟨.polynomial 35, [12, 64], ⟨124, true, (707/1000)⟩⟩, ⟨.polynomial 36, [13, 65], ⟨134, true, (707/1000)⟩⟩, ⟨.polynomial 37, [17, 66], ⟨135, true, (757107/1000000)⟩⟩, ⟨.polynomial 66, [12, 84, 10], ⟨34, true, (560559/1000000)⟩⟩]
def state61 : List Endpoint := [⟨34, true, (560559/1000000)⟩, ⟨135, true, (757107/1000000)⟩, ⟨134, true, (707/1000)⟩, ⟨124, true, (707/1000)⟩, ⟨179, true, (97513/1000000)⟩, ⟨579, true, (76099/500000)⟩, ⟨157, true, (46231/250000)⟩, ⟨147, true, (81779/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨34, true, (560559/1000000)⟩, ⟨135, true, (757107/1000000)⟩, ⟨134, true, (707/1000)⟩, ⟨124, true, (707/1000)⟩, ⟨179, true, (97513/1000000)⟩, ⟨579, true, (76099/500000)⟩, ⟨157, true, (46231/250000)⟩, ⟨147, true, (81779/500000)⟩, ⟨17, true, (18249/125000)⟩, ⟨169, true, (2079/12500)⟩, ⟨468, true, (130107/1000000)⟩, ⟨236, true, (188757/1000000)⟩, ⟨36, true, (84209/250000)⟩, ⟨156, true, (255857/1000000)⟩, ⟨368, true, (100093/1000000)⟩, ⟨467, true, (2143/20000)⟩, ⟨136, false, (254653/500000)⟩, ⟨567, true, (157257/1000000)⟩, ⟨13, true, (422171/1000000)⟩, ⟨136, true, (93601/250000)⟩, ⟨29, true, (6739/20000)⟩, ⟨24, true, (455319/1000000)⟩, ⟨379, true, (177851/1000000)⟩, ⟨67, true, (17431/125000)⟩, ⟨47, true, (172313/1000000)⟩, ⟨56, true, (223987/1000000)⟩, ⟨139, false, (156575798651/250000000000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (864861/1000000)⟩, ⟨124, false, (864861/1000000)⟩, ⟨15, false, (62983864333/100000000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (135139/1000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (339527/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 23, 30, 31, 32, 34, 35, 36, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 39, [24, 8, 7], ⟨14, true, (481863/1000000)⟩⟩, ⟨.polynomial 40, [48, 9, 7], ⟨15, true, (105979/250000)⟩⟩, ⟨.polynomial 41, [49, 48, 7], ⟨59, true, (169099/500000)⟩⟩, ⟨.polynomial 42, [11, 26, 37], ⟨16, true, (9461/25000)⟩⟩, ⟨.polynomial 43, [15, 47, 43], ⟨235, true, (374757/1000000)⟩⟩, ⟨.polynomial 63, [43, 27, 9], ⟨139, true, (92091/250000)⟩⟩, ⟨.polynomial 46, [21, 16, 38], ⟨478, true, (330257/1000000)⟩⟩, ⟨.polynomial 4, [57, 8, 25, 2, 38], ⟨123, true, (262377/1000000)⟩⟩]
def state62 : List Endpoint := [⟨123, true, (262377/1000000)⟩, ⟨478, true, (330257/1000000)⟩, ⟨139, true, (92091/250000)⟩, ⟨235, true, (374757/1000000)⟩, ⟨16, true, (9461/25000)⟩, ⟨59, true, (169099/500000)⟩, ⟨15, true, (105979/250000)⟩, ⟨14, true, (481863/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 48, [3, 27, 0, 47, 35], ⟨236, true, (18903/100000)⟩⟩, ⟨.polynomial 6, [50, 28, 11, 48, 36], ⟨346, true, (8171/62500)⟩⟩, ⟨.polynomial 60, [31, 47, 9, 54, 39], ⟨45, true, (7081/31250)⟩⟩, ⟨.polynomial 49, [29, 45, 7, 49, 27], ⟨17, true, (9137/62500)⟩⟩, ⟨.polynomial 50, [4, 19, 15, 50, 40], ⟨127, true, (31411/250000)⟩⟩, ⟨.polynomial 51, [14, 47, 51, 26, 29], ⟨157, true, (23121/125000)⟩⟩, ⟨.polynomial 64, [52, 23, 8, 48, 30], ⟨179, true, (48817/500000)⟩⟩, ⟨.polynomial 12, [34, 62, 49, 64, 53, 40, 45], ⟨367, true, (188623/1000000)⟩⟩]
def state63 : List Endpoint := [⟨367, true, (188623/1000000)⟩, ⟨179, true, (48817/500000)⟩, ⟨157, true, (23121/125000)⟩, ⟨127, true, (31411/250000)⟩, ⟨17, true, (9137/62500)⟩, ⟨45, true, (7081/31250)⟩, ⟨346, true, (8171/62500)⟩, ⟨236, true, (18903/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 52, [58, 34, 62, 8, 36, 54, 42], ⟨27, true, (75841/500000)⟩⟩, ⟨.polynomial 53, [6, 36, 53, 35, 65, 18, 45], ⟨56, true, (112451/500000)⟩⟩, ⟨.polynomial 55, [0, 56, 35, 36, 65, 37, 45], ⟨67, true, (28031/200000)⟩⟩, ⟨.polynomial 56, [20, 67, 17, 9, 37, 55, 50], ⟨146, true, (47367/250000)⟩⟩, ⟨.polynomial 67, [20, 53, 19, 34, 38, 30, 48], ⟨68, true, (35911/200000)⟩⟩, ⟨.polynomial 57, [4, 67, 63], ⟨29, true, (168841/500000)⟩⟩, ⟨.polynomial 68, [70, 1, 32], ⟨48, true, (201331/500000)⟩⟩, ⟨.polynomial 24, [70, 11, 9], ⟨15, true, (2651/6250)⟩⟩]
def state64 : List Endpoint := [⟨15, true, (2651/6250)⟩, ⟨48, true, (201331/500000)⟩, ⟨29, true, (168841/500000)⟩, ⟨68, true, (35911/200000)⟩, ⟨146, true, (47367/250000)⟩, ⟨67, true, (28031/200000)⟩, ⟨56, true, (112451/500000)⟩, ⟨27, true, (75841/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨15, true, (2651/6250)⟩, ⟨48, true, (201331/500000)⟩, ⟨29, true, (168841/500000)⟩, ⟨146, true, (47367/250000)⟩, ⟨67, true, (28031/200000)⟩, ⟨56, true, (112451/500000)⟩, ⟨367, true, (188623/1000000)⟩, ⟨179, true, (48817/500000)⟩, ⟨127, true, (31411/250000)⟩, ⟨17, true, (9137/62500)⟩, ⟨236, true, (18903/100000)⟩, ⟨478, true, (330257/1000000)⟩, ⟨59, true, (169099/500000)⟩, ⟨135, true, (757107/1000000)⟩, ⟨134, true, (707/1000)⟩, ⟨468, true, (130107/1000000)⟩, ⟨36, true, (84209/250000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨35, false, (871351/1000000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 15, 17, 21, 25, 26, 34, 36, 51, 55, 57, 58, 59, 62, 63, 64, 66, 67, 69, 71, 72, 74] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 58, [9, 4, 20], ⟨16, true, (379347/1000000)⟩⟩, ⟨.polynomial 25, [11, 27, 24], ⟨235, true, (37503/100000)⟩⟩, ⟨.polynomial 69, [10, 27, 9], ⟨129, true, (158139/500000)⟩⟩, ⟨.polynomial 31, [25, 9, 23], ⟨136, true, (374623/1000000)⟩⟩, ⟨.polynomial 70, [7, 19, 23], ⟨148, true, (16503/40000)⟩⟩, ⟨.polynomial 34, [5], ⟨13, true, (2651/6250)⟩⟩, ⟨.polynomial 71, [20], ⟨145, false, (293/1000)⟩⟩, ⟨.polynomial 72, [20], ⟨345, false, (242893/1000000)⟩⟩]
def state65 : List Endpoint := [⟨345, false, (242893/1000000)⟩, ⟨145, false, (293/1000)⟩, ⟨13, true, (2651/6250)⟩, ⟨148, true, (16503/40000)⟩, ⟨136, true, (374623/1000000)⟩, ⟨129, true, (158139/500000)⟩, ⟨235, true, (37503/100000)⟩, ⟨16, true, (379347/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [26, 31, 13, 24, 2, 25], ⟨136, false, (508179/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [0, 29, 15, 31, 3, 8], ⟨17, true, (73523/500000)⟩⟩]
def state66 : List Endpoint := [⟨17, true, (73523/500000)⟩, ⟨136, false, (508179/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-168841/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-2651/6250),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-201331/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-169099/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-37503/100000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-158139/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((-757107/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor10 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-707/1000),[])]
def factor11 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-16503/40000),[])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-707/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-379347/1000000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-374623/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-73523/500000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-330257/1000000),[])]
def factor31 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-757107/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (168841/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((168841/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (2651/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((2651/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (201331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((201331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (169099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((169099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (37503/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((37503/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (158139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((158139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨345, false, (242893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((242893/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (707/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((707/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (16503/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((16503/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (293/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((293/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (379347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((379347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (374623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((374623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (73523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((73523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨478, true, (330257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((330257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (757107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((757107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((19057/125000),(368517/1000000)), ((51629/200000),(123331/250000)), ((694667/1000000),(868053/1000000)), ((160181/250000),(428607/500000)), ((694667/1000000),(868053/1000000)), ((160181/250000),(428607/500000)), ((140451/250000),(387643/500000)), ((87593/200000),(131051/200000)), ((3256/15625),(389407/1000000)), ((462319/1000000),(85477/125000)), ((428137/500000),1), ((19057/125000),(22069/50000)), ((216731/1000000),(469709/1000000)), ((837023/1000000),1)]

def box0 : Box := [((35513/250000),(378077/1000000)), ((237877/1000000),(496321/1000000)), ((339527/500000),(871351/1000000)), ((629561/1000000),(864861/1000000)), ((339527/500000),(871351/1000000)), ((629561/1000000),(864861/1000000)), ((513767/1000000),(155723/200000)), ((404961/1000000),(134329/200000)), ((36391/200000),(202539/500000)), ((213417/500000),(10953/15625)), ((418991/500000),1), ((146809/1000000),(462199/1000000)), ((210339/1000000),(477157/1000000)), ((101653/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(35513/250000)⟩, ⟨1,1,true,(237877/1000000)⟩, ⟨2,0,false,(378077/1000000)⟩, ⟨3,11,false,(462199/1000000)⟩, ⟨4,12,false,(477157/1000000)⟩, ⟨5,11,true,(146809/1000000)⟩, ⟨6,1,false,(496321/1000000)⟩, ⟨7,12,true,(210339/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmppmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((35513/250000),(378077/1000000)), ((237877/1000000),(496321/1000000)), ((339527/500000),(870483/1000000)), ((636207/1000000),(864861/1000000)), ((138079/200000),(871351/1000000)), ((629561/1000000),(859307/1000000)), ((513767/1000000),(155723/200000)), ((404961/1000000),(134329/200000)), ((36391/200000),(202539/500000)), ((213417/500000),(10953/15625)), ((168213/200000),1), ((146809/1000000),(226143/500000)), ((210339/1000000),(477157/1000000)), ((825713/1000000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(870483/1000000)⟩, ⟨8,10,true,(168213/200000)⟩, ⟨9,4,true,(138079/200000)⟩, ⟨10,3,true,(632389/1000000)⟩, ⟨11,11,false,(226143/500000)⟩, ⟨12,3,true,(636207/1000000)⟩, ⟨13,5,false,(859307/1000000)⟩, ⟨13,13,true,(825713/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((35513/250000),(3721/10000)), ((237877/1000000),(496321/1000000)), ((339527/500000),(870483/1000000)), ((636207/1000000),(864861/1000000)), ((138079/200000),(871351/1000000)), ((629561/1000000),(859307/1000000)), ((107373/200000),(155723/200000)), ((212847/500000),(165693/250000)), ((51253/250000),(202539/500000)), ((450641/1000000),(690453/1000000)), ((168213/200000),1), ((146809/1000000),(226143/500000)), ((210339/1000000),(477157/1000000)), ((825713/1000000),1)]
def cutGroup2 : List Cut := [⟨14,0,false,(3721/10000)⟩, ⟨14,6,true,(528887/1000000)⟩, ⟨15,6,true,(107373/200000)⟩, ⟨15,7,true,(212847/500000)⟩, ⟨16,8,true,(51253/250000)⟩, ⟨17,9,false,(690453/1000000)⟩, ⟨18,9,true,(450641/1000000)⟩, ⟨19,7,false,(165693/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((14701/100000),(3721/10000)), ((237877/1000000),(496321/1000000)), ((138079/200000),(870483/1000000)), ((636207/1000000),(859307/1000000)), ((138079/200000),(870483/1000000)), ((636207/1000000),(859307/1000000)), ((107373/200000),(778059/1000000)), ((212847/500000),(165693/250000)), ((51253/250000),(78937/200000)), ((450641/1000000),(690453/1000000)), ((168213/200000),1), ((14701/100000),(226143/500000)), ((210339/1000000),(477157/1000000)), ((825713/1000000),1)]
def cutGroup3 : List Cut := [⟨20,8,false,(78937/200000)⟩, ⟨21,6,false,(778059/1000000)⟩, ⟨22,3,false,(859307/1000000)⟩, ⟨22,5,true,(636207/1000000)⟩, ⟨23,2,true,(138079/200000)⟩, ⟨23,4,false,(870483/1000000)⟩, ⟨24,0,true,(14701/100000)⟩, ⟨25,11,true,(14701/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((73627/500000),(92761/250000)), ((255027/1000000),(496321/1000000)), ((138079/200000),(869437/1000000)), ((636207/1000000),(858899/1000000)), ((138079/200000),(869437/1000000)), ((636207/1000000),(858899/1000000)), ((107373/200000),(778059/1000000)), ((212847/500000),(165693/250000)), ((51253/250000),(78937/200000)), ((450641/1000000),(690453/1000000)), ((168213/200000),1), ((14701/100000),(226143/500000)), ((210339/1000000),(472839/1000000)), ((825713/1000000),1)]
def cutGroup4 : List Cut := [⟨26,2,false,(869437/1000000)⟩, ⟨27,4,false,(869437/1000000)⟩, ⟨28,3,false,(858899/1000000)⟩, ⟨29,5,false,(858899/1000000)⟩, ⟨0,0,true,(73627/500000)⟩, ⟨1,1,true,(255027/1000000)⟩, ⟨2,0,false,(92761/250000)⟩, ⟨4,12,false,(472839/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((73627/500000),(92761/250000)), ((255027/1000000),(494407/1000000)), ((138079/200000),(434279/500000)), ((638881/1000000),(858899/1000000)), ((693377/1000000),(869437/1000000)), ((636207/1000000),(858899/1000000)), ((107373/200000),(778059/1000000)), ((212847/500000),(165693/250000)), ((51253/250000),(78937/200000)), ((450641/1000000),(690453/1000000)), ((426617/500000),1), ((37841/250000),(111581/250000)), ((214421/1000000),(472839/1000000)), ((825713/1000000),1)]
def cutGroup5 : List Cut := [⟨5,11,true,(37841/250000)⟩, ⟨6,1,false,(494407/1000000)⟩, ⟨7,12,true,(214421/1000000)⟩, ⟨8,2,false,(434279/500000)⟩, ⟨8,10,true,(426617/500000)⟩, ⟨9,4,true,(693377/1000000)⟩, ⟨10,3,true,(638881/1000000)⟩, ⟨11,11,false,(111581/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((73627/500000),(11577/31250)), ((255027/1000000),(494407/1000000)), ((138079/200000),(434279/500000)), ((639827/1000000),(858899/1000000)), ((693377/1000000),(869437/1000000)), ((636207/1000000),(858019/1000000)), ((552571/1000000),(778059/1000000)), ((54209/125000),(165693/250000)), ((51721/250000),(78937/200000)), ((450641/1000000),(690453/1000000)), ((426617/500000),1), ((37841/250000),(110869/250000)), ((214421/1000000),(472839/1000000)), ((832891/1000000),1)]
def cutGroup6 : List Cut := [⟨12,3,true,(639827/1000000)⟩, ⟨13,5,false,(858019/1000000)⟩, ⟨13,13,true,(832891/1000000)⟩, ⟨14,0,false,(11577/31250)⟩, ⟨15,6,true,(552571/1000000)⟩, ⟨15,7,true,(54209/125000)⟩, ⟨30,11,false,(110869/250000)⟩, ⟨16,8,true,(51721/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((73627/500000),(11577/31250)), ((255027/1000000),(494407/1000000)), ((693377/1000000),(434279/500000)), ((639827/1000000),(858019/1000000)), ((693377/1000000),(869437/1000000)), ((639827/1000000),(858019/1000000)), ((552571/1000000),(97017/125000)), ((54209/125000),(82187/125000)), ((51721/250000),(97887/250000)), ((114283/250000),(42911/62500)), ((426617/500000),1), ((37841/250000),(110869/250000)), ((214421/1000000),(472839/1000000)), ((832891/1000000),1)]
def cutGroup7 : List Cut := [⟨17,9,false,(42911/62500)⟩, ⟨18,9,true,(114283/250000)⟩, ⟨19,7,false,(82187/125000)⟩, ⟨20,8,false,(97887/250000)⟩, ⟨21,6,false,(97017/125000)⟩, ⟨22,3,false,(858019/1000000)⟩, ⟨22,5,true,(639827/1000000)⟩, ⟨23,2,true,(693377/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((9477/62500),(11577/31250)), ((255027/1000000),(494407/1000000)), ((693377/1000000),(434177/500000)), ((639827/1000000),(107223/125000)), ((693377/1000000),(434177/500000)), ((639827/1000000),(107223/125000)), ((552571/1000000),(97017/125000)), ((54209/125000),(82187/125000)), ((51721/250000),(97887/250000)), ((114283/250000),(42911/62500)), ((426617/500000),1), ((151581/1000000),(110869/250000)), ((214421/1000000),(472839/1000000)), ((832891/1000000),1)]
def cutGroup8 : List Cut := [⟨23,4,false,(434279/500000)⟩, ⟨24,0,true,(151581/1000000)⟩, ⟨25,11,true,(151581/1000000)⟩, ⟨26,2,false,(434177/500000)⟩, ⟨27,4,false,(434177/500000)⟩, ⟨28,3,false,(107223/125000)⟩, ⟨29,5,false,(107223/125000)⟩, ⟨0,0,true,(9477/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((9477/62500),(9233/25000)), ((51629/200000),(123331/250000)), ((693377/1000000),(217039/250000)), ((639827/1000000),(107223/125000)), ((693377/1000000),(434177/500000)), ((20003/31250),(107223/125000)), ((552571/1000000),(97017/125000)), ((54209/125000),(82187/125000)), ((51721/250000),(97887/250000)), ((114283/250000),(42911/62500)), ((426617/500000),1), ((76203/500000),(110869/250000)), ((216731/1000000),(469709/1000000)), ((832891/1000000),1)]
def cutGroup9 : List Cut := [⟨1,1,true,(51629/200000)⟩, ⟨2,0,false,(9233/25000)⟩, ⟨2,5,true,(20003/31250)⟩, ⟨4,12,false,(469709/1000000)⟩, ⟨5,11,true,(76203/500000)⟩, ⟨6,1,false,(123331/250000)⟩, ⟨7,12,true,(216731/1000000)⟩, ⟨8,2,false,(217039/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((9477/62500),(368517/1000000)), ((51629/200000),(123331/250000)), ((693377/1000000),(217039/250000)), ((160181/250000),(107223/125000)), ((694667/1000000),(434177/500000)), ((20003/31250),(2679/3125)), ((552571/1000000),(97017/125000)), ((54209/125000),(82187/125000)), ((51721/250000),(97887/250000)), ((114283/250000),(42911/62500)), ((428137/500000),1), ((76203/500000),(110869/250000)), ((216731/1000000),(469709/1000000)), ((837023/1000000),1)]
def cutGroup10 : List Cut := [⟨8,10,true,(428137/500000)⟩, ⟨9,4,true,(138919/200000)⟩, ⟨10,3,true,(2001/3125)⟩, ⟨31,4,true,(694667/1000000)⟩, ⟨12,3,true,(160181/250000)⟩, ⟨13,5,false,(2679/3125)⟩, ⟨13,13,true,(837023/1000000)⟩, ⟨14,0,false,(368517/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((9477/62500),(368517/1000000)), ((51629/200000),(123331/250000)), ((693377/1000000),(217039/250000)), ((160181/250000),(107223/125000)), ((694667/1000000),(434177/500000)), ((128079/200000),(2679/3125)), ((140451/250000),(97017/125000)), ((87593/200000),(131051/200000)), ((3256/15625),(97887/250000)), ((462319/1000000),(85477/125000)), ((428137/500000),1), ((76203/500000),(22069/50000)), ((216731/1000000),(469709/1000000)), ((837023/1000000),1)]
def cutGroup11 : List Cut := [⟨14,5,true,(128079/200000)⟩, ⟨15,6,true,(140451/250000)⟩, ⟨15,7,true,(87593/200000)⟩, ⟨30,11,false,(22069/50000)⟩, ⟨16,8,true,(3256/15625)⟩, ⟨17,9,false,(85477/125000)⟩, ⟨18,9,true,(462319/1000000)⟩, ⟨19,7,false,(131051/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((19057/125000),(368517/1000000)), ((51629/200000),(123331/250000)), ((694667/1000000),(217039/250000)), ((160181/250000),(2679/3125)), ((694667/1000000),(217039/250000)), ((160181/250000),(2679/3125)), ((140451/250000),(387643/500000)), ((87593/200000),(131051/200000)), ((3256/15625),(389407/1000000)), ((462319/1000000),(85477/125000)), ((428137/500000),1), ((19057/125000),(22069/50000)), ((216731/1000000),(469709/1000000)), ((837023/1000000),1)]
def cutGroup12 : List Cut := [⟨20,8,false,(389407/1000000)⟩, ⟨21,6,false,(387643/500000)⟩, ⟨22,3,false,(2679/3125)⟩, ⟨22,5,true,(160181/250000)⟩, ⟨23,2,true,(694667/1000000)⟩, ⟨23,4,false,(217039/250000)⟩, ⟨24,0,true,(19057/125000)⟩, ⟨25,11,true,(19057/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨26,2,false,(868053/1000000)⟩, ⟨27,4,false,(868053/1000000)⟩, ⟨28,3,false,(428607/500000)⟩, ⟨29,5,false,(428607/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hHPR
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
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


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-63819389621/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-70977100231/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-64262562791/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-230454037677/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-35275207259/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-12996771259/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4045374701/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6740774581/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-13532375703/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-91820725601/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-15263/50000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((17827660699/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-32729451647/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-37983940081/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((12614944521/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-27702736111/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((20225826891/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((19150763717/31250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨156, false, (474630338993/1000000000000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨136, false, (524291760551/1000000000000)⟩, ⟨357, false, (659669/1000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨235, false, (152477/250000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨59, false, (34501503323/62500000000)⟩, ⟨58, false, (105943/125000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨36, false, (554653182763/1000000000000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨25, false, (631418006893/1000000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (694667/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (67229390241/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (207268103059/1000000000000)⟩, ⟨39, true, (405324715429/1000000000000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨36, true, (63819389621/250000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨27, true, (50503781909/500000000000)⟩, ⟨26, true, (159353111429/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20293462377/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (474630338993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((474630338993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (19150763717/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((19150763717/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (524291760551/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((524291760551/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (659669/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((659669/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (868053/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((868053/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (428607/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((428607/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (407273472503/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((407273472503/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (194338915149/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((194338915149/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (428607/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((428607/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (57770609759/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((57770609759/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (152477/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((152477/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (65352709539/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65352709539/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (34501503323/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((34501503323/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (105943/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((105943/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (305883648087/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((305883648087/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (352379/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((352379/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (554653182763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((554653182763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (868053/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((868053/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (792731896941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((792731896941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (12243093789/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((12243093789/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (43459254449/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((43459254449/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (631418006893/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((631418006893/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (152400739707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((152400739707/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (71393/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-71393/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (694667/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-694667/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (131947/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-131947/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (67229390241/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-67229390241/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (207268103059/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-207268103059/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (405324715429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-405324715429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5119965057/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5119965057/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (63819389621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-63819389621/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (694667/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-694667/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (50503781909/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-50503781909/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (159353111429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-159353111429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (20293462377/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-20293462377/62500000000))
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
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,5,7,9⟩
def clause : Clause := [[(-1,[25, 79]), (1,[27, 59]), (-1,[29, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 9 0 3 4 6
def clause : Clause := [[(1,[34, 569]), (-1,[346, 59]), (-1,[46, 359]), (-1,[36, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 9 3 1 6 7
def clause : Clause := [[(1,[136, 579]), (-1,[167, 359]), (-1,[367, 159]), (-1,[137, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 6 0 3 5 7
def clause : Clause := [[(1,[35, 267]), (-1,[357, 26]), (-1,[57, 236]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 59, 49], ⟨24, true, (345353/1000000)⟩⟩, ⟨.polynomial 1, [67, 55, 45], ⟨29, true, (287007/1000000)⟩⟩, ⟨.polynomial 2, [71, 56, 0, 60, 14], ⟨27, true, (51527/500000)⟩⟩, ⟨.polynomial 3, [68, 57, 65, 61, 15], ⟨37, true, (46329/250000)⟩⟩, ⟨.polynomial 4, [47, 41, 46, 43, 8], ⟨346, true, (116761/1000000)⟩⟩, ⟨.polynomial 5, [65, 54, 64, 55, 27], ⟨146, true, (148439/1000000)⟩⟩, ⟨.polynomial 6, [75, 45, 71, 53, 16], ⟨56, true, (77717/500000)⟩⟩, ⟨.polynomial 7, [49, 32, 43, 1, 9], ⟨147, true, (149433/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (149433/1000000)⟩, ⟨56, true, (77717/500000)⟩, ⟨146, true, (148439/1000000)⟩, ⟨346, true, (116761/1000000)⟩, ⟨37, true, (46329/250000)⟩, ⟨27, true, (51527/500000)⟩, ⟨29, true, (287007/1000000)⟩, ⟨24, true, (345353/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 45, 54, 47, 8], ⟨236, true, (21867/200000)⟩⟩, ⟨.polynomial 9, [55, 67, 34, 78, 54, 2, 23], ⟨267, true, (115401/1000000)⟩⟩, ⟨.polynomial 10, [47, 68, 35, 75, 46, 3, 24], ⟨367, true, (42911/250000)⟩⟩, ⟨.polynomial 11, [62, 67, 44, 78, 59, 70, 19], ⟨56, true, (1757/10000)⟩⟩, ⟨.polynomial 12, [63, 67, 45, 9, 62, 70, 18], ⟨47, true, (32289/250000)⟩⟩, ⟨.polynomial 13, [8, 70, 72, 51, 77, 43, 31], ⟨569, true, (25943/250000)⟩⟩, ⟨.polynomial 14, [39, 52, 3, 41, 50, 0, 16], ⟨579, true, (98343/1000000)⟩⟩, ⟨.polynomial 15, [80, 40, 54, 70, 3, 51, 31], ⟨157, true, (16153/100000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (16153/100000)⟩, ⟨579, true, (98343/1000000)⟩, ⟨569, true, (25943/250000)⟩, ⟨47, true, (32289/250000)⟩, ⟨56, true, (1757/10000)⟩, ⟨367, true, (42911/250000)⟩, ⟨267, true, (115401/1000000)⟩, ⟨236, true, (21867/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 41, 49, 5, 56, 45, 21], ⟨567, true, (11827/100000)⟩⟩, ⟨.polynomial 17, [82, 40, 75, 52, 13, 43, 20], ⟨68, true, (13717/100000)⟩⟩, ⟨.polynomial 18, [88, 3, 71, 72, 83, 62, 39], ⟨379, true, (157893/1000000)⟩⟩, ⟨.polynomial 19, [16, 73, 63], ⟨29, true, (144527/500000)⟩⟩, ⟨.polynomial 20, [16, 74, 1], ⟨39, true, (436209/1000000)⟩⟩, ⟨.polynomial 21, [8, 76, 13], ⟨14, true, (371589/1000000)⟩⟩, ⟨.polynomial 22, [80, 77, 6], ⟨15, true, (34753/100000)⟩⟩, ⟨.polynomial 23, [81, 77, 8], ⟨59, true, (284343/1000000)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (284343/1000000)⟩, ⟨15, true, (34753/100000)⟩, ⟨14, true, (371589/1000000)⟩, ⟨39, true, (436209/1000000)⟩, ⟨29, true, (144527/500000)⟩, ⟨379, true, (157893/1000000)⟩, ⟨68, true, (13717/100000)⟩, ⟨567, true, (11827/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 71, 63], ⟨235, true, (59067/200000)⟩⟩, ⟨.polynomial 25, [70, 15, 50], ⟨126, true, (301401/1000000)⟩⟩, ⟨.polynomial 26, [31, 62, 18], ⟨347, false, (614781/1000000)⟩⟩, ⟨.polynomial 27, [22, 16, 56], ⟨347, true, (76281/200000)⟩⟩, ⟨.polynomial 28, [67, 17, 11], ⟨357, true, (191457/500000)⟩⟩, ⟨.polynomial 29, [68, 63, 15], ⟨359, true, (72443/250000)⟩⟩, ⟨.polynomial 30, [66, 19, 55], ⟨136, true, (89411/250000)⟩⟩, ⟨.polynomial 31, [6, 40], ⟨234, true, (16191/100000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (16191/100000)⟩, ⟨136, true, (89411/250000)⟩, ⟨359, true, (72443/250000)⟩, ⟨357, true, (191457/500000)⟩, ⟨347, true, (76281/200000)⟩, ⟨347, false, (614781/1000000)⟩, ⟨126, true, (301401/1000000)⟩, ⟨235, true, (59067/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [0], ⟨123, true, (16191/100000)⟩⟩, ⟨.polynomial 33, [10], ⟨13, true, (34753/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [56, 83, 93, 101, 54, 49], ⟨16, false, (271383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [57, 84, 94, 102, 1, 2, 40], ⟨136, false, (103589/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [58, 85, 95, 103, 14, 86], ⟨146, true, (40641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 81, 91, 34, 98, 88, 67], ⟨457, true, (150021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 33, 97, 102, 96, 9, 0], ⟨567, true, (145373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [57, 34, 98, 103, 15, 9, 69], ⟨569, true, (144267/1000000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (144267/1000000)⟩, ⟨567, true, (145373/1000000)⟩, ⟨457, true, (150021/1000000)⟩, ⟨146, true, (40641/250000)⟩, ⟨136, false, (103589/200000)⟩, ⟨16, false, (271383/500000)⟩, ⟨13, true, (34753/100000)⟩, ⟨123, true, (16191/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (144267/1000000)⟩, ⟨567, true, (145373/1000000)⟩, ⟨457, true, (150021/1000000)⟩, ⟨146, true, (40641/250000)⟩, ⟨136, false, (103589/200000)⟩, ⟨16, false, (271383/500000)⟩, ⟨13, true, (34753/100000)⟩, ⟨123, true, (16191/100000)⟩, ⟨136, true, (89411/250000)⟩, ⟨359, true, (72443/250000)⟩, ⟨347, true, (76281/200000)⟩, ⟨347, false, (614781/1000000)⟩, ⟨126, true, (301401/1000000)⟩, ⟨235, true, (59067/200000)⟩, ⟨59, true, (284343/1000000)⟩, ⟨39, true, (436209/1000000)⟩, ⟨29, true, (144527/500000)⟩, ⟨379, true, (157893/1000000)⟩, ⟨68, true, (13717/100000)⟩, ⟨157, true, (16153/100000)⟩, ⟨47, true, (32289/250000)⟩, ⟨56, true, (1757/10000)⟩, ⟨367, true, (42911/250000)⟩, ⟨147, true, (149433/1000000)⟩, ⟨346, true, (116761/1000000)⟩, ⟨24, true, (345353/1000000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨235, false, (152477/250000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨59, false, (34501503323/62500000000)⟩, ⟨58, false, (105943/125000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨25, false, (631418006893/1000000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (694667/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (207268103059/1000000000000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨26, true, (159353111429/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20293462377/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 27, 28, 29, 32, 35, 39, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 87, 89, 91, 92, 94, 95, 96, 98, 99, 101, 103, 105, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 23, 68, 20, 14, 51, 49], ⟨579, true, (133571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 20, 69, 71, 76, 64, 13], ⟨267, true, (711/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 21, 70, 72, 73, 55, 5], ⟨467, true, (4143/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [39, 51, 21, 24, 81, 16, 69], ⟨236, true, (62873/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,2, false⟩, [39, 3, 71, 74, 81, 20], ⟨27, true, (51699/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [40, 4, 72, 75, 79, 20], ⟨37, true, (190519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [39, 63, 69, 2, 1, 0, 76], ⟨67, true, (21891/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [35, 10, 15, 31, 85, 32, 83], ⟨26, true, (39657/200000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (39657/200000)⟩, ⟨67, true, (21891/200000)⟩, ⟨37, true, (190519/1000000)⟩, ⟨27, true, (51699/500000)⟩, ⟨236, true, (62873/500000)⟩, ⟨467, true, (4143/40000)⟩, ⟨267, true, (711/5000)⟩, ⟨579, true, (133571/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [36, 31, 64, 18, 69, 35], ⟨357, false, (7603/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [20, 6, 31, 33, 67, 63, 28], ⟨156, true, (239323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 0, 18, 67, 84, 16], ⟨36, true, (4043/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [38, 1, 19, 68, 24, 18], ⟨236, true, (69513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 34, 69, 71, 64, 62], ⟨468, true, (121439/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [17, 60, 35, 69, 19, 82], ⟨17, true, (112497/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 61, 36, 70, 74, 17], ⟨147, true, (769/5000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 62, 37, 71, 24, 64, 15], ⟨579, true, (2149/15625)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (2149/15625)⟩, ⟨147, true, (769/5000)⟩, ⟨17, true, (112497/1000000)⟩, ⟨468, true, (121439/1000000)⟩, ⟨236, true, (69513/500000)⟩, ⟨36, true, (4043/12500)⟩, ⟨156, true, (239323/1000000)⟩, ⟨357, false, (7603/12500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [42, 62, 33, 72, 94, 92, 32], ⟨27, true, (1918/15625)⟩⟩, ⟨.polynomial 34, [14, 64], ⟨124, true, (28137/40000)⟩⟩, ⟨.polynomial 35, [15, 65], ⟨134, true, (28137/40000)⟩⟩, ⟨.polynomial 36, [20, 66], ⟨135, true, (745223/1000000)⟩⟩, ⟨.polynomial 0, [12, 91, 84], ⟨24, true, (76857/200000)⟩⟩, ⟨.polynomial 1, [4, 88, 83], ⟨29, true, (19297/62500)⟩⟩, ⟨.polynomial 37, [42, 8, 7], ⟨14, true, (395453/1000000)⟩⟩, ⟨.polynomial 38, [93, 90, 7], ⟨59, true, (20221/62500)⟩⟩]
def state7 : List Endpoint := [⟨59, true, (20221/62500)⟩, ⟨14, true, (395453/1000000)⟩, ⟨29, true, (19297/62500)⟩, ⟨24, true, (76857/200000)⟩, ⟨135, true, (745223/1000000)⟩, ⟨134, true, (28137/40000)⟩, ⟨124, true, (28137/40000)⟩, ⟨27, true, (1918/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨59, true, (20221/62500)⟩, ⟨14, true, (395453/1000000)⟩, ⟨29, true, (19297/62500)⟩, ⟨24, true, (76857/200000)⟩, ⟨135, true, (745223/1000000)⟩, ⟨134, true, (28137/40000)⟩, ⟨124, true, (28137/40000)⟩, ⟨579, true, (2149/15625)⟩, ⟨147, true, (769/5000)⟩, ⟨17, true, (112497/1000000)⟩, ⟨468, true, (121439/1000000)⟩, ⟨236, true, (69513/500000)⟩, ⟨36, true, (4043/12500)⟩, ⟨156, true, (239323/1000000)⟩, ⟨67, true, (21891/200000)⟩, ⟨467, true, (4143/40000)⟩, ⟨267, true, (711/5000)⟩, ⟨569, true, (144267/1000000)⟩, ⟨567, true, (145373/1000000)⟩, ⟨457, true, (150021/1000000)⟩, ⟨136, false, (103589/200000)⟩, ⟨16, false, (271383/500000)⟩, ⟨13, true, (34753/100000)⟩, ⟨136, true, (89411/250000)⟩, ⟨56, true, (1757/10000)⟩, ⟨367, true, (42911/250000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨235, false, (152477/250000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨25, false, (631418006893/1000000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (207268103059/1000000000000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 21, 22, 24, 25, 26, 28, 29, 30, 32, 45, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97, 98, 100, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [9, 14, 45], ⟨16, true, (39369/125000)⟩⟩, ⟨.polynomial 40, [12, 58, 54], ⟨235, true, (162513/500000)⟩⟩, ⟨.polynomial 41, [55, 27, 20], ⟨357, true, (410017/1000000)⟩⟩, ⟨.polynomial 42, [56, 54, 20], ⟨359, true, (330267/1000000)⟩⟩, ⟨.polynomial 43, [19, 14, 47], ⟨478, true, (159007/500000)⟩⟩, ⟨.polynomial 44, [73, 9, 27, 3, 42], ⟨123, true, (104983/500000)⟩⟩, ⟨.polynomial 45, [72, 58, 28, 3, 33], ⟨37, true, (14911/62500)⟩⟩, ⟨.polynomial 46, [5, 30, 1, 60, 34], ⟨236, true, (19551/125000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (19551/125000)⟩, ⟨37, true, (14911/62500)⟩, ⟨123, true, (104983/500000)⟩, ⟨478, true, (159007/500000)⟩, ⟨359, true, (330267/1000000)⟩, ⟨357, true, (410017/1000000)⟩, ⟨235, true, (162513/500000)⟩, ⟨16, true, (39369/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [63, 31, 13, 61, 35], ⟨346, true, (5189/40000)⟩⟩, ⟨.polynomial 5, [10, 67, 72, 15, 51], ⟨146, true, (83821/500000)⟩⟩, ⟨.polynomial 47, [32, 55, 9, 62, 30], ⟨17, true, (14869/125000)⟩⟩, ⟨.polynomial 48, [5, 19, 17, 63, 39], ⟨127, true, (113987/1000000)⟩⟩, ⟨.polynomial 7, [17, 57, 64, 2, 32], ⟨147, true, (31281/200000)⟩⟩, ⟨.polynomial 49, [17, 58, 65, 26, 33], ⟨157, true, (8839/50000)⟩⟩, ⟨.polynomial 10, [37, 76, 59, 80, 66, 38, 49], ⟨367, true, (4667/25000)⟩⟩, ⟨.polynomial 50, [18, 38, 73, 37, 78, 9, 43], ⟨26, true, (220813/1000000)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (220813/1000000)⟩, ⟨367, true, (4667/25000)⟩, ⟨157, true, (8839/50000)⟩, ⟨147, true, (31281/200000)⟩, ⟨127, true, (113987/1000000)⟩, ⟨17, true, (14869/125000)⟩, ⟨146, true, (83821/500000)⟩, ⟨346, true, (5189/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [72, 38, 77, 10, 18, 68, 42], ⟨27, true, (65729/500000)⟩⟩, ⟨.polynomial 52, [81, 40, 66, 39, 80, 21, 45], ⟨56, true, (205029/1000000)⟩⟩, ⟨.polynomial 53, [82, 70, 37, 40, 80, 23, 45], ⟨47, true, (15763/100000)⟩⟩, ⟨.polynomial 54, [1, 71, 37, 41, 81, 42, 46], ⟨67, true, (118483/1000000)⟩⟩, ⟨.polynomial 18, [88, 27, 18, 81, 86, 76, 61], ⟨379, true, (34089/200000)⟩⟩, ⟨.polynomial 55, [5, 84, 79], ⟨24, true, (406813/1000000)⟩⟩, ⟨.polynomial 19, [5, 83, 78], ⟨29, true, (158729/500000)⟩⟩, ⟨.polynomial 21, [4, 12, 10], ⟨14, true, (432987/1000000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (432987/1000000)⟩, ⟨29, true, (158729/500000)⟩, ⟨24, true, (406813/1000000)⟩, ⟨379, true, (34089/200000)⟩, ⟨67, true, (118483/1000000)⟩, ⟨47, true, (15763/100000)⟩, ⟨56, true, (205029/1000000)⟩, ⟨27, true, (65729/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [86, 13, 10], ⟨15, true, (97183/250000)⟩⟩, ⟨.polynomial 56, [14, 5, 70], ⟨16, true, (66087/200000)⟩⟩, ⟨.polynomial 24, [18, 83, 79], ⟨235, true, (42801/125000)⟩⟩, ⟨.polynomial 25, [15, 43, 72], ⟨126, true, (349187/1000000)⟩⟩, ⟨.polynomial 57, [16, 84, 72], ⟨129, true, (299987/1000000)⟩⟩, ⟨.polynomial 26, [57, 81, 16], ⟨347, false, (607809/1000000)⟩⟩, ⟨.polynomial 58, [57, 82, 16], ⟨357, false, (598273/1000000)⟩⟩, ⟨.polynomial 28, [84, 16, 49], ⟨357, true, (425053/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (425053/1000000)⟩, ⟨357, false, (598273/1000000)⟩, ⟨347, false, (607809/1000000)⟩, ⟨129, true, (299987/1000000)⟩, ⟨126, true, (349187/1000000)⟩, ⟨235, true, (42801/125000)⟩, ⟨16, true, (66087/200000)⟩, ⟨15, true, (97183/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [84, 17, 77], ⟨136, true, (9317/25000)⟩⟩, ⟨.polynomial 59, [85, 12, 77], ⟨139, true, (71289/200000)⟩⟩, ⟨.polynomial 33, [9], ⟨13, true, (97183/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [77, 93, 98, 19, 0, 29, 63], ⟨136, false, (63041/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [78, 94, 99, 20, 12, 42], ⟨146, true, (173369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 28, 100, 49, 99, 5, 56], ⟨567, true, (7761/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [76, 29, 101, 50, 38, 34, 85], ⟨569, true, (991/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 25, 28, 101, 23, 96, 11], ⟨267, true, (84439/500000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (84439/500000)⟩, ⟨569, true, (991/6250)⟩, ⟨567, true, (7761/50000)⟩, ⟨146, true, (173369/1000000)⟩, ⟨136, false, (63041/125000)⟩, ⟨13, true, (97183/250000)⟩, ⟨139, true, (71289/200000)⟩, ⟨136, true, (9317/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨267, true, (84439/500000)⟩, ⟨569, true, (991/6250)⟩, ⟨567, true, (7761/50000)⟩, ⟨146, true, (173369/1000000)⟩, ⟨136, false, (63041/125000)⟩, ⟨13, true, (97183/250000)⟩, ⟨139, true, (71289/200000)⟩, ⟨136, true, (9317/25000)⟩, ⟨357, false, (598273/1000000)⟩, ⟨347, false, (607809/1000000)⟩, ⟨129, true, (299987/1000000)⟩, ⟨235, true, (42801/125000)⟩, ⟨16, true, (66087/200000)⟩, ⟨29, true, (158729/500000)⟩, ⟨24, true, (406813/1000000)⟩, ⟨379, true, (34089/200000)⟩, ⟨47, true, (15763/100000)⟩, ⟨56, true, (205029/1000000)⟩, ⟨27, true, (65729/500000)⟩, ⟨367, true, (4667/25000)⟩, ⟨157, true, (8839/50000)⟩, ⟨17, true, (14869/125000)⟩, ⟨346, true, (5189/40000)⟩, ⟨236, true, (19551/125000)⟩, ⟨37, true, (14911/62500)⟩, ⟨123, true, (104983/500000)⟩, ⟨478, true, (159007/500000)⟩, ⟨359, true, (330267/1000000)⟩, ⟨135, true, (745223/1000000)⟩, ⟨134, true, (28137/40000)⟩, ⟨457, true, (150021/1000000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨235, false, (152477/250000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨25, false, (631418006893/1000000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 21, 22, 23, 25, 26, 29, 31, 32, 33, 34, 35, 36, 44, 45, 59, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 20, 21, 67, 68, 54, 3], ⟨467, true, (105217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [40, 59, 63, 24, 19, 25, 68], ⟨67, true, (121061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [41, 60, 64, 25, 12, 8, 53], ⟨169, true, (41183/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [37, 6, 10, 25, 75, 17, 74], ⟨26, true, (28679/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [38, 7, 11, 26, 38], ⟨346, false, (62233/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 4, 24, 27, 33, 60, 25], ⟨156, true, (31791/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [39, 0, 13, 64, 76, 11], ⟨36, true, (339887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [40, 1, 14, 65, 18, 32], ⟨236, true, (339/2000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (339/2000)⟩, ⟨36, true, (339887/1000000)⟩, ⟨156, true, (31791/125000)⟩, ⟨346, false, (62233/200000)⟩, ⟨26, true, (28679/125000)⟩, ⟨169, true, (41183/250000)⟩, ⟨67, true, (121061/1000000)⟩, ⟨467, true, (105217/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [16, 10, 27, 66, 67, 61, 34], ⟨468, true, (127977/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 59, 28, 66, 14, 21], ⟨17, true, (132617/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [14, 60, 29, 67, 44, 5], ⟨347, false, (598447/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 61, 30, 68, 40, 14], ⟨147, true, (40421/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 62, 31, 69, 40, 6], ⟨157, true, (184321/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 63, 32, 70, 40, 64, 14], ⟨579, true, (74421/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 64, 33, 71, 20, 11], ⟨179, true, (96107/1000000)⟩⟩, ⟨.polynomial 34, [14, 65], ⟨124, true, (705067/1000000)⟩⟩]
def state14 : List Endpoint := [⟨124, true, (705067/1000000)⟩, ⟨179, true, (96107/1000000)⟩, ⟨579, true, (74421/500000)⟩, ⟨157, true, (184321/1000000)⟩, ⟨147, true, (40421/250000)⟩, ⟨347, false, (598447/1000000)⟩, ⟨17, true, (132617/1000000)⟩, ⟨468, true, (127977/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [15, 66], ⟨134, true, (705067/1000000)⟩⟩, ⟨.polynomial 36, [19, 67], ⟨135, true, (75507/100000)⟩⟩, ⟨.polynomial 0, [14, 86, 81], ⟨24, true, (51929/125000)⟩⟩, ⟨.polynomial 37, [35, 9, 7], ⟨14, true, (451931/1000000)⟩⟩, ⟨.polynomial 60, [87, 10, 7], ⟨15, true, (204969/500000)⟩⟩, ⟨.polynomial 38, [88, 87, 7], ⟨59, true, (167421/500000)⟩⟩, ⟨.polynomial 39, [12, 20, 72], ⟨16, true, (173339/500000)⟩⟩, ⟨.polynomial 40, [15, 85, 81], ⟨235, true, (711/2000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (711/2000)⟩, ⟨16, true, (173339/500000)⟩, ⟨59, true, (167421/500000)⟩, ⟨15, true, (204969/500000)⟩, ⟨14, true, (451931/1000000)⟩, ⟨24, true, (51929/125000)⟩, ⟨135, true, (75507/100000)⟩, ⟨134, true, (705067/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [82, 80, 25], ⟨359, true, (4307/12500)⟩⟩, ⟨.polynomial 61, [82, 40, 10], ⟨139, true, (5618/15625)⟩⟩, ⟨.polynomial 43, [25, 17, 75], ⟨478, true, (163097/500000)⟩⟩, ⟨.polynomial 44, [99, 9, 32, 3, 70], ⟨123, true, (48019/200000)⟩⟩, ⟨.polynomial 46, [4, 35, 0, 86, 61], ⟨236, true, (178349/1000000)⟩⟩, ⟨.polynomial 4, [89, 36, 12, 87, 62], ⟨346, true, (66093/500000)⟩⟩, ⟨.polynomial 62, [11, 85, 10, 94, 67], ⟨45, true, (216289/1000000)⟩⟩, ⟨.polynomial 47, [36, 81, 8, 88, 35], ⟨17, true, (33903/250000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (33903/250000)⟩, ⟨45, true, (216289/1000000)⟩, ⟨346, true, (66093/500000)⟩, ⟨236, true, (178349/1000000)⟩, ⟨123, true, (48019/200000)⟩, ⟨478, true, (163097/500000)⟩, ⟨139, true, (5618/15625)⟩, ⟨359, true, (4307/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨17, true, (33903/250000)⟩, ⟨45, true, (216289/1000000)⟩, ⟨346, true, (66093/500000)⟩, ⟨236, true, (178349/1000000)⟩, ⟨123, true, (48019/200000)⟩, ⟨478, true, (163097/500000)⟩, ⟨139, true, (5618/15625)⟩, ⟨359, true, (4307/12500)⟩, ⟨235, true, (711/2000)⟩, ⟨59, true, (167421/500000)⟩, ⟨15, true, (204969/500000)⟩, ⟨24, true, (51929/125000)⟩, ⟨135, true, (75507/100000)⟩, ⟨134, true, (705067/1000000)⟩, ⟨124, true, (705067/1000000)⟩, ⟨579, true, (74421/500000)⟩, ⟨147, true, (40421/250000)⟩, ⟨347, false, (598447/1000000)⟩, ⟨36, true, (339887/1000000)⟩, ⟨156, true, (31791/125000)⟩, ⟨169, true, (41183/250000)⟩, ⟨267, true, (84439/500000)⟩, ⟨567, true, (7761/50000)⟩, ⟨136, false, (63041/125000)⟩, ⟨13, true, (97183/250000)⟩, ⟨136, true, (9317/25000)⟩, ⟨29, true, (158729/500000)⟩, ⟨56, true, (205029/1000000)⟩, ⟨457, true, (150021/1000000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨235, false, (152477/250000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨25, false, (631418006893/1000000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 20, 21, 25, 26, 29, 32, 34, 36, 37, 39, 45, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [4, 16, 14, 55, 32], ⟨127, true, (121779/1000000)⟩⟩, ⟨.polynomial 49, [13, 49, 56, 20, 24], ⟨157, true, (23267/125000)⟩⟩, ⟨.polynomial 63, [57, 22, 8, 50, 25], ⟨179, true, (96679/1000000)⟩⟩, ⟨.polynomial 10, [28, 68, 51, 71, 58, 30, 42], ⟨367, true, (12089/62500)⟩⟩, ⟨.polynomial 50, [15, 29, 65, 28, 70, 8, 36], ⟨26, true, (124417/500000)⟩⟩, ⟨.polynomial 51, [64, 29, 69, 9, 31, 60, 35], ⟨27, true, (35901/250000)⟩⟩, ⟨.polynomial 52, [7, 31, 58, 30, 72, 18, 38], ⟨56, true, (349/1600)⟩⟩, ⟨.polynomial 53, [8, 62, 35, 31, 72, 20, 38], ⟨47, true, (165893/1000000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (165893/1000000)⟩, ⟨56, true, (349/1600)⟩, ⟨27, true, (35901/250000)⟩, ⟨26, true, (124417/500000)⟩, ⟨367, true, (12089/62500)⟩, ⟨179, true, (96679/1000000)⟩, ⟨157, true, (23267/125000)⟩, ⟨127, true, (121779/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [1, 63, 30, 32, 73, 33, 39], ⟨67, true, (132807/1000000)⟩⟩, ⟨.polynomial 64, [21, 75, 19, 11, 33, 61, 50], ⟨146, true, (184967/1000000)⟩⟩, ⟨.polynomial 18, [79, 25, 18, 74, 78, 69, 55], ⟨379, true, (176599/1000000)⟩⟩, ⟨.polynomial 55, [6, 77, 72], ⟨24, true, (217417/500000)⟩⟩, ⟨.polynomial 19, [6, 76, 71], ⟨29, true, (82401/250000)⟩⟩, ⟨.polynomial 22, [78, 13, 11], ⟨15, true, (103687/250000)⟩⟩, ⟨.polynomial 56, [14, 5, 62], ⟨16, true, (361419/1000000)⟩⟩, ⟨.polynomial 24, [18, 75, 71], ⟨235, true, (364349/1000000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (364349/1000000)⟩, ⟨16, true, (361419/1000000)⟩, ⟨15, true, (103687/250000)⟩, ⟨29, true, (82401/250000)⟩, ⟨24, true, (217417/500000)⟩, ⟨379, true, (176599/1000000)⟩, ⟨146, true, (184967/1000000)⟩, ⟨67, true, (132807/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [15, 37, 64], ⟨126, true, (383657/1000000)⟩⟩, ⟨.polynomial 57, [16, 76, 14], ⟨129, true, (155729/500000)⟩⟩, ⟨.polynomial 58, [49, 73, 16], ⟨357, false, (588917/1000000)⟩⟩, ⟨.polynomial 28, [75, 15, 41], ⟨357, true, (110411/250000)⟩⟩, ⟨.polynomial 30, [75, 16, 68], ⟨136, true, (11857/31250)⟩⟩, ⟨.polynomial 59, [76, 10, 18], ⟨139, true, (183139/500000)⟩⟩, ⟨.polynomial 33, [8], ⟨13, true, (103687/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [69, 84, 89, 18, 0, 27, 55], ⟨136, false, (495763/1000000)⟩⟩]
def state19 : List Endpoint := [⟨136, false, (495763/1000000)⟩, ⟨13, true, (103687/250000)⟩, ⟨139, true, (183139/500000)⟩, ⟨136, true, (11857/31250)⟩, ⟨357, true, (110411/250000)⟩, ⟨357, false, (588917/1000000)⟩, ⟨129, true, (155729/500000)⟩, ⟨126, true, (383657/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [67, 83, 88, 18, 25, 86, 74], ⟨457, true, (75867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 27, 91, 43, 90, 5, 0], ⟨567, true, (159083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [68, 28, 92, 44, 35, 33, 76], ⟨569, true, (81419/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 25, 27, 92, 22, 87, 10], ⟨267, true, (184599/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 26, 28, 93, 94, 80, 18], ⟨467, true, (5349/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [66, 85, 89, 32, 11, 7, 78], ⟨169, true, (8399/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [62, 20, 9, 32, 62], ⟨346, false, (292823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [48, 2, 27, 33, 43, 84, 29], ⟨156, true, (130907/500000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (130907/500000)⟩, ⟨346, false, (292823/1000000)⟩, ⟨169, true, (8399/50000)⟩, ⟨467, true, (5349/50000)⟩, ⟨267, true, (184599/1000000)⟩, ⟨569, true, (81419/500000)⟩, ⟨567, true, (159083/1000000)⟩, ⟨457, true, (75867/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨156, true, (130907/500000)⟩, ⟨346, false, (292823/1000000)⟩, ⟨169, true, (8399/50000)⟩, ⟨467, true, (5349/50000)⟩, ⟨267, true, (184599/1000000)⟩, ⟨569, true, (81419/500000)⟩, ⟨567, true, (159083/1000000)⟩, ⟨457, true, (75867/500000)⟩, ⟨136, false, (495763/1000000)⟩, ⟨13, true, (103687/250000)⟩, ⟨139, true, (183139/500000)⟩, ⟨136, true, (11857/31250)⟩, ⟨357, false, (588917/1000000)⟩, ⟨235, true, (364349/1000000)⟩, ⟨16, true, (361419/1000000)⟩, ⟨29, true, (82401/250000)⟩, ⟨24, true, (217417/500000)⟩, ⟨379, true, (176599/1000000)⟩, ⟨146, true, (184967/1000000)⟩, ⟨67, true, (132807/1000000)⟩, ⟨47, true, (165893/1000000)⟩, ⟨56, true, (349/1600)⟩, ⟨367, true, (12089/62500)⟩, ⟨123, true, (48019/200000)⟩, ⟨478, true, (163097/500000)⟩, ⟨359, true, (4307/12500)⟩, ⟨135, true, (75507/100000)⟩, ⟨134, true, (705067/1000000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 36, 37, 39, 44, 45, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [30, 0, 11, 53, 65, 9], ⟨36, true, (348071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [31, 1, 12, 54, 14, 24], ⟨236, true, (184979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 8, 24, 55, 56, 50, 26], ⟨468, true, (5193/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 48, 25, 55, 12, 17], ⟨17, true, (91/625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [12, 49, 26, 56, 35, 5], ⟨347, false, (73817/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 50, 27, 57, 32, 23], ⟨147, true, (166961/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 51, 28, 58, 32, 6], ⟨157, true, (47689/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 52, 29, 59, 32, 53, 12], ⟨579, true, (15329/100000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (15329/100000)⟩, ⟨157, true, (47689/250000)⟩, ⟨147, true, (166961/1000000)⟩, ⟨347, false, (73817/125000)⟩, ⟨17, true, (91/625)⟩, ⟨468, true, (5193/40000)⟩, ⟨236, true, (184979/1000000)⟩, ⟨36, true, (348071/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [16, 53, 30, 60, 18, 10], ⟨179, true, (100221/1000000)⟩⟩, ⟨.polynomial 34, [12, 54], ⟨124, true, (70683/100000)⟩⟩, ⟨.polynomial 35, [13, 55], ⟨134, true, (70683/100000)⟩⟩, ⟨.polynomial 36, [17, 56], ⟨135, true, (758933/1000000)⟩⟩, ⟨.polynomial 37, [32, 8, 6], ⟨14, true, (239227/500000)⟩⟩, ⟨.polynomial 60, [75, 9, 6], ⟨15, true, (107339/250000)⟩⟩, ⟨.polynomial 38, [76, 75, 6], ⟨59, true, (33929/100000)⟩⟩, ⟨.polynomial 39, [11, 34, 60], ⟨16, true, (371407/1000000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (371407/1000000)⟩, ⟨59, true, (33929/100000)⟩, ⟨15, true, (107339/250000)⟩, ⟨14, true, (239227/500000)⟩, ⟨135, true, (758933/1000000)⟩, ⟨134, true, (70683/100000)⟩, ⟨124, true, (70683/100000)⟩, ⟨179, true, (100221/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [14, 73, 69], ⟨235, true, (370979/1000000)⟩⟩, ⟨.polynomial 42, [70, 68, 22], ⟨359, true, (174419/500000)⟩⟩, ⟨.polynomial 61, [70, 35, 9], ⟨139, true, (18491/50000)⟩⟩, ⟨.polynomial 43, [22, 16, 63], ⟨478, true, (65961/200000)⟩⟩, ⟨.polynomial 44, [86, 8, 29, 3, 59], ⟨123, true, (258559/1000000)⟩⟩, ⟨.polynomial 46, [4, 32, 0, 74, 51], ⟨236, true, (37971/200000)⟩⟩, ⟨.polynomial 4, [77, 33, 11, 75, 52], ⟨346, true, (667/5000)⟩⟩, ⟨.polynomial 62, [39, 73, 10, 82, 57], ⟨45, true, (114077/500000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (114077/500000)⟩, ⟨346, true, (667/5000)⟩, ⟨236, true, (37971/200000)⟩, ⟨123, true, (258559/1000000)⟩, ⟨478, true, (65961/200000)⟩, ⟨139, true, (18491/50000)⟩, ⟨359, true, (174419/500000)⟩, ⟨235, true, (370979/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [33, 69, 8, 76, 32], ⟨17, true, (73737/500000)⟩⟩, ⟨.polynomial 48, [4, 19, 15, 77, 56], ⟨127, true, (31761/250000)⟩⟩, ⟨.polynomial 49, [14, 71, 78, 26, 34], ⟨157, true, (191481/1000000)⟩⟩, ⟨.polynomial 63, [79, 29, 8, 72, 35], ⟨179, true, (20177/200000)⟩⟩, ⟨.polynomial 10, [39, 90, 73, 93, 80, 49, 65], ⟨367, true, (4911/25000)⟩⟩, ⟨.polynomial 50, [45, 40, 87, 38, 92, 8, 60], ⟨26, true, (53103/200000)⟩⟩, ⟨.polynomial 51, [86, 39, 91, 9, 45, 82, 59], ⟨27, true, (76099/500000)⟩⟩, ⟨.polynomial 52, [7, 42, 80, 40, 94, 19, 62], ⟨56, true, (1427/6250)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (1427/6250)⟩, ⟨27, true, (76099/500000)⟩, ⟨26, true, (53103/200000)⟩, ⟨367, true, (4911/25000)⟩, ⟨179, true, (20177/200000)⟩, ⟨157, true, (191481/1000000)⟩, ⟨127, true, (31761/250000)⟩, ⟨17, true, (73737/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨56, true, (1427/6250)⟩, ⟨27, true, (76099/500000)⟩, ⟨26, true, (53103/200000)⟩, ⟨367, true, (4911/25000)⟩, ⟨179, true, (20177/200000)⟩, ⟨157, true, (191481/1000000)⟩, ⟨127, true, (31761/250000)⟩, ⟨17, true, (73737/500000)⟩, ⟨45, true, (114077/500000)⟩, ⟨346, true, (667/5000)⟩, ⟨236, true, (37971/200000)⟩, ⟨123, true, (258559/1000000)⟩, ⟨478, true, (65961/200000)⟩, ⟨359, true, (174419/500000)⟩, ⟨235, true, (370979/1000000)⟩, ⟨59, true, (33929/100000)⟩, ⟨15, true, (107339/250000)⟩, ⟨135, true, (758933/1000000)⟩, ⟨134, true, (70683/100000)⟩, ⟨579, true, (15329/100000)⟩, ⟨347, false, (73817/125000)⟩, ⟨36, true, (348071/1000000)⟩, ⟨267, true, (184599/1000000)⟩, ⟨567, true, (159083/1000000)⟩, ⟨457, true, (75867/500000)⟩, ⟨13, true, (103687/250000)⟩, ⟨136, true, (11857/31250)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131947/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 24, 27, 31, 36, 38, 39, 41, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 53, [8, 51, 24, 25, 61, 18, 29], ⟨47, true, (172667/1000000)⟩⟩, ⟨.polynomial 54, [1, 52, 24, 26, 62, 27, 30], ⟨67, true, (141119/1000000)⟩⟩, ⟨.polynomial 64, [19, 64, 18, 11, 27, 50, 40], ⟨146, true, (95863/500000)⟩⟩, ⟨.polynomial 65, [17, 7, 20, 58, 14, 22, 34], ⟨379, true, (36251/200000)⟩⟩, ⟨.polynomial 55, [6, 66, 61], ⟨24, true, (90303/200000)⟩⟩, ⟨.polynomial 19, [6, 65, 60], ⟨29, true, (169099/500000)⟩⟩, ⟨.polynomial 22, [67, 13, 11], ⟨15, true, (86391/200000)⟩⟩, ⟨.polynomial 56, [14, 5, 51], ⟨16, true, (381593/1000000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (381593/1000000)⟩, ⟨15, true, (86391/200000)⟩, ⟨29, true, (169099/500000)⟩, ⟨24, true, (90303/200000)⟩, ⟨379, true, (36251/200000)⟩, ⟨146, true, (95863/500000)⟩, ⟨67, true, (141119/1000000)⟩, ⟨47, true, (172667/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [18, 64, 60], ⟨235, true, (75171/200000)⟩⟩, ⟨.polynomial 25, [15, 31, 53], ⟨126, true, (404643/1000000)⟩⟩, ⟨.polynomial 58, [39, 61, 15], ⟨357, false, (145893/250000)⟩⟩, ⟨.polynomial 28, [63, 14, 34], ⟨357, true, (448523/1000000)⟩⟩, ⟨.polynomial 30, [63, 15, 56], ⟨136, true, (9561/25000)⟩⟩, ⟨.polynomial 59, [64, 9, 17], ⟨139, true, (18757/50000)⟩⟩, ⟨.polynomial 33, [7], ⟨13, true, (86391/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [57, 72, 77, 17, 0, 26, 45], ⟨136, false, (490321/1000000)⟩⟩]
def state26 : List Endpoint := [⟨136, false, (490321/1000000)⟩, ⟨13, true, (86391/200000)⟩, ⟨139, true, (18757/50000)⟩, ⟨136, true, (9561/25000)⟩, ⟨357, true, (448523/1000000)⟩, ⟨357, false, (145893/250000)⟩, ⟨126, true, (404643/1000000)⟩, ⟨235, true, (75171/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 71, 76, 17, 24, 74, 62], ⟨457, true, (38497/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 26, 79, 38, 78, 5, 0], ⟨567, true, (80743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [57, 27, 80, 39, 33, 31, 64], ⟨569, true, (164459/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 24, 26, 80, 21, 75, 9], ⟨267, true, (48593/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 25, 27, 81, 82, 68, 17], ⟨467, true, (13501/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [51, 18, 8, 30, 51], ⟨346, false, (35381/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [42, 1, 25, 31, 39, 71, 27], ⟨156, true, (133239/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 0, 10, 75, 87, 8], ⟨36, true, (352329/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (352329/1000000)⟩, ⟨156, true, (133239/500000)⟩, ⟨346, false, (35381/125000)⟩, ⟨467, true, (13501/125000)⟩, ⟨267, true, (48593/250000)⟩, ⟨569, true, (164459/1000000)⟩, ⟨567, true, (80743/500000)⟩, ⟨457, true, (38497/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [53, 1, 11, 76, 15, 35], ⟨236, true, (48323/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [54, 2, 12, 77, 79, 43], ⟨346, true, (133859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [55, 3, 13, 78, 55], ⟨156, false, (392613/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [16, 9, 30, 79, 80, 74, 39], ⟨468, true, (65369/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [17, 10, 31, 80, 14, 73, 32], ⟨169, true, (17233/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 73, 32, 80, 14, 21], ⟨17, true, (154307/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [14, 74, 33, 81, 60, 8], ⟨347, false, (292861/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 75, 34, 82, 49, 28], ⟨147, true, (17043/100000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (17043/100000)⟩, ⟨347, false, (292861/500000)⟩, ⟨17, true, (154307/1000000)⟩, ⟨169, true, (17233/100000)⟩, ⟨468, true, (65369/500000)⟩, ⟨156, false, (392613/1000000)⟩, ⟨346, true, (133859/1000000)⟩, ⟨236, true, (48323/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 76, 35, 83, 49, 9], ⟨157, true, (194491/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 77, 36, 84, 46, 78, 14], ⟨579, true, (77539/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 78, 37, 85, 20, 5], ⟨179, true, (103839/1000000)⟩⟩, ⟨.polynomial 34, [14, 79], ⟨124, true, (353929/500000)⟩⟩, ⟨.polynomial 36, [18, 80], ⟨135, true, (95167/125000)⟩⟩, ⟨.polynomial 37, [36, 7, 5], ⟨14, true, (124351/250000)⟩⟩, ⟨.polynomial 60, [99, 8, 5], ⟨15, true, (220899/500000)⟩⟩, ⟨.polynomial 38, [100, 99, 5], ⟨59, true, (170539/500000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (170539/500000)⟩, ⟨15, true, (220899/500000)⟩, ⟨14, true, (124351/250000)⟩, ⟨135, true, (95167/125000)⟩, ⟨124, true, (353929/500000)⟩, ⟨179, true, (103839/1000000)⟩, ⟨579, true, (77539/500000)⟩, ⟨157, true, (194491/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨59, true, (170539/500000)⟩, ⟨15, true, (220899/500000)⟩, ⟨14, true, (124351/250000)⟩, ⟨135, true, (95167/125000)⟩, ⟨124, true, (353929/500000)⟩, ⟨179, true, (103839/1000000)⟩, ⟨579, true, (77539/500000)⟩, ⟨147, true, (17043/100000)⟩, ⟨347, false, (292861/500000)⟩, ⟨17, true, (154307/1000000)⟩, ⟨169, true, (17233/100000)⟩, ⟨468, true, (65369/500000)⟩, ⟨156, false, (392613/1000000)⟩, ⟨346, true, (133859/1000000)⟩, ⟨236, true, (48323/250000)⟩, ⟨36, true, (352329/1000000)⟩, ⟨156, true, (133239/500000)⟩, ⟨467, true, (13501/125000)⟩, ⟨267, true, (48593/250000)⟩, ⟨569, true, (164459/1000000)⟩, ⟨567, true, (80743/500000)⟩, ⟨457, true, (38497/250000)⟩, ⟨136, false, (490321/1000000)⟩, ⟨13, true, (86391/200000)⟩, ⟨136, true, (9561/25000)⟩, ⟨29, true, (169099/500000)⟩, ⟨24, true, (90303/200000)⟩, ⟨379, true, (36251/200000)⟩, ⟨146, true, (95863/500000)⟩, ⟨67, true, (141119/1000000)⟩, ⟨56, true, (1427/6250)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 34, 35, 36, 37, 38, 40, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 39, [9, 29, 48], ⟨16, true, (194213/500000)⟩⟩, ⟨.polynomial 40, [15, 60, 57], ⟨235, true, (94823/250000)⟩⟩, ⟨.polynomial 66, [15, 26, 30], ⟨134, true, (28321/40000)⟩⟩, ⟨.polynomial 42, [59, 57, 22], ⟨359, true, (350459/1000000)⟩⟩, ⟨.polynomial 61, [59, 31, 9], ⟨139, true, (189047/500000)⟩⟩, ⟨.polynomial 43, [22, 16, 52], ⟨478, true, (165873/500000)⟩⟩, ⟨.polynomial 44, [74, 9, 29, 4, 48], ⟨123, true, (270307/1000000)⟩⟩, ⟨.polynomial 46, [5, 31, 0, 63, 40], ⟨236, true, (39213/200000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (39213/200000)⟩, ⟨123, true, (270307/1000000)⟩, ⟨478, true, (165873/500000)⟩, ⟨139, true, (189047/500000)⟩, ⟨359, true, (350459/1000000)⟩, ⟨134, true, (28321/40000)⟩, ⟨235, true, (94823/250000)⟩, ⟨16, true, (194213/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [34, 61, 10, 69, 45], ⟨45, true, (2371/10000)⟩⟩, ⟨.polynomial 47, [32, 57, 8, 64, 31], ⟨17, true, (155603/1000000)⟩⟩, ⟨.polynomial 48, [3, 17, 14, 65, 44], ⟨127, true, (65269/500000)⟩⟩, ⟨.polynomial 49, [14, 59, 66, 27, 33], ⟨157, true, (194947/1000000)⟩⟩, ⟨.polynomial 63, [67, 22, 7, 60, 34], ⟨179, true, (104399/1000000)⟩⟩, ⟨.polynomial 67, [69, 41, 37, 65, 25], ⟨346, true, (27201/200000)⟩⟩, ⟨.polynomial 10, [38, 78, 62, 81, 69, 44, 54], ⟨367, true, (198449/1000000)⟩⟩, ⟨.polynomial 50, [41, 39, 75, 38, 80, 8, 49], ⟨26, true, (277629/1000000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (277629/1000000)⟩, ⟨367, true, (198449/1000000)⟩, ⟨346, true, (27201/200000)⟩, ⟨179, true, (104399/1000000)⟩, ⟨157, true, (194947/1000000)⟩, ⟨127, true, (65269/500000)⟩, ⟨17, true, (155603/1000000)⟩, ⟨45, true, (2371/10000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 51, [74, 39, 79, 9, 41, 71, 48], ⟨27, true, (19737/125000)⟩⟩, ⟨.polynomial 52, [8, 41, 69, 40, 82, 20, 51], ⟨56, true, (235241/1000000)⟩⟩, ⟨.polynomial 53, [9, 73, 39, 41, 82, 15, 51], ⟨47, true, (177883/1000000)⟩⟩, ⟨.polynomial 54, [1, 74, 39, 42, 83, 43, 52], ⟨67, true, (146533/1000000)⟩⟩, ⟨.polynomial 64, [23, 85, 21, 6, 43, 72, 62], ⟨146, true, (24633/125000)⟩⟩, ⟨.polynomial 65, [19, 8, 24, 79, 14, 27, 56], ⟨379, true, (187/1000)⟩⟩, ⟨.polynomial 55, [6, 87, 82], ⟨24, true, (463629/1000000)⟩⟩, ⟨.polynomial 19, [6, 86, 81], ⟨29, true, (42987/125000)⟩⟩]
def state32 : List Endpoint := [⟨29, true, (42987/125000)⟩, ⟨24, true, (463629/1000000)⟩, ⟨379, true, (187/1000)⟩, ⟨146, true, (24633/125000)⟩, ⟨67, true, (146533/1000000)⟩, ⟨47, true, (177883/1000000)⟩, ⟨56, true, (235241/1000000)⟩, ⟨27, true, (19737/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 22, [88, 14, 12], ⟨15, true, (8871/20000)⟩⟩, ⟨.polynomial 56, [15, 5, 73], ⟨16, true, (6174/15625)⟩⟩, ⟨.polynomial 24, [18, 85, 82], ⟨235, true, (76413/200000)⟩⟩, ⟨.polynomial 25, [16, 45, 75], ⟨126, true, (41791/100000)⟩⟩, ⟨.polynomial 68, [14, 52, 7], ⟨134, true, (715509/1000000)⟩⟩, ⟨.polynomial 58, [62, 84, 17], ⟨357, false, (290053/500000)⟩⟩, ⟨.polynomial 28, [86, 15, 50], ⟨357, true, (90587/200000)⟩⟩, ⟨.polynomial 30, [86, 16, 79], ⟨136, true, (384449/1000000)⟩⟩]
def state33 : List Endpoint := [⟨136, true, (384449/1000000)⟩, ⟨357, true, (90587/200000)⟩, ⟨357, false, (290053/500000)⟩, ⟨134, true, (715509/1000000)⟩, ⟨126, true, (41791/100000)⟩, ⟨235, true, (76413/200000)⟩, ⟨16, true, (6174/15625)⟩, ⟨15, true, (8871/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨136, true, (384449/1000000)⟩, ⟨357, true, (90587/200000)⟩, ⟨357, false, (290053/500000)⟩, ⟨134, true, (715509/1000000)⟩, ⟨126, true, (41791/100000)⟩, ⟨235, true, (76413/200000)⟩, ⟨16, true, (6174/15625)⟩, ⟨15, true, (8871/20000)⟩, ⟨29, true, (42987/125000)⟩, ⟨24, true, (463629/1000000)⟩, ⟨379, true, (187/1000)⟩, ⟨146, true, (24633/125000)⟩, ⟨67, true, (146533/1000000)⟩, ⟨47, true, (177883/1000000)⟩, ⟨56, true, (235241/1000000)⟩, ⟨27, true, (19737/125000)⟩, ⟨26, true, (277629/1000000)⟩, ⟨367, true, (198449/1000000)⟩, ⟨346, true, (27201/200000)⟩, ⟨179, true, (104399/1000000)⟩, ⟨157, true, (194947/1000000)⟩, ⟨17, true, (155603/1000000)⟩, ⟨45, true, (2371/10000)⟩, ⟨123, true, (270307/1000000)⟩, ⟨478, true, (165873/500000)⟩, ⟨359, true, (350459/1000000)⟩, ⟨59, true, (170539/500000)⟩, ⟨135, true, (95167/125000)⟩, ⟨347, false, (292861/500000)⟩, ⟨36, true, (352329/1000000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 32, 35, 40, 47, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [54, 10, 19], ⟨139, true, (384399/1000000)⟩⟩, ⟨.polynomial 33, [8], ⟨13, true, (8871/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [47, 61, 66, 18, 0, 25, 35], ⟨136, false, (486759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [46, 60, 65, 18, 25, 63, 52], ⟨457, true, (77843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 22, 68, 33, 67, 5, 0], ⟨567, true, (81543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [47, 23, 69, 34, 31, 30, 54], ⟨569, true, (33153/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 26, 27, 69, 22, 64, 10], ⟨267, true, (100613/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 27, 28, 70, 71, 58, 18], ⟨467, true, (108819/1000000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (108819/1000000)⟩, ⟨267, true, (100613/500000)⟩, ⟨569, true, (33153/200000)⟩, ⟨567, true, (81543/500000)⟩, ⟨457, true, (77843/500000)⟩, ⟨136, false, (486759/1000000)⟩, ⟨13, true, (8871/20000)⟩, ⟨139, true, (384399/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [38, 55, 20, 29, 34, 56, 2], ⟨579, true, (156367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [42, 20, 9, 27, 42], ⟨346, false, (275701/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [38, 2, 27, 28, 37, 62, 30], ⟨156, true, (53963/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 0, 11, 66, 77, 9], ⟨36, true, (177589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [44, 1, 12, 67, 17, 35], ⟨236, true, (198171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [45, 2, 13, 68, 45], ⟨356, false, (213789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [46, 3, 14, 69, 46], ⟨156, false, (97651/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [17, 10, 32, 70, 71, 65, 39], ⟨468, true, (65637/500000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (65637/500000)⟩, ⟨156, false, (97651/250000)⟩, ⟨356, false, (213789/1000000)⟩, ⟨236, true, (198171/1000000)⟩, ⟨36, true, (177589/500000)⟩, ⟨156, true, (53963/200000)⟩, ⟨346, false, (275701/1000000)⟩, ⟨579, true, (156367/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [18, 11, 33, 71, 15, 64, 35], ⟨169, true, (44187/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 64, 34, 71, 15, 23], ⟨17, true, (160239/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [15, 65, 35, 72, 41, 22], ⟨127, true, (13149/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [16, 66, 36, 73, 52, 9], ⟨347, false, (145583/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 67, 37, 74, 52, 6], ⟨357, false, (1443/2500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 68, 38, 75, 24, 32], ⟨147, true, (34871/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 69, 39, 76, 49, 11], ⟨157, true, (197011/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [20, 70, 40, 77, 22, 6], ⟨179, true, (26803/250000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (26803/250000)⟩, ⟨157, true, (197011/1000000)⟩, ⟨147, true, (34871/200000)⟩, ⟨357, false, (1443/2500)⟩, ⟨347, false, (145583/250000)⟩, ⟨127, true, (13149/100000)⟩, ⟨17, true, (160239/1000000)⟩, ⟨169, true, (44187/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 36, [19, 71], ⟨135, true, (95367/125000)⟩⟩, ⟨.polynomial 37, [38, 7, 3], ⟨14, true, (512477/1000000)⟩⟩, ⟨.polynomial 60, [89, 8, 3], ⟨15, true, (1801/4000)⟩⟩, ⟨.polynomial 38, [90, 89, 18], ⟨59, true, (342367/1000000)⟩⟩, ⟨.polynomial 39, [10, 40, 75], ⟨16, true, (99943/250000)⟩⟩, ⟨.polynomial 40, [16, 87, 84], ⟨235, true, (384171/1000000)⟩⟩, ⟨.polynomial 69, [11, 23, 77], ⟨126, true, (106429/250000)⟩⟩, ⟨.polynomial 66, [49, 31, 42], ⟨134, true, (358759/500000)⟩⟩]
def state37 : List Endpoint := [⟨134, true, (358759/500000)⟩, ⟨126, true, (106429/250000)⟩, ⟨235, true, (384171/1000000)⟩, ⟨16, true, (99943/250000)⟩, ⟨59, true, (342367/1000000)⟩, ⟨15, true, (1801/4000)⟩, ⟨14, true, (512477/1000000)⟩, ⟨135, true, (95367/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨134, true, (358759/500000)⟩, ⟨126, true, (106429/250000)⟩, ⟨235, true, (384171/1000000)⟩, ⟨16, true, (99943/250000)⟩, ⟨59, true, (342367/1000000)⟩, ⟨15, true, (1801/4000)⟩, ⟨14, true, (512477/1000000)⟩, ⟨135, true, (95367/125000)⟩, ⟨179, true, (26803/250000)⟩, ⟨357, false, (1443/2500)⟩, ⟨347, false, (145583/250000)⟩, ⟨169, true, (44187/250000)⟩, ⟨468, true, (65637/500000)⟩, ⟨156, false, (97651/250000)⟩, ⟨36, true, (177589/500000)⟩, ⟨156, true, (53963/200000)⟩, ⟨579, true, (156367/1000000)⟩, ⟨467, true, (108819/1000000)⟩, ⟨267, true, (100613/500000)⟩, ⟨569, true, (33153/200000)⟩, ⟨567, true, (81543/500000)⟩, ⟨457, true, (77843/500000)⟩, ⟨136, false, (486759/1000000)⟩, ⟨13, true, (8871/20000)⟩, ⟨136, true, (384449/1000000)⟩, ⟨29, true, (42987/125000)⟩, ⟨24, true, (463629/1000000)⟩, ⟨379, true, (187/1000)⟩, ⟨146, true, (24633/125000)⟩, ⟨56, true, (235241/1000000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 40, 41, 42, 43, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [55, 53, 19], ⟨359, true, (70353/200000)⟩⟩, ⟨.polynomial 61, [55, 28, 9], ⟨139, true, (96803/250000)⟩⟩, ⟨.polynomial 43, [19, 14, 48], ⟨478, true, (333093/1000000)⟩⟩, ⟨.polynomial 44, [70, 10, 26, 5, 44], ⟨123, true, (139019/500000)⟩⟩, ⟨.polynomial 46, [6, 28, 0, 59, 36], ⟨236, true, (49983/250000)⟩⟩, ⟨.polynomial 62, [31, 57, 11, 65, 41], ⟨45, true, (30503/125000)⟩⟩, ⟨.polynomial 47, [29, 53, 9, 60, 28], ⟨17, true, (40281/250000)⟩⟩, ⟨.polynomial 70, [3, 54, 8, 61, 29], ⟨127, true, (67229/500000)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (67229/500000)⟩, ⟨17, true, (40281/250000)⟩, ⟨45, true, (30503/125000)⟩, ⟨236, true, (49983/250000)⟩, ⟨123, true, (139019/500000)⟩, ⟨478, true, (333093/1000000)⟩, ⟨139, true, (96803/250000)⟩, ⟨359, true, (70353/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [8, 55, 62, 36, 30], ⟨147, true, (174739/1000000)⟩⟩, ⟨.polynomial 49, [16, 56, 63, 24, 31], ⟨157, true, (197317/1000000)⟩⟩, ⟨.polynomial 63, [64, 21, 8, 57, 32], ⟨179, true, (107749/1000000)⟩⟩, ⟨.polynomial 67, [66, 39, 35, 62, 24], ⟨346, true, (69227/500000)⟩⟩, ⟨.polynomial 10, [36, 75, 59, 78, 66, 41, 51], ⟨367, true, (99903/500000)⟩⟩, ⟨.polynomial 50, [39, 37, 72, 36, 77, 9, 46], ⟨26, true, (286217/1000000)⟩⟩, ⟨.polynomial 51, [71, 37, 76, 10, 39, 68, 45], ⟨27, true, (161693/1000000)⟩⟩, ⟨.polynomial 52, [9, 39, 66, 38, 79, 22, 48], ⟨56, true, (120167/500000)⟩⟩]
def state39 : List Endpoint := [⟨56, true, (120167/500000)⟩, ⟨27, true, (161693/1000000)⟩, ⟨26, true, (286217/1000000)⟩, ⟨367, true, (99903/500000)⟩, ⟨346, true, (69227/500000)⟩, ⟨179, true, (107749/1000000)⟩, ⟨157, true, (197317/1000000)⟩, ⟨147, true, (174739/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [10, 70, 37, 39, 79, 16, 48], ⟨47, true, (182567/1000000)⟩⟩, ⟨.polynomial 54, [1, 71, 37, 40, 80, 41, 49], ⟨67, true, (150269/1000000)⟩⟩, ⟨.polynomial 64, [25, 82, 23, 6, 41, 69, 59], ⟨146, true, (201073/1000000)⟩⟩, ⟨.polynomial 71, [26, 36, 43, 40, 74, 10, 29], ⟨156, true, (34157/125000)⟩⟩, ⟨.polynomial 65, [22, 9, 27, 77, 16, 36, 54], ⟨379, true, (1913/10000)⟩⟩, ⟨.polynomial 72, [47, 27, 57], ⟨12, true, (29723/250000)⟩⟩, ⟨.polynomial 55, [8, 86, 81], ⟨24, true, (472217/1000000)⟩⟩, ⟨.polynomial 19, [8, 85, 80], ⟨29, true, (347693/1000000)⟩⟩]
def state40 : List Endpoint := [⟨29, true, (347693/1000000)⟩, ⟨24, true, (472217/1000000)⟩, ⟨12, true, (29723/250000)⟩, ⟨379, true, (1913/10000)⟩, ⟨156, true, (34157/125000)⟩, ⟨146, true, (201073/1000000)⟩, ⟨67, true, (150269/1000000)⟩, ⟨47, true, (182567/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [87, 17, 14], ⟨15, true, (451441/1000000)⟩⟩, ⟨.polynomial 56, [18, 7, 72], ⟨16, true, (404393/1000000)⟩⟩, ⟨.polynomial 24, [21, 84, 81], ⟨235, true, (96483/250000)⟩⟩, ⟨.polynomial 25, [19, 45, 74], ⟨126, true, (107171/250000)⟩⟩, ⟨.polynomial 68, [16, 52, 9], ⟨134, true, (90497/125000)⟩⟩, ⟨.polynomial 28, [84, 16, 49], ⟨357, true, (113973/250000)⟩⟩, ⟨.polynomial 30, [84, 17, 77], ⟨136, true, (192903/500000)⟩⟩, ⟨.polynomial 59, [85, 10, 20], ⟨139, true, (392049/1000000)⟩⟩]
def state41 : List Endpoint := [⟨139, true, (392049/1000000)⟩, ⟨136, true, (192903/500000)⟩, ⟨357, true, (113973/250000)⟩, ⟨134, true, (90497/125000)⟩, ⟨126, true, (107171/250000)⟩, ⟨235, true, (96483/250000)⟩, ⟨16, true, (404393/1000000)⟩, ⟨15, true, (451441/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 31, [5, 69], ⟨234, true, (211577/1000000)⟩⟩, ⟨.polynomial 33, [8], ⟨13, true, (451441/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨145, false, (34503/125000)⟩⟩, ⟨.polynomial 74, [42], ⟨345, false, (29633/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [81, 95, 100, 22, 2, 32, 69], ⟨136, false, (60547/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 94, 99, 22, 31, 97, 86], ⟨457, true, (157001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 26, 102, 52, 101, 8, 0], ⟨567, true, (20531/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [81, 27, 103, 53, 43, 38, 88], ⟨569, true, (16691/100000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (16691/100000)⟩, ⟨567, true, (20531/125000)⟩, ⟨457, true, (157001/1000000)⟩, ⟨136, false, (60547/125000)⟩, ⟨345, false, (29633/125000)⟩, ⟨145, false, (34503/125000)⟩, ⟨13, true, (451441/1000000)⟩, ⟨234, true, (211577/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨569, true, (16691/100000)⟩, ⟨567, true, (20531/125000)⟩, ⟨457, true, (157001/1000000)⟩, ⟨136, false, (60547/125000)⟩, ⟨345, false, (29633/125000)⟩, ⟨145, false, (34503/125000)⟩, ⟨13, true, (451441/1000000)⟩, ⟨234, true, (211577/1000000)⟩, ⟨139, true, (392049/1000000)⟩, ⟨136, true, (192903/500000)⟩, ⟨134, true, (90497/125000)⟩, ⟨126, true, (107171/250000)⟩, ⟨235, true, (96483/250000)⟩, ⟨16, true, (404393/1000000)⟩, ⟨15, true, (451441/1000000)⟩, ⟨29, true, (347693/1000000)⟩, ⟨24, true, (472217/1000000)⟩, ⟨12, true, (29723/250000)⟩, ⟨379, true, (1913/10000)⟩, ⟨156, true, (34157/125000)⟩, ⟨146, true, (201073/1000000)⟩, ⟨67, true, (150269/1000000)⟩, ⟨47, true, (182567/1000000)⟩, ⟨56, true, (120167/500000)⟩, ⟨26, true, (286217/1000000)⟩, ⟨367, true, (99903/500000)⟩, ⟨346, true, (69227/500000)⟩, ⟨179, true, (107749/1000000)⟩, ⟨157, true, (197317/1000000)⟩, ⟨17, true, (40281/250000)⟩, ⟨123, true, (139019/500000)⟩, ⟨478, true, (333093/1000000)⟩, ⟨59, true, (342367/1000000)⟩, ⟨135, true, (95367/125000)⟩, ⟨357, false, (1443/2500)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 36, 37, 44, 47, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 28, 29, 68, 24, 63, 11], ⟨267, true, (206349/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 29, 30, 69, 70, 57, 21], ⟨467, true, (109429/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [37, 54, 23, 31, 34, 55, 2], ⟨579, true, (39417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [41, 23, 12, 29, 41], ⟨346, false, (54067/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [41, 23, 13, 64, 50, 18], ⟨56, false, (170441/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [42, 24, 14, 65, 17, 35], ⟨236, true, (40263/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [43, 25, 15, 66, 43], ⟨356, false, (208991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [44, 26, 16, 67, 11, 12], ⟨456, false, (141081/1000000)⟩⟩]
def state43 : List Endpoint := [⟨456, false, (141081/1000000)⟩, ⟨356, false, (208991/1000000)⟩, ⟨236, true, (40263/200000)⟩, ⟨56, false, (170441/500000)⟩, ⟨346, false, (54067/200000)⟩, ⟨579, true, (39417/250000)⟩, ⟨467, true, (109429/1000000)⟩, ⟨267, true, (206349/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [45, 27, 17, 68, 45], ⟨156, false, (389247/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [43, 10, 34, 69, 70, 64, 40], ⟨468, true, (32921/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [44, 11, 35, 70, 18, 63, 37], ⟨169, true, (180473/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 63, 36, 70, 17, 24], ⟨17, true, (164319/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [15, 64, 37, 71, 24, 51, 75], ⟨257, false, (409807/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [16, 65, 38, 72, 43, 24], ⟨127, true, (13569/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [17, 66, 39, 73, 52, 10], ⟨347, false, (579949/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [18, 67, 40, 74, 52, 8], ⟨357, false, (8982/15625)⟩⟩]
def state44 : List Endpoint := [⟨357, false, (8982/15625)⟩, ⟨347, false, (579949/1000000)⟩, ⟨127, true, (13569/100000)⟩, ⟨257, false, (409807/1000000)⟩, ⟨17, true, (164319/1000000)⟩, ⟨169, true, (180473/1000000)⟩, ⟨468, true, (32921/250000)⟩, ⟨156, false, (389247/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 68, 41, 75, 26, 36], ⟨147, true, (177609/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 69, 42, 76, 50, 36], ⟨157, true, (49737/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [21, 70, 43, 77, 26, 7], ⟨179, true, (109923/1000000)⟩⟩, ⟨.polynomial 36, [20, 71], ⟨135, true, (382049/500000)⟩⟩, ⟨.polynomial 37, [42, 8, 3], ⟨14, true, (104899/200000)⟩⟩, ⟨.polynomial 60, [89, 9, 3], ⟨15, true, (456267/1000000)⟩⟩, ⟨.polynomial 38, [90, 89, 19], ⟨59, true, (85917/250000)⟩⟩, ⟨.polynomial 39, [11, 44, 75], ⟨16, true, (101897/250000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (101897/250000)⟩, ⟨59, true, (85917/250000)⟩, ⟨15, true, (456267/1000000)⟩, ⟨14, true, (104899/200000)⟩, ⟨135, true, (382049/500000)⟩, ⟨179, true, (109923/1000000)⟩, ⟨157, true, (49737/250000)⟩, ⟨147, true, (177609/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [18, 87, 84], ⟨235, true, (77463/200000)⟩⟩, ⟨.polynomial 75, [89, 36, 45], ⟨124, true, (722757/1000000)⟩⟩, ⟨.polynomial 76, [90, 25, 24], ⟨247, true, (204389/500000)⟩⟩, ⟨.polynomial 69, [13, 26, 79], ⟨126, true, (435039/1000000)⟩⟩, ⟨.polynomial 66, [54, 37, 48], ⟨134, true, (725333/1000000)⟩⟩, ⟨.polynomial 42, [89, 87, 29], ⟨359, true, (35291/100000)⟩⟩, ⟨.polynomial 61, [89, 48, 11], ⟨139, true, (394223/1000000)⟩⟩, ⟨.polynomial 43, [29, 21, 82], ⟨478, true, (334113/1000000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (334113/1000000)⟩, ⟨139, true, (394223/1000000)⟩, ⟨359, true, (35291/100000)⟩, ⟨134, true, (725333/1000000)⟩, ⟨126, true, (435039/1000000)⟩, ⟨247, true, (204389/500000)⟩, ⟨124, true, (722757/1000000)⟩, ⟨235, true, (77463/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨478, true, (334113/1000000)⟩, ⟨139, true, (394223/1000000)⟩, ⟨359, true, (35291/100000)⟩, ⟨134, true, (725333/1000000)⟩, ⟨126, true, (435039/1000000)⟩, ⟨247, true, (204389/500000)⟩, ⟨124, true, (722757/1000000)⟩, ⟨235, true, (77463/200000)⟩, ⟨16, true, (101897/250000)⟩, ⟨59, true, (85917/250000)⟩, ⟨15, true, (456267/1000000)⟩, ⟨14, true, (104899/200000)⟩, ⟨135, true, (382049/500000)⟩, ⟨357, false, (8982/15625)⟩, ⟨347, false, (579949/1000000)⟩, ⟨257, false, (409807/1000000)⟩, ⟨169, true, (180473/1000000)⟩, ⟨156, false, (389247/1000000)⟩, ⟨456, false, (141081/1000000)⟩, ⟨56, false, (170441/500000)⟩, ⟨579, true, (39417/250000)⟩, ⟨467, true, (109429/1000000)⟩, ⟨267, true, (206349/1000000)⟩, ⟨567, true, (20531/125000)⟩, ⟨457, true, (157001/1000000)⟩, ⟨136, false, (60547/125000)⟩, ⟨13, true, (451441/1000000)⟩, ⟨234, true, (211577/1000000)⟩, ⟨136, true, (192903/500000)⟩, ⟨29, true, (347693/1000000)⟩, ⟨24, true, (472217/1000000)⟩, ⟨12, true, (29723/250000)⟩, ⟨156, true, (34157/125000)⟩, ⟨146, true, (201073/1000000)⟩, ⟨56, true, (120167/500000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨234, false, (65352709539/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨35, true, (694667/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 23, 24, 27, 29, 30, 31, 33, 34, 35, 38, 39, 41, 47, 48, 49, 51, 52, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 44, [71, 12, 26, 7, 46], ⟨123, true, (28329/100000)⟩⟩, ⟨.polynomial 77, [0, 61, 66, 4, 44], ⟨138, true, (89707/500000)⟩⟩, ⟨.polynomial 46, [9, 30, 1, 61, 39], ⟨236, true, (50623/250000)⟩⟩, ⟨.polynomial 62, [33, 60, 14, 67, 44], ⟨45, true, (124683/500000)⟩⟩, ⟨.polynomial 47, [30, 56, 12, 62, 29], ⟨17, true, (164933/1000000)⟩⟩, ⟨.polynomial 70, [4, 57, 9, 63, 30], ⟨127, true, (68959/500000)⟩⟩, ⟨.polynomial 7, [9, 58, 64, 39, 31], ⟨147, true, (177869/1000000)⟩⟩, ⟨.polynomial 49, [19, 59, 65, 39, 32], ⟨157, true, (199171/1000000)⟩⟩]
def state47 : List Endpoint := [⟨157, true, (199171/1000000)⟩, ⟨147, true, (177869/1000000)⟩, ⟨127, true, (68959/500000)⟩, ⟨17, true, (164933/1000000)⟩, ⟨45, true, (124683/500000)⟩, ⟨236, true, (50623/250000)⟩, ⟨138, true, (89707/500000)⟩, ⟨123, true, (28329/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [66, 24, 9, 60, 33], ⟨179, true, (110341/1000000)⟩⟩, ⟨.polynomial 67, [68, 42, 37, 65, 26], ⟨346, true, (70109/500000)⟩⟩, ⟨.polynomial 10, [38, 77, 62, 80, 68, 44, 54], ⟨367, true, (200787/1000000)⟩⟩, ⟨.polynomial 78, [37, 74, 39, 41, 19, 38, 52], ⟨36, true, (90527/250000)⟩⟩, ⟨.polynomial 79, [69, 73, 65, 17, 66, 6, 27], ⟨149, true, (39117/250000)⟩⟩, ⟨.polynomial 50, [43, 41, 76, 39, 81, 12, 51], ⟨26, true, (146121/500000)⟩⟩, ⟨.polynomial 51, [75, 40, 80, 13, 43, 72, 50], ⟨27, true, (20533/125000)⟩⟩, ⟨.polynomial 52, [11, 43, 71, 41, 83, 27, 53], ⟨56, true, (244107/1000000)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (244107/1000000)⟩, ⟨27, true, (20533/125000)⟩, ⟨26, true, (146121/500000)⟩, ⟨149, true, (39117/250000)⟩, ⟨36, true, (90527/250000)⟩, ⟨367, true, (200787/1000000)⟩, ⟨346, true, (70109/500000)⟩, ⟨179, true, (110341/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [12, 74, 40, 42, 83, 19, 53], ⟨47, true, (7443/40000)⟩⟩, ⟨.polynomial 54, [1, 75, 40, 43, 84, 45, 54], ⟨67, true, (30581/200000)⟩⟩, ⟨.polynomial 64, [30, 86, 28, 8, 44, 74, 64], ⟨146, true, (203929/1000000)⟩⟩, ⟨.polynomial 71, [31, 40, 47, 43, 78, 12, 33], ⟨156, true, (277141/1000000)⟩⟩, ⟨.polynomial 80, [50, 12, 26, 87, 51, 44, 65], ⟨257, true, (255313/1000000)⟩⟩, ⟨.polynomial 65, [28, 12, 33, 82, 20, 41, 60], ⟨379, true, (97271/500000)⟩⟩, ⟨.polynomial 72, [52, 33, 63], ⟨12, true, (69749/500000)⟩⟩, ⟨.polynomial 55, [9, 91, 86], ⟨24, true, (239121/500000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (239121/500000)⟩, ⟨12, true, (69749/500000)⟩, ⟨379, true, (97271/500000)⟩, ⟨257, true, (255313/1000000)⟩, ⟨156, true, (277141/1000000)⟩, ⟨146, true, (203929/1000000)⟩, ⟨67, true, (30581/200000)⟩, ⟨47, true, (7443/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [9, 90, 85], ⟨29, true, (43783/125000)⟩⟩, ⟨.polynomial 81, [13, 9, 84], ⟨35, true, (139843/200000)⟩⟩, ⟨.polynomial 81, [72, 10, 85], ⟨36, false, (265473/500000)⟩⟩, ⟨.polynomial 82, [95, 46, 45], ⟨45, false, (388963/1000000)⟩⟩, ⟨.polynomial 22, [95, 23, 20], ⟨15, true, (28569/62500)⟩⟩, ⟨.polynomial 56, [24, 11, 81], ⟨16, true, (205419/500000)⟩⟩, ⟨.polynomial 24, [27, 92, 89], ⟨235, true, (97123/250000)⟩⟩, ⟨.polynomial 25, [25, 53, 83], ⟨126, true, (437267/1000000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (437267/1000000)⟩, ⟨235, true, (97123/250000)⟩, ⟨16, true, (205419/500000)⟩, ⟨15, true, (28569/62500)⟩, ⟨45, false, (388963/1000000)⟩, ⟨36, false, (265473/500000)⟩, ⟨35, true, (139843/200000)⟩, ⟨29, true, (43783/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨126, true, (437267/1000000)⟩, ⟨235, true, (97123/250000)⟩, ⟨16, true, (205419/500000)⟩, ⟨15, true, (28569/62500)⟩, ⟨45, false, (388963/1000000)⟩, ⟨36, false, (265473/500000)⟩, ⟨35, true, (139843/200000)⟩, ⟨29, true, (43783/125000)⟩, ⟨24, true, (239121/500000)⟩, ⟨12, true, (69749/500000)⟩, ⟨379, true, (97271/500000)⟩, ⟨257, true, (255313/1000000)⟩, ⟨156, true, (277141/1000000)⟩, ⟨146, true, (203929/1000000)⟩, ⟨67, true, (30581/200000)⟩, ⟨47, true, (7443/40000)⟩, ⟨56, true, (244107/1000000)⟩, ⟨27, true, (20533/125000)⟩, ⟨26, true, (146121/500000)⟩, ⟨149, true, (39117/250000)⟩, ⟨36, true, (90527/250000)⟩, ⟨367, true, (200787/1000000)⟩, ⟨346, true, (70109/500000)⟩, ⟨179, true, (110341/1000000)⟩, ⟨157, true, (199171/1000000)⟩, ⟨17, true, (164933/1000000)⟩, ⟨45, true, (124683/500000)⟩, ⟨138, true, (89707/500000)⟩, ⟨123, true, (28329/100000)⟩, ⟨478, true, (334113/1000000)⟩, ⟨359, true, (35291/100000)⟩, ⟨59, true, (85917/250000)⟩, ⟨135, true, (382049/500000)⟩, ⟨357, false, (8982/15625)⟩, ⟨567, true, (20531/125000)⟩, ⟨136, true, (192903/500000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨245, false, (57770609759/125000000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 34, 41, 44, 45, 55, 60, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 68, [22, 35, 13], ⟨134, true, (729953/1000000)⟩⟩, ⟨.polynomial 28, [60, 22, 35], ⟨357, true, (91607/200000)⟩⟩, ⟨.polynomial 30, [60, 23, 54], ⟨136, true, (386787/1000000)⟩⟩, ⟨.polynomial 59, [61, 13, 26], ⟨139, true, (397883/1000000)⟩⟩, ⟨.polynomial 31, [5, 47], ⟨234, true, (212981/1000000)⟩⟩, ⟨.polynomial 33, [8], ⟨13, true, (28569/62500)⟩⟩, ⟨.polynomial 73, [5], ⟨145, false, (270047/1000000)⟩⟩, ⟨.polynomial 74, [39], ⟨345, false, (117951/500000)⟩⟩]
def state51 : List Endpoint := [⟨345, false, (117951/500000)⟩, ⟨145, false, (270047/1000000)⟩, ⟨13, true, (28569/62500)⟩, ⟨234, true, (212981/1000000)⟩, ⟨139, true, (397883/1000000)⟩, ⟨136, true, (386787/1000000)⟩, ⟨357, true, (91607/200000)⟩, ⟨134, true, (729953/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 69, 74, 25, 34, 72, 62], ⟨457, true, (2469/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 31, 77, 29, 76, 7, 0], ⟨567, true, (82761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [57, 32, 78, 30, 41, 40, 64], ⟨569, true, (167829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 70, 27, 31, 5, 49], ⟨136, false, (240987/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 36, 37, 79, 30, 74, 12], ⟨267, true, (210201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 37, 38, 80, 81, 69, 26], ⟨467, true, (109863/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [50, 66, 28, 39, 45, 67, 3], ⟨579, true, (158689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 28, 15, 78, 80, 75, 42], ⟨368, true, (819/8000)⟩⟩]
def state52 : List Endpoint := [⟨368, true, (819/8000)⟩, ⟨579, true, (158689/1000000)⟩, ⟨467, true, (109863/1000000)⟩, ⟨267, true, (210201/1000000)⟩, ⟨136, false, (240987/500000)⟩, ⟨569, true, (167829/1000000)⟩, ⟨567, true, (82761/500000)⟩, ⟨457, true, (2469/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [55, 29, 13, 38, 55], ⟨346, false, (133249/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [55, 29, 14, 76, 63, 20], ⟨56, false, (169647/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [56, 30, 15, 77, 19, 46], ⟨236, true, (101727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [57, 31, 16, 78, 57], ⟨356, false, (1633/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [58, 32, 17, 79, 12, 13], ⟨456, false, (138819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [59, 33, 18, 80, 59], ⟨156, false, (194133/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [55, 12, 43, 81, 82, 77, 51], ⟨468, true, (132007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [56, 13, 44, 82, 19, 76, 46], ⟨169, true, (183593/1000000)⟩⟩]
def state53 : List Endpoint := [⟨169, true, (183593/1000000)⟩, ⟨468, true, (132007/1000000)⟩, ⟨156, false, (194133/500000)⟩, ⟨456, false, (138819/1000000)⟩, ⟨356, false, (1633/8000)⟩, ⟨236, true, (101727/500000)⟩, ⟨56, false, (169647/500000)⟩, ⟨346, false, (133249/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 76, 45, 82, 18, 26], ⟨17, true, (6699/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [13, 77, 46, 83, 26, 65, 87], ⟨257, false, (6364/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [14, 78, 47, 84, 54, 26], ⟨127, true, (34759/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [15, 79, 48, 85, 66, 10], ⟨347, false, (577827/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [16, 80, 49, 86, 66, 8], ⟨357, false, (17889/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 81, 50, 87, 28, 42], ⟨147, true, (90099/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 82, 51, 88, 62, 42], ⟨157, true, (200913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [19, 83, 52, 89, 27, 7], ⟨179, true, (112199/1000000)⟩⟩]
def state54 : List Endpoint := [⟨179, true, (112199/1000000)⟩, ⟨157, true, (200913/1000000)⟩, ⟨147, true, (90099/500000)⟩, ⟨357, false, (17889/31250)⟩, ⟨347, false, (577827/1000000)⟩, ⟨127, true, (34759/250000)⟩, ⟨257, false, (6364/15625)⟩, ⟨17, true, (6699/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 36, [22, 84], ⟨135, true, (191343/250000)⟩⟩, ⟨.polynomial 37, [48, 8, 3], ⟨14, true, (133437/250000)⟩⟩, ⟨.polynomial 60, [101, 9, 3], ⟨15, true, (115347/250000)⟩⟩, ⟨.polynomial 38, [102, 101, 20], ⟨59, true, (344689/1000000)⟩⟩, ⟨.polynomial 39, [11, 50, 88], ⟨16, true, (20669/50000)⟩⟩, ⟨.polynomial 40, [18, 99, 96], ⟨235, true, (194727/500000)⟩⟩, ⟨.polynomial 75, [101, 38, 51], ⟨124, true, (183549/250000)⟩⟩, ⟨.polynomial 76, [102, 26, 25], ⟨247, true, (51633/125000)⟩⟩]
def state55 : List Endpoint := [⟨247, true, (51633/125000)⟩, ⟨124, true, (183549/250000)⟩, ⟨235, true, (194727/500000)⟩, ⟨16, true, (20669/50000)⟩, ⟨59, true, (344689/1000000)⟩, ⟨15, true, (115347/250000)⟩, ⟨14, true, (133437/250000)⟩, ⟨135, true, (191343/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨247, true, (51633/125000)⟩, ⟨124, true, (183549/250000)⟩, ⟨235, true, (194727/500000)⟩, ⟨16, true, (20669/50000)⟩, ⟨59, true, (344689/1000000)⟩, ⟨15, true, (115347/250000)⟩, ⟨14, true, (133437/250000)⟩, ⟨135, true, (191343/250000)⟩, ⟨179, true, (112199/1000000)⟩, ⟨157, true, (200913/1000000)⟩, ⟨357, false, (17889/31250)⟩, ⟨347, false, (577827/1000000)⟩, ⟨127, true, (34759/250000)⟩, ⟨257, false, (6364/15625)⟩, ⟨169, true, (183593/1000000)⟩, ⟨468, true, (132007/1000000)⟩, ⟨156, false, (194133/500000)⟩, ⟨456, false, (138819/1000000)⟩, ⟨56, false, (169647/500000)⟩, ⟨368, true, (819/8000)⟩, ⟨579, true, (158689/1000000)⟩, ⟨467, true, (109863/1000000)⟩, ⟨267, true, (210201/1000000)⟩, ⟨136, false, (240987/500000)⟩, ⟨567, true, (82761/500000)⟩, ⟨457, true, (2469/15625)⟩, ⟨13, true, (28569/62500)⟩, ⟨234, true, (212981/1000000)⟩, ⟨136, true, (386787/1000000)⟩, ⟨45, false, (388963/1000000)⟩, ⟨36, false, (265473/500000)⟩, ⟨35, true, (139843/200000)⟩, ⟨29, true, (43783/125000)⟩, ⟨24, true, (239121/500000)⟩, ⟨12, true, (69749/500000)⟩, ⟨379, true, (97271/500000)⟩, ⟨257, true, (255313/1000000)⟩, ⟨156, true, (277141/1000000)⟩, ⟨146, true, (203929/1000000)⟩, ⟨56, true, (244107/1000000)⟩, ⟨26, true, (146121/500000)⟩, ⟨149, true, (39117/250000)⟩, ⟨367, true, (200787/1000000)⟩, ⟨346, true, (70109/500000)⟩, ⟨16, false, (271383/500000)⟩, ⟨139, false, (19150763717/31250000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨134, false, (428607/500000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (71393/500000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 25, 26, 27, 28, 30, 31, 34, 35, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 58, 59, 61, 62, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 83, [36, 12, 9], ⟨125, true, (297631/500000)⟩⟩, ⟨.polynomial 69, [13, 23, 60], ⟨126, true, (442237/1000000)⟩⟩, ⟨.polynomial 66, [45, 30, 40], ⟨134, true, (365467/500000)⟩⟩, ⟨.polynomial 41, [69, 45, 27], ⟨357, true, (459309/1000000)⟩⟩, ⟨.polynomial 61, [69, 39, 12], ⟨139, true, (399741/1000000)⟩⟩, ⟨.polynomial 43, [26, 20, 63], ⟨478, true, (33487/100000)⟩⟩, ⟨.polynomial 84, [39, 5, 40, 77, 56], ⟨25, true, (377501/1000000)⟩⟩, ⟨.polynomial 44, [84, 14, 33, 9, 60], ⟨123, true, (287079/1000000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (287079/1000000)⟩, ⟨25, true, (377501/1000000)⟩, ⟨478, true, (33487/100000)⟩, ⟨139, true, (399741/1000000)⟩, ⟨357, true, (459309/1000000)⟩, ⟨134, true, (365467/500000)⟩, ⟨126, true, (442237/1000000)⟩, ⟨125, true, (297631/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [39, 73, 34, 4, 54], ⟨37, true, (39597/125000)⟩⟩, ⟨.polynomial 85, [35, 28, 85, 37, 39], ⟨138, true, (90691/500000)⟩⟩, ⟨.polynomial 46, [12, 38, 2, 76, 56], ⟨236, true, (204289/1000000)⟩⟩, ⟨.polynomial 62, [44, 75, 17, 82, 61], ⟨45, true, (253381/1000000)⟩⟩, ⟨.polynomial 86, [83, 53, 13, 73, 61], ⟨145, true, (71997/500000)⟩⟩, ⟨.polynomial 87, [6, 74, 17, 84, 42], ⟨259, true, (168751/500000)⟩⟩, ⟨.polynomial 47, [40, 73, 17, 79, 37], ⟨17, true, (33593/200000)⟩⟩, ⟨.polynomial 70, [7, 74, 13, 80, 38], ⟨127, true, (70363/500000)⟩⟩]
def state57 : List Endpoint := [⟨127, true, (70363/500000)⟩, ⟨17, true, (33593/200000)⟩, ⟨259, true, (168751/500000)⟩, ⟨145, true, (71997/500000)⟩, ⟨45, true, (253381/1000000)⟩, ⟨236, true, (204289/1000000)⟩, ⟨138, true, (90691/500000)⟩, ⟨37, true, (39597/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 7, [13, 75, 81, 54, 39], ⟨147, true, (180387/1000000)⟩⟩, ⟨.polynomial 49, [24, 76, 82, 54, 40], ⟨157, true, (201159/1000000)⟩⟩, ⟨.polynomial 63, [83, 32, 13, 77, 41], ⟨179, true, (56279/500000)⟩⟩, ⟨.polynomial 67, [85, 57, 47, 82, 35], ⟨346, true, (35373/250000)⟩⟩, ⟨.polynomial 10, [48, 94, 79, 51, 85, 59, 71], ⟨367, true, (202201/1000000)⟩⟩, ⟨.polynomial 11, [92, 24, 8, 61, 20, 96, 71], ⟨56, true, (49643/200000)⟩⟩, ⟨.polynomial 78, [48, 92, 50, 55, 25, 49, 72], ⟨36, true, (46011/125000)⟩⟩, ⟨.polynomial 88, [19, 63, 97, 12, 14, 92, 76], ⟨267, true, (210457/1000000)⟩⟩]
def state58 : List Endpoint := [⟨267, true, (210457/1000000)⟩, ⟨36, true, (46011/125000)⟩, ⟨56, true, (49643/200000)⟩, ⟨367, true, (202201/1000000)⟩, ⟨346, true, (35373/250000)⟩, ⟨179, true, (56279/500000)⟩, ⟨157, true, (201159/1000000)⟩, ⟨147, true, (180387/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 79, [11, 92, 84, 24, 85, 8, 37], ⟨149, true, (4979/31250)⟩⟩, ⟨.polynomial 50, [58, 53, 95, 51, 100, 17, 72], ⟨26, true, (148263/500000)⟩⟩, ⟨.polynomial 51, [94, 52, 99, 18, 58, 91, 71], ⟨27, true, (166089/1000000)⟩⟩, ⟨.polynomial 53, [15, 92, 52, 53, 101, 24, 73], ⟨47, true, (23583/125000)⟩⟩, ⟨.polynomial 54, [6, 93, 52, 54, 102, 56, 74], ⟨67, true, (155193/1000000)⟩⟩, ⟨.polynomial 64, [36, 104, 34, 9, 55, 92, 82], ⟨146, true, (206177/1000000)⟩⟩, ⟨.polynomial 71, [37, 51, 58, 55, 96, 13, 41], ⟨156, true, (280327/1000000)⟩⟩, ⟨.polynomial 80, [64, 13, 32, 105, 65, 56, 83], ⟨257, true, (132333/500000)⟩⟩]
def state59 : List Endpoint := [⟨257, true, (132333/500000)⟩, ⟨156, true, (280327/1000000)⟩, ⟨146, true, (206177/1000000)⟩, ⟨67, true, (155193/1000000)⟩, ⟨47, true, (23583/125000)⟩, ⟨27, true, (166089/1000000)⟩, ⟨26, true, (148263/500000)⟩, ⟨149, true, (4979/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨257, true, (132333/500000)⟩, ⟨156, true, (280327/1000000)⟩, ⟨146, true, (206177/1000000)⟩, ⟨67, true, (155193/1000000)⟩, ⟨47, true, (23583/125000)⟩, ⟨27, true, (166089/1000000)⟩, ⟨26, true, (148263/500000)⟩, ⟨149, true, (4979/31250)⟩, ⟨267, true, (210457/1000000)⟩, ⟨36, true, (46011/125000)⟩, ⟨56, true, (49643/200000)⟩, ⟨367, true, (202201/1000000)⟩, ⟨346, true, (35373/250000)⟩, ⟨179, true, (56279/500000)⟩, ⟨157, true, (201159/1000000)⟩, ⟨147, true, (180387/1000000)⟩, ⟨127, true, (70363/500000)⟩, ⟨17, true, (33593/200000)⟩, ⟨259, true, (168751/500000)⟩, ⟨145, true, (71997/500000)⟩, ⟨45, true, (253381/1000000)⟩, ⟨236, true, (204289/1000000)⟩, ⟨138, true, (90691/500000)⟩, ⟨123, true, (287079/1000000)⟩, ⟨478, true, (33487/100000)⟩, ⟨235, true, (194727/500000)⟩, ⟨59, true, (344689/1000000)⟩, ⟨14, true, (133437/250000)⟩, ⟨135, true, (191343/250000)⟩, ⟨357, false, (17889/31250)⟩, ⟨456, false, (138819/1000000)⟩, ⟨56, false, (169647/500000)⟩, ⟨579, true, (158689/1000000)⟩, ⟨467, true, (109863/1000000)⟩, ⟨567, true, (82761/500000)⟩, ⟨136, true, (386787/1000000)⟩, ⟨24, true, (239121/500000)⟩, ⟨16, false, (271383/500000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨12, false, (43459254449/125000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 34, 36, 38, 39, 42, 49, 50, 52, 53, 56, 60, 65, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [25, 13, 28, 58, 23, 32, 39], ⟨379, true, (19713/100000)⟩⟩, ⟨.polynomial 72, [37, 28, 42], ⟨12, true, (19347/125000)⟩⟩, ⟨.polynomial 55, [8, 67, 62], ⟨24, true, (241263/500000)⟩⟩, ⟨.polynomial 81, [12, 13, 59], ⟨35, true, (709303/1000000)⟩⟩, ⟨.polynomial 81, [48, 14, 60], ⟨36, false, (263419/500000)⟩⟩, ⟨.polynomial 82, [70, 36, 35], ⟨45, false, (385113/1000000)⟩⟩, ⟨.polynomial 22, [70, 23, 20], ⟨15, true, (115531/250000)⟩⟩, ⟨.polynomial 56, [24, 10, 57], ⟨16, true, (208079/500000)⟩⟩]
def state60 : List Endpoint := [⟨16, true, (208079/500000)⟩, ⟨15, true, (115531/250000)⟩, ⟨45, false, (385113/1000000)⟩, ⟨36, false, (263419/500000)⟩, ⟨35, true, (709303/1000000)⟩, ⟨24, true, (241263/500000)⟩, ⟨12, true, (19347/125000)⟩, ⟨379, true, (19713/100000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 24, [29, 67, 64], ⟨235, true, (390289/1000000)⟩⟩, ⟨.polynomial 25, [25, 17, 59], ⟨126, true, (444183/1000000)⟩⟩, ⟨.polynomial 68, [22, 45, 12], ⟨134, true, (91807/125000)⟩⟩, ⟨.polynomial 27, [23, 22, 44], ⟨347, true, (113389/250000)⟩⟩, ⟨.polynomial 28, [68, 23, 46], ⟨357, true, (460723/1000000)⟩⟩, ⟨.polynomial 30, [68, 24, 63], ⟨136, true, (388201/1000000)⟩⟩, ⟨.polynomial 59, [69, 13, 27], ⟨139, true, (6292/15625)⟩⟩, ⟨.polynomial 33, [8], ⟨13, true, (115531/250000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (115531/250000)⟩, ⟨139, true, (6292/15625)⟩, ⟨136, true, (388201/1000000)⟩, ⟨357, true, (460723/1000000)⟩, ⟨347, true, (113389/250000)⟩, ⟨134, true, (91807/125000)⟩, ⟨126, true, (444183/1000000)⟩, ⟨235, true, (390289/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 73, [35], ⟨134, false, (428003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [65, 77, 82, 23, 43, 35, 69], ⟨569, true, (84349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [64, 76, 81, 23, 38, 79, 70], ⟨457, true, (79389/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 31, 84, 28, 83, 6, 0], ⟨567, true, (83341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [64, 76, 30, 29, 4, 58], ⟨136, false, (29833/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 35, 38, 85, 27, 80, 11], ⟨267, true, (53327/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 36, 39, 86, 87, 76, 24], ⟨467, true, (22041/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [60, 73, 26, 40, 49, 74, 5], ⟨579, true, (159551/1000000)⟩⟩]
def state62 : List Endpoint := [⟨579, true, (159551/1000000)⟩, ⟨467, true, (22041/200000)⟩, ⟨267, true, (53327/250000)⟩, ⟨136, false, (29833/62500)⟩, ⟨567, true, (83341/500000)⟩, ⟨457, true, (79389/500000)⟩, ⟨569, true, (84349/500000)⟩, ⟨134, false, (428003/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,1, false⟩, [65, 26, 14, 84, 71, 67], ⟨16, false, (542413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 27, 15, 85, 87, 82, 47], ⟨368, true, (25647/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 28, 12, 38, 9], ⟨346, false, (65407/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 42, 82, 15, 94, 24, 25], ⟨27, true, (168051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [66, 29, 14, 84, 19, 51], ⟨236, true, (205297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [67, 30, 15, 85, 67], ⟨356, false, (7981/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [68, 31, 16, 86, 68], ⟨156, false, (96713/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [60, 11, 42, 87, 88, 84, 55], ⟨468, true, (66147/500000)⟩⟩]
def state63 : List Endpoint := [⟨468, true, (66147/500000)⟩, ⟨156, false, (96713/250000)⟩, ⟨356, false, (7981/40000)⟩, ⟨236, true, (205297/1000000)⟩, ⟨27, true, (168051/1000000)⟩, ⟨346, false, (65407/250000)⟩, ⟨368, true, (25647/250000)⟩, ⟨16, false, (542413/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [61, 12, 43, 88, 17, 83, 45], ⟨169, true, (3727/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 83, 44, 88, 17, 25], ⟨17, true, (171119/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [13, 84, 45, 89, 25, 73, 93], ⟨257, false, (201491/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [14, 85, 46, 90, 58, 25], ⟨127, true, (5699/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [15, 86, 47, 91, 19, 9], ⟨347, false, (286711/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [16, 87, 48, 92, 75, 7], ⟨357, false, (284337/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 88, 49, 93, 27, 40], ⟨147, true, (183267/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 89, 50, 94, 67, 40], ⟨157, true, (101869/500000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (101869/500000)⟩, ⟨147, true, (183267/1000000)⟩, ⟨357, false, (284337/500000)⟩, ⟨347, false, (286711/500000)⟩, ⟨127, true, (5699/40000)⟩, ⟨257, false, (201491/500000)⟩, ⟨17, true, (171119/1000000)⟩, ⟨169, true, (3727/20000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨157, true, (101869/500000)⟩, ⟨147, true, (183267/1000000)⟩, ⟨357, false, (284337/500000)⟩, ⟨347, false, (286711/500000)⟩, ⟨127, true, (5699/40000)⟩, ⟨257, false, (201491/500000)⟩, ⟨17, true, (171119/1000000)⟩, ⟨169, true, (3727/20000)⟩, ⟨468, true, (66147/500000)⟩, ⟨156, false, (96713/250000)⟩, ⟨236, true, (205297/1000000)⟩, ⟨27, true, (168051/1000000)⟩, ⟨368, true, (25647/250000)⟩, ⟨16, false, (542413/1000000)⟩, ⟨579, true, (159551/1000000)⟩, ⟨467, true, (22041/200000)⟩, ⟨267, true, (53327/250000)⟩, ⟨136, false, (29833/62500)⟩, ⟨567, true, (83341/500000)⟩, ⟨457, true, (79389/500000)⟩, ⟨134, false, (428003/500000)⟩, ⟨13, true, (115531/250000)⟩, ⟨139, true, (6292/15625)⟩, ⟨136, true, (388201/1000000)⟩, ⟨126, true, (444183/1000000)⟩, ⟨45, false, (385113/1000000)⟩, ⟨36, false, (263419/500000)⟩, ⟨35, true, (709303/1000000)⟩, ⟨24, true, (241263/500000)⟩, ⟨12, true, (19347/125000)⟩, ⟨379, true, (19713/100000)⟩, ⟨257, true, (132333/500000)⟩, ⟨156, true, (280327/1000000)⟩, ⟨146, true, (206177/1000000)⟩, ⟨67, true, (155193/1000000)⟩, ⟨47, true, (23583/125000)⟩, ⟨26, true, (148263/500000)⟩, ⟨149, true, (4979/31250)⟩, ⟨56, true, (49643/200000)⟩, ⟨367, true, (202201/1000000)⟩, ⟨346, true, (35373/250000)⟩, ⟨145, true, (71997/500000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (5119965057/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 30, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 50, 51, 52, 59, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [17, 53, 39, 58, 22, 7], ⟨179, true, (28691/250000)⟩⟩, ⟨.polynomial 36, [19, 54], ⟨135, true, (191633/250000)⟩⟩, ⟨.polynomial 37, [37, 8, 3], ⟨14, true, (10861/20000)⟩⟩, ⟨.polynomial 60, [70, 9, 3], ⟨15, true, (467857/1000000)⟩⟩, ⟨.polynomial 38, [71, 70, 18], ⟨59, true, (345551/1000000)⟩⟩, ⟨.polynomial 39, [11, 39, 58], ⟨16, true, (26207/62500)⟩⟩, ⟨.polynomial 40, [16, 68, 65], ⟨235, true, (391297/1000000)⟩⟩, ⟨.polynomial 75, [70, 31, 40], ⟨124, true, (2323/3125)⟩⟩]
def state65 : List Endpoint := [⟨124, true, (2323/3125)⟩, ⟨235, true, (391297/1000000)⟩, ⟨16, true, (26207/62500)⟩, ⟨59, true, (345551/1000000)⟩, ⟨15, true, (467857/1000000)⟩, ⟨14, true, (10861/20000)⟩, ⟨135, true, (191633/250000)⟩, ⟨179, true, (28691/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 76, [71, 24, 23], ⟨247, true, (416513/1000000)⟩⟩, ⟨.polynomial 83, [40, 13, 9], ⟨125, true, (610879/1000000)⟩⟩, ⟨.polynomial 69, [14, 26, 63], ⟨126, true, (448783/1000000)⟩⟩, ⟨.polynomial 66, [51, 34, 44], ⟨134, true, (73587/100000)⟩⟩, ⟨.polynomial 41, [71, 51, 30], ⟨357, true, (461883/1000000)⟩⟩, ⟨.polynomial 61, [71, 43, 12], ⟨139, true, (202447/500000)⟩⟩, ⟨.polynomial 43, [29, 22, 66], ⟨478, true, (335499/1000000)⟩⟩, ⟨.polynomial 84, [43, 5, 44, 79, 60], ⟨25, true, (394239/1000000)⟩⟩]
def state66 : List Endpoint := [⟨25, true, (394239/1000000)⟩, ⟨478, true, (335499/1000000)⟩, ⟨139, true, (202447/500000)⟩, ⟨357, true, (461883/1000000)⟩, ⟨134, true, (73587/100000)⟩, ⟨126, true, (448783/1000000)⟩, ⟨125, true, (610879/1000000)⟩, ⟨247, true, (416513/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 44, [86, 14, 37, 9, 64], ⟨123, true, (290437/1000000)⟩⟩, ⟨.polynomial 45, [44, 75, 38, 4, 59], ⟨37, true, (80471/250000)⟩⟩, ⟨.polynomial 85, [39, 30, 87, 41, 44], ⟨138, true, (92151/500000)⟩⟩, ⟨.polynomial 46, [12, 42, 2, 78, 61], ⟨236, true, (206107/1000000)⟩⟩, ⟨.polynomial 62, [48, 61, 17, 84, 65], ⟨45, true, (128901/500000)⟩⟩, ⟨.polynomial 86, [85, 58, 13, 76, 65], ⟨145, true, (146117/1000000)⟩⟩, ⟨.polynomial 87, [6, 77, 17, 86, 47], ⟨259, true, (172771/500000)⟩⟩, ⟨.polynomial 47, [44, 76, 17, 81, 40], ⟨17, true, (85867/500000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (85867/500000)⟩, ⟨259, true, (172771/500000)⟩, ⟨145, true, (146117/1000000)⟩, ⟨45, true, (128901/500000)⟩, ⟨236, true, (206107/1000000)⟩, ⟨138, true, (92151/500000)⟩, ⟨37, true, (80471/250000)⟩, ⟨123, true, (290437/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 70, [7, 77, 13, 82, 41], ⟨127, true, (5761/40000)⟩⟩, ⟨.polynomial 7, [13, 78, 83, 58, 42], ⟨147, true, (183543/1000000)⟩⟩, ⟨.polynomial 49, [24, 79, 84, 58, 43], ⟨157, true, (50991/250000)⟩⟩, ⟨.polynomial 63, [85, 34, 13, 80, 44], ⟨179, true, (57597/500000)⟩⟩, ⟨.polynomial 67, [87, 61, 51, 85, 37], ⟨346, true, (142889/1000000)⟩⟩, ⟨.polynomial 10, [52, 96, 82, 56, 87, 67, 75], ⟨367, true, (102287/500000)⟩⟩, ⟨.polynomial 11, [94, 24, 8, 66, 20, 98, 75], ⟨56, true, (126647/500000)⟩⟩, ⟨.polynomial 88, [18, 67, 98, 11, 13, 93, 79], ⟨267, true, (42869/200000)⟩⟩]
def state68 : List Endpoint := [⟨267, true, (42869/200000)⟩, ⟨56, true, (126647/500000)⟩, ⟨367, true, (102287/500000)⟩, ⟨346, true, (142889/1000000)⟩, ⟨179, true, (57597/500000)⟩, ⟨157, true, (50991/250000)⟩, ⟨147, true, (183543/1000000)⟩, ⟨127, true, (5761/40000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨267, true, (42869/200000)⟩, ⟨56, true, (126647/500000)⟩, ⟨367, true, (102287/500000)⟩, ⟨346, true, (142889/1000000)⟩, ⟨179, true, (57597/500000)⟩, ⟨157, true, (50991/250000)⟩, ⟨147, true, (183543/1000000)⟩, ⟨127, true, (5761/40000)⟩, ⟨17, true, (85867/500000)⟩, ⟨259, true, (172771/500000)⟩, ⟨145, true, (146117/1000000)⟩, ⟨45, true, (128901/500000)⟩, ⟨236, true, (206107/1000000)⟩, ⟨138, true, (92151/500000)⟩, ⟨123, true, (290437/1000000)⟩, ⟨478, true, (335499/1000000)⟩, ⟨134, true, (73587/100000)⟩, ⟨126, true, (448783/1000000)⟩, ⟨247, true, (416513/1000000)⟩, ⟨124, true, (2323/3125)⟩, ⟨235, true, (391297/1000000)⟩, ⟨59, true, (345551/1000000)⟩, ⟨15, true, (467857/1000000)⟩, ⟨14, true, (10861/20000)⟩, ⟨135, true, (191633/250000)⟩, ⟨357, false, (284337/500000)⟩, ⟨347, false, (286711/500000)⟩, ⟨257, false, (201491/500000)⟩, ⟨27, true, (168051/1000000)⟩, ⟨16, false, (542413/1000000)⟩, ⟨579, true, (159551/1000000)⟩, ⟨467, true, (22041/200000)⟩, ⟨567, true, (83341/500000)⟩, ⟨457, true, (79389/500000)⟩, ⟨134, false, (428003/500000)⟩, ⟨13, true, (115531/250000)⟩, ⟨136, true, (388201/1000000)⟩, ⟨24, true, (241263/500000)⟩, ⟨12, true, (19347/125000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨14, false, (352379/500000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨34, false, (792731896941/1000000000000)⟩, ⟨29, false, (12243093789/25000000000)⟩, ⟨24, false, (152400739707/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 23, 24, 25, 27, 28, 29, 30, 34, 35, 37, 43, 45, 46, 47, 50, 51, 52, 53, 55, 60, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 79, [10, 58, 51, 18, 52, 7, 27], ⟨149, true, (163081/1000000)⟩⟩, ⟨.polynomial 50, [38, 37, 61, 36, 66, 15, 35], ⟨26, true, (75147/250000)⟩⟩, ⟨.polynomial 53, [13, 57, 35, 37, 66, 18, 41], ⟨47, true, (95493/500000)⟩⟩, ⟨.polynomial 54, [4, 58, 35, 38, 67, 39, 42], ⟨67, true, (157463/1000000)⟩⟩, ⟨.polynomial 89, [41, 40, 27, 16, 42, 7, 46], ⟨36, true, (46861/125000)⟩⟩, ⟨.polynomial 64, [29, 70, 27, 8, 40, 59, 50], ⟨146, true, (104323/500000)⟩⟩, ⟨.polynomial 71, [30, 37, 42, 39, 62, 12, 32], ⟨156, true, (284577/1000000)⟩⟩, ⟨.polynomial 80, [44, 12, 26, 71, 45, 40, 51], ⟨257, true, (272611/1000000)⟩⟩]
def state69 : List Endpoint := [⟨257, true, (272611/1000000)⟩, ⟨156, true, (284577/1000000)⟩, ⟨146, true, (104323/500000)⟩, ⟨36, true, (46861/125000)⟩, ⟨67, true, (157463/1000000)⟩, ⟨47, true, (95493/500000)⟩, ⟨26, true, (75147/250000)⟩, ⟨149, true, (163081/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 65, [28, 12, 32, 66, 22, 38, 48], ⟨379, true, (39949/200000)⟩⟩, ⟨.polynomial 72, [46, 32, 51], ⟨12, true, (84181/500000)⟩⟩, ⟨.polynomial 55, [8, 75, 70], ⟨24, true, (121647/250000)⟩⟩, ⟨.polynomial 90, [6, 76, 14], ⟨34, true, (610777/1000000)⟩⟩, ⟨.polynomial 81, [7, 13, 68], ⟨35, true, (360591/500000)⟩⟩, ⟨.polynomial 22, [77, 21, 18], ⟨15, true, (234349/500000)⟩⟩, ⟨.polynomial 56, [22, 10, 64], ⟨16, true, (422197/1000000)⟩⟩, ⟨.polynomial 24, [27, 74, 71], ⟨235, true, (392107/1000000)⟩⟩]
def state70 : List Endpoint := [⟨235, true, (392107/1000000)⟩, ⟨16, true, (422197/1000000)⟩, ⟨15, true, (234349/500000)⟩, ⟨35, true, (360591/500000)⟩, ⟨34, true, (610777/1000000)⟩, ⟨24, true, (121647/250000)⟩, ⟨12, true, (84181/500000)⟩, ⟨379, true, (39949/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 91, [76, 33, 10], ⟨124, true, (750429/1000000)⟩⟩, ⟨.polynomial 91, [59, 77, 11], ⟨126, false, (34723/62500)⟩⟩, ⟨.polynomial 25, [25, 18, 68], ⟨126, true, (45137/100000)⟩⟩, ⟨.polynomial 68, [22, 55, 13], ⟨134, true, (92467/125000)⟩⟩, ⟨.polynomial 27, [23, 22, 51], ⟨347, true, (114417/250000)⟩⟩, ⟨.polynomial 28, [77, 23, 53], ⟨357, true, (7254/15625)⟩⟩, ⟨.polynomial 30, [77, 24, 72], ⟨136, true, (195287/500000)⟩⟩, ⟨.polynomial 59, [78, 14, 27], ⟨139, true, (407939/1000000)⟩⟩]
def state71 : List Endpoint := [⟨139, true, (407939/1000000)⟩, ⟨136, true, (195287/500000)⟩, ⟨357, true, (7254/15625)⟩, ⟨347, true, (114417/250000)⟩, ⟨134, true, (92467/125000)⟩, ⟨126, true, (45137/100000)⟩, ⟨126, false, (34723/62500)⟩, ⟨124, true, (750429/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 33, [10], ⟨13, true, (234349/500000)⟩⟩, ⟨.polynomial 73, [35], ⟨134, false, (853883/1000000)⟩⟩, ⟨.polynomial 73, [6], ⟨145, false, (32533/125000)⟩⟩, ⟨.polynomial 74, [51], ⟨345, false, (58367/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 88, 93, 26, 49, 37, 80], ⟨569, true, (21257/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 87, 92, 57, 40, 90, 81], ⟨457, true, (79809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 33, 95, 25, 94, 8, 0], ⟨567, true, (84029/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [76, 87, 32, 26, 6, 70], ⟨136, false, (94309/200000)⟩⟩]
def state72 : List Endpoint := [⟨136, false, (94309/200000)⟩, ⟨567, true, (84029/500000)⟩, ⟨457, true, (79809/500000)⟩, ⟨569, true, (21257/125000)⟩, ⟨345, false, (58367/250000)⟩, ⟨145, false, (32533/125000)⟩, ⟨134, false, (853883/1000000)⟩, ⟨13, true, (234349/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 37, 40, 96, 21, 93, 15], ⟨247, true, (104969/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 38, 41, 97, 31, 92, 14], ⟨267, true, (216689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 39, 42, 98, 99, 88, 28], ⟨467, true, (5529/50000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [64, 85, 31, 43, 56, 86, 6], ⟨579, true, (80349/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 30, 17, 96, 98, 93, 49], ⟨368, true, (20581/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 31, 14, 40, 11], ⟨346, false, (254663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [12, 44, 93, 17, 104, 27, 28], ⟨27, true, (8813/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [78, 32, 16, 95, 84, 25], ⟨56, false, (66853/200000)⟩⟩]
def state73 : List Endpoint := [⟨56, false, (66853/200000)⟩, ⟨27, true, (8813/50000)⟩, ⟨346, false, (254663/1000000)⟩, ⟨368, true, (20581/200000)⟩, ⟨579, true, (80349/500000)⟩, ⟨467, true, (5529/50000)⟩, ⟨267, true, (216689/1000000)⟩, ⟨247, true, (104969/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨56, false, (66853/200000)⟩, ⟨27, true, (8813/50000)⟩, ⟨346, false, (254663/1000000)⟩, ⟨368, true, (20581/200000)⟩, ⟨579, true, (80349/500000)⟩, ⟨467, true, (5529/50000)⟩, ⟨267, true, (216689/1000000)⟩, ⟨247, true, (104969/250000)⟩, ⟨136, false, (94309/200000)⟩, ⟨567, true, (84029/500000)⟩, ⟨457, true, (79809/500000)⟩, ⟨345, false, (58367/250000)⟩, ⟨145, false, (32533/125000)⟩, ⟨134, false, (853883/1000000)⟩, ⟨13, true, (234349/500000)⟩, ⟨139, true, (407939/1000000)⟩, ⟨136, true, (195287/500000)⟩, ⟨134, true, (92467/125000)⟩, ⟨126, true, (45137/100000)⟩, ⟨126, false, (34723/62500)⟩, ⟨235, true, (392107/1000000)⟩, ⟨16, true, (422197/1000000)⟩, ⟨35, true, (360591/500000)⟩, ⟨34, true, (610777/1000000)⟩, ⟨24, true, (121647/250000)⟩, ⟨12, true, (84181/500000)⟩, ⟨379, true, (39949/200000)⟩, ⟨257, true, (272611/1000000)⟩, ⟨156, true, (284577/1000000)⟩, ⟨146, true, (104323/500000)⟩, ⟨67, true, (157463/1000000)⟩, ⟨47, true, (95493/500000)⟩, ⟨26, true, (75147/250000)⟩, ⟨149, true, (163081/1000000)⟩, ⟨56, true, (126647/500000)⟩, ⟨367, true, (102287/500000)⟩, ⟨346, true, (142889/1000000)⟩, ⟨179, true, (57597/500000)⟩, ⟨145, true, (146117/1000000)⟩, ⟨123, true, (290437/1000000)⟩, ⟨478, true, (335499/1000000)⟩, ⟨135, true, (191633/250000)⟩, ⟨357, false, (284337/500000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨125, false, (407273472503/500000000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 50, 54, 55, 64, 65, 79, 80, 81, 82, 83, 85, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [43, 28, 16, 56, 20, 39], ⟨236, true, (207541/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [44, 29, 17, 57, 12, 13], ⟨456, false, (16797/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [45, 30, 18, 58, 45], ⟨156, false, (384479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [45, 12, 38, 59, 60, 56, 43], ⟨468, true, (132657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [46, 13, 39, 60, 19, 55, 41], ⟨169, true, (94851/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 55, 40, 60, 19, 26], ⟨17, true, (35141/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [14, 56, 41, 61, 26, 50, 65], ⟨257, false, (49697/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [15, 57, 42, 62, 46, 25], ⟨127, true, (73151/500000)⟩⟩]
def state74 : List Endpoint := [⟨127, true, (73151/500000)⟩, ⟨257, false, (49697/125000)⟩, ⟨17, true, (35141/200000)⟩, ⟨169, true, (94851/500000)⟩, ⟨468, true, (132657/1000000)⟩, ⟨156, false, (384479/1000000)⟩, ⟨456, false, (16797/125000)⟩, ⟨236, true, (207541/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,6, true⟩, [16, 58, 43, 63, 7, 27], ⟨267, false, (147747/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [17, 59, 44, 64, 22, 11], ⟨347, false, (567297/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 60, 45, 65, 27, 39], ⟨147, true, (187043/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 61, 46, 66, 52, 39], ⟨157, true, (207303/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [20, 62, 47, 67, 27, 7], ⟨179, true, (117869/1000000)⟩⟩, ⟨.polynomial 1, [14, 76, 71], ⟨29, true, (18113/50000)⟩⟩, ⟨.polynomial 37, [45, 8, 3], ⟨14, true, (276867/500000)⟩⟩, ⟨.polynomial 60, [79, 9, 3], ⟨15, true, (59501/125000)⟩⟩]
def state75 : List Endpoint := [⟨15, true, (59501/125000)⟩, ⟨14, true, (276867/500000)⟩, ⟨29, true, (18113/50000)⟩, ⟨179, true, (117869/1000000)⟩, ⟨157, true, (207303/1000000)⟩, ⟨147, true, (187043/1000000)⟩, ⟨347, false, (567297/1000000)⟩, ⟨267, false, (147747/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 38, [80, 79, 20], ⟨59, true, (173349/500000)⟩⟩, ⟨.polynomial 39, [11, 47, 67], ⟨16, true, (53271/125000)⟩⟩, ⟨.polynomial 40, [17, 77, 74], ⟨235, true, (393541/1000000)⟩⟩, ⟨.polynomial 92, [26, 11, 8], ⟨124, true, (753221/1000000)⟩⟩, ⟨.polynomial 76, [80, 26, 25], ⟨247, true, (420269/1000000)⟩⟩, ⟨.polynomial 83, [48, 13, 9], ⟨125, true, (78277/125000)⟩⟩, ⟨.polynomial 69, [14, 28, 72], ⟨126, true, (455991/1000000)⟩⟩, ⟨.polynomial 66, [59, 39, 52], ⟨134, true, (742109/1000000)⟩⟩]
def state76 : List Endpoint := [⟨134, true, (742109/1000000)⟩, ⟨126, true, (455991/1000000)⟩, ⟨125, true, (78277/125000)⟩, ⟨247, true, (420269/1000000)⟩, ⟨124, true, (753221/1000000)⟩, ⟨235, true, (393541/1000000)⟩, ⟨16, true, (53271/125000)⟩, ⟨59, true, (173349/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 93, [80, 40, 52], ⟨135, true, (768151/1000000)⟩⟩, ⟨.polynomial 41, [81, 60, 34], ⟨357, true, (14551/31250)⟩⟩, ⟨.polynomial 61, [81, 52, 13], ⟨139, true, (205307/500000)⟩⟩, ⟨.polynomial 43, [32, 23, 76], ⟨478, true, (336237/1000000)⟩⟩, ⟨.polynomial 44, [94, 3, 42, 9, 76], ⟨123, true, (147393/500000)⟩⟩, ⟨.polynomial 45, [51, 84, 43, 3, 72], ⟨37, true, (164339/500000)⟩⟩, ⟨.polynomial 46, [11, 46, 1, 86, 73], ⟨236, true, (208653/1000000)⟩⟩, ⟨.polynomial 62, [55, 69, 16, 92, 77], ⟨45, true, (263167/1000000)⟩⟩]
def state77 : List Endpoint := [⟨45, true, (263167/1000000)⟩, ⟨236, true, (208653/1000000)⟩, ⟨37, true, (164339/500000)⟩, ⟨123, true, (147393/500000)⟩, ⟨478, true, (336237/1000000)⟩, ⟨139, true, (205307/500000)⟩, ⟨357, true, (14551/31250)⟩, ⟨135, true, (768151/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨45, true, (263167/1000000)⟩, ⟨236, true, (208653/1000000)⟩, ⟨37, true, (164339/500000)⟩, ⟨123, true, (147393/500000)⟩, ⟨478, true, (336237/1000000)⟩, ⟨139, true, (205307/500000)⟩, ⟨135, true, (768151/1000000)⟩, ⟨134, true, (742109/1000000)⟩, ⟨126, true, (455991/1000000)⟩, ⟨125, true, (78277/125000)⟩, ⟨247, true, (420269/1000000)⟩, ⟨124, true, (753221/1000000)⟩, ⟨16, true, (53271/125000)⟩, ⟨59, true, (173349/500000)⟩, ⟨15, true, (59501/125000)⟩, ⟨14, true, (276867/500000)⟩, ⟨29, true, (18113/50000)⟩, ⟨347, false, (567297/1000000)⟩, ⟨267, false, (147747/500000)⟩, ⟨257, false, (49697/125000)⟩, ⟨169, true, (94851/500000)⟩, ⟨468, true, (132657/1000000)⟩, ⟨156, false, (384479/1000000)⟩, ⟨456, false, (16797/125000)⟩, ⟨56, false, (66853/200000)⟩, ⟨368, true, (20581/200000)⟩, ⟨467, true, (5529/50000)⟩, ⟨136, false, (94309/200000)⟩, ⟨567, true, (84029/500000)⟩, ⟨457, true, (79809/500000)⟩, ⟨134, false, (853883/1000000)⟩, ⟨13, true, (234349/500000)⟩, ⟨136, true, (195287/500000)⟩, ⟨35, true, (360591/500000)⟩, ⟨34, true, (610777/1000000)⟩, ⟨24, true, (121647/250000)⟩, ⟨12, true, (84181/500000)⟩, ⟨156, true, (284577/1000000)⟩, ⟨146, true, (104323/500000)⟩, ⟨26, true, (75147/250000)⟩, ⟨149, true, (163081/1000000)⟩, ⟨56, true, (126647/500000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨249, false, (194338915149/250000000000)⟩, ⟨124, false, (428607/500000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 25, 27, 28, 29, 30, 32, 35, 37, 40, 41, 42, 45, 46, 48, 54, 55, 56, 57, 60, 61, 64, 65, 66, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 86, [58, 40, 11, 50, 43], ⟨145, true, (148643/1000000)⟩⟩, ⟨.polynomial 47, [32, 49, 13, 53, 28], ⟨17, true, (176489/1000000)⟩⟩, ⟨.polynomial 70, [5, 50, 10, 54, 29], ⟨127, true, (148071/1000000)⟩⟩, ⟨.polynomial 49, [9, 51, 55, 40, 30], ⟨157, true, (207623/1000000)⟩⟩, ⟨.polynomial 63, [56, 24, 9, 52, 31], ⟨179, true, (29599/250000)⟩⟩, ⟨.polynomial 67, [58, 43, 37, 56, 27], ⟨346, true, (72471/500000)⟩⟩, ⟨.polynomial 94, [16, 54, 3, 32, 24], ⟨147, true, (187681/1000000)⟩⟩, ⟨.polynomial 10, [39, 68, 55, 40, 59, 48, 52], ⟨367, true, (25939/125000)⟩⟩]
def state78 : List Endpoint := [⟨367, true, (25939/125000)⟩, ⟨147, true, (187681/1000000)⟩, ⟨346, true, (72471/500000)⟩, ⟨179, true, (29599/250000)⟩, ⟨157, true, (207623/1000000)⟩, ⟨127, true, (148071/1000000)⟩, ⟨17, true, (176489/1000000)⟩, ⟨145, true, (148643/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 11, [66, 20, 7, 47, 17, 70, 52], ⟨56, true, (258767/1000000)⟩⟩, ⟨.polynomial 79, [8, 64, 58, 19, 59, 6, 28], ⟨149, true, (83857/500000)⟩⟩, ⟨.polynomial 50, [45, 42, 67, 41, 72, 13, 40], ⟨26, true, (76431/250000)⟩⟩, ⟨.polynomial 53, [11, 63, 40, 42, 72, 18, 53], ⟨47, true, (38777/200000)⟩⟩, ⟨.polynomial 54, [3, 64, 40, 43, 73, 44, 54], ⟨67, true, (160309/1000000)⟩⟩, ⟨.polynomial 89, [48, 45, 28, 14, 49, 7, 57], ⟨36, true, (76991/200000)⟩⟩, ⟨.polynomial 64, [20, 76, 28, 8, 45, 65, 60], ⟨146, true, (26499/125000)⟩⟩, ⟨.polynomial 71, [21, 41, 47, 44, 68, 8, 32], ⟨156, true, (290393/1000000)⟩⟩]
def state79 : List Endpoint := [⟨156, true, (290393/1000000)⟩, ⟨146, true, (26499/125000)⟩, ⟨36, true, (76991/200000)⟩, ⟨67, true, (160309/1000000)⟩, ⟨47, true, (38777/200000)⟩, ⟨26, true, (76431/250000)⟩, ⟨149, true, (83857/500000)⟩, ⟨56, true, (258767/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨156, true, (290393/1000000)⟩, ⟨146, true, (26499/125000)⟩, ⟨36, true, (76991/200000)⟩, ⟨67, true, (160309/1000000)⟩, ⟨47, true, (38777/200000)⟩, ⟨26, true, (76431/250000)⟩, ⟨149, true, (83857/500000)⟩, ⟨56, true, (258767/1000000)⟩, ⟨367, true, (25939/125000)⟩, ⟨147, true, (187681/1000000)⟩, ⟨346, true, (72471/500000)⟩, ⟨179, true, (29599/250000)⟩, ⟨157, true, (207623/1000000)⟩, ⟨127, true, (148071/1000000)⟩, ⟨17, true, (176489/1000000)⟩, ⟨236, true, (208653/1000000)⟩, ⟨37, true, (164339/500000)⟩, ⟨478, true, (336237/1000000)⟩, ⟨59, true, (173349/500000)⟩, ⟨29, true, (18113/50000)⟩, ⟨347, false, (567297/1000000)⟩, ⟨468, true, (132657/1000000)⟩, ⟨456, false, (16797/125000)⟩, ⟨56, false, (66853/200000)⟩, ⟨368, true, (20581/200000)⟩, ⟨136, true, (195287/500000)⟩, ⟨34, true, (610777/1000000)⟩, ⟨135, false, (868053/1000000)⟩, ⟨15, false, (305883648087/500000000000)⟩, ⟨35, false, (868053/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 29, 32, 33, 37, 39, 40, 41, 48, 50, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 95, [26, 30, 4, 24, 16, 21, 20], ⟨68, true, (42431/200000)⟩⟩, ⟨.polynomial 55, [6, 45, 40], ⟨24, true, (122931/250000)⟩⟩, ⟨.polynomial 90, [4, 46, 12], ⟨34, true, (622897/1000000)⟩⟩, ⟨.polynomial 82, [47, 26, 25], ⟨45, false, (375641/1000000)⟩⟩, ⟨.polynomial 21, [8, 18, 13], ⟨14, true, (111611/200000)⟩⟩, ⟨.polynomial 96, [49, 4, 26], ⟨48, true, (109453/250000)⟩⟩, ⟨.polynomial 22, [49, 20, 18], ⟨15, true, (59639/125000)⟩⟩, ⟨.polynomial 56, [21, 10, 38], ⟨16, true, (214899/500000)⟩⟩]
def state80 : List Endpoint := [⟨16, true, (214899/500000)⟩, ⟨15, true, (59639/125000)⟩, ⟨48, true, (109453/250000)⟩, ⟨14, true, (111611/200000)⟩, ⟨45, false, (375641/1000000)⟩, ⟨34, true, (622897/1000000)⟩, ⟨24, true, (122931/250000)⟩, ⟨68, true, (42431/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 24, [23, 46, 43], ⟨235, true, (394653/1000000)⟩⟩, ⟨.polynomial 57, [22, 46, 20], ⟨129, true, (359467/1000000)⟩⟩, ⟨.polynomial 68, [20, 35, 11], ⟨134, true, (186877/250000)⟩⟩, ⟨.polynomial 97, [46, 36, 11], ⟨135, true, (773967/1000000)⟩⟩, ⟨.polynomial 30, [46, 20, 43], ⟨136, true, (49189/125000)⟩⟩, ⟨.polynomial 33, [6], ⟨13, true, (59639/125000)⟩⟩, ⟨.polynomial 73, [3], ⟨145, false, (63123/250000)⟩⟩, ⟨.polynomial 74, [3], ⟨345, false, (226033/1000000)⟩⟩]
def state81 : List Endpoint := [⟨345, false, (226033/1000000)⟩, ⟨145, false, (63123/250000)⟩, ⟨13, true, (59639/125000)⟩, ⟨136, true, (49189/125000)⟩, ⟨135, true, (773967/1000000)⟩, ⟨134, true, (186877/250000)⟩, ⟨129, true, (359467/1000000)⟩, ⟨235, true, (394653/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [45, 51, 23, 18, 2, 43], ⟨136, false, (46517/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 29, 31, 60, 61, 50, 18], ⟨467, true, (6943/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 49, 26, 52, 4, 10], ⟨17, true, (36263/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [2, 50, 27, 53, 7, 19], ⟨157, true, (106397/500000)⟩⟩]
def state82 : List Endpoint := [⟨157, true, (106397/500000)⟩, ⟨17, true, (36263/200000)⟩, ⟨467, true, (6943/62500)⟩, ⟨136, false, (46517/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-18113/50000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-622897/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-59639/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-109453/250000),[])]
def factor5 : Polynomial := [((-624359/1000000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-111611/200000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-173349/500000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-394653/1000000),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-359467/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [((-773967/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor13 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-186877/250000),[])]
def factor14 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-773967/1000000),[])]
def factor15 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-186877/250000),[])]
def factor16 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-83857/500000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-76431/250000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-214899/500000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-49189/125000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-290393/1000000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-36263/200000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-106397/500000),[])]
def factor24 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-160309/1000000),[])]
def factor25 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-6943/62500),[])]
def factor26 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-26499/125000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-122931/250000),[])]
def factor41 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-59639/125000),[])]
def factor42 : Polynomial := [((721/1000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor43 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-336237/1000000),[])]
def factor44 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (18113/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((18113/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (622897/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((622897/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (59639/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((59639/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (109453/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((109453/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (375641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((375641/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (111611/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((111611/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (173349/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((173349/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (394653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((394653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (359467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((359467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (226033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((226033/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (186877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((186877/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (773967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((773967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (63123/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((63123/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (83857/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((83857/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (76431/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((76431/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (214899/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((214899/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (49189/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((49189/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (290393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((290393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (36263/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((36263/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (106397/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((106397/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (160309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((160309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (6943/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((6943/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (26499/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((26499/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨24, true, (122931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((122931/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (59639/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((59639/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (336237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((336237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((50869/250000),(41103/200000)), ((86277/200000),(455921/1000000)), ((411929/500000),(424133/500000)), ((190861/250000),(406287/500000)), ((411929/500000),(826549/1000000)), ((77197/100000),(406287/500000)), ((360989/500000),(743663/1000000)), ((267163/500000),(578447/1000000)), ((297677/1000000),(299031/1000000)), ((120571/200000),(1888/3125)), ((482009/500000),1), ((52223/250000),(175503/500000)), ((69539/200000),(363859/1000000)), ((486667/500000),1)]

def box0 : Box := [((76241/500000),(299159/1000000)), ((59911/200000),(123331/250000)), ((694667/1000000),(868053/1000000)), ((67251/100000),(428607/500000)), ((694667/1000000),(868053/1000000)), ((175529/250000),(428607/500000)), ((140451/250000),(387643/500000)), ((87593/200000),(131051/200000)), ((3256/15625),(389407/1000000)), ((462319/1000000),(85477/125000)), ((428137/500000),1), ((19057/125000),(209701/500000)), ((216731/1000000),(469709/1000000)), ((837023/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(76241/500000)⟩, ⟨1,1,true,(59911/200000)⟩, ⟨2,3,true,(661563/1000000)⟩, ⟨3,0,false,(15379/50000)⟩, ⟨3,5,true,(175529/250000)⟩, ⟨4,11,false,(209701/500000)⟩, ⟨5,3,true,(67251/100000)⟩, ⟨6,0,false,(299159/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((76241/500000),(299159/1000000)), ((59911/200000),(2367/5000)), ((694667/1000000),(432961/500000)), ((67251/100000),(428607/500000)), ((729187/1000000),(868053/1000000)), ((710537/1000000),(428607/500000)), ((140451/250000),(387643/500000)), ((87593/200000),(131051/200000)), ((3256/15625),(389407/1000000)), ((462319/1000000),(85477/125000)), ((430713/500000),1), ((40897/250000),(209701/500000)), ((78263/250000),(458979/1000000)), ((837023/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(710537/1000000)⟩, ⟨7,12,false,(458979/1000000)⟩, ⟨8,11,true,(40897/250000)⟩, ⟨9,1,false,(2367/5000)⟩, ⟨10,12,true,(78263/250000)⟩, ⟨11,2,false,(432961/500000)⟩, ⟨11,10,true,(430713/500000)⟩, ⟨12,4,true,(729187/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((76241/500000),(13903/50000)), ((59911/200000),(2367/5000)), ((694667/1000000),(432961/500000)), ((708259/1000000),(428607/500000)), ((147301/200000),(868053/1000000)), ((710537/1000000),(832433/1000000)), ((140451/250000),(387643/500000)), ((455031/1000000),(131051/200000)), ((3256/15625),(389407/1000000)), ((462319/1000000),(85477/125000)), ((430713/500000),1), ((40897/250000),(209701/500000)), ((78263/250000),(458979/1000000)), ((57629/62500),1)]
def cutGroup2 : List Cut := [⟨13,3,true,(699287/1000000)⟩, ⟨14,4,true,(147301/200000)⟩, ⟨15,3,true,(708259/1000000)⟩, ⟨16,13,true,(175441/200000)⟩, ⟨17,5,false,(832433/1000000)⟩, ⟨17,13,true,(57629/62500)⟩, ⟨18,7,true,(455031/1000000)⟩, ⟨19,0,false,(13903/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((76241/500000),(13903/50000)), ((59911/200000),(2367/5000)), ((694667/1000000),(432961/500000)), ((708259/1000000),(428607/500000)), ((147301/200000),(868053/1000000)), ((710537/1000000),(832433/1000000)), ((632101/1000000),(387643/500000)), ((117467/250000),(80757/125000)), ((133329/500000),(389407/1000000)), ((23421/50000),(324187/500000)), ((430713/500000),1), ((40897/250000),(209701/500000)), ((78263/250000),(458979/1000000)), ((57629/62500),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(632101/1000000)⟩, ⟨20,7,true,(117467/250000)⟩, ⟨21,7,false,(647559/1000000)⟩, ⟨22,8,true,(133329/500000)⟩, ⟨23,9,false,(10351/15625)⟩, ⟨24,9,true,(23421/50000)⟩, ⟨25,7,false,(80757/125000)⟩, ⟨26,9,false,(324187/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((76241/500000),(13903/50000)), ((59911/200000),(2367/5000)), ((147301/200000),(432961/500000)), ((708259/1000000),(832433/1000000)), ((147301/200000),(432961/500000)), ((710537/1000000),(832433/1000000)), ((632101/1000000),(387137/500000)), ((117467/250000),(63407/100000)), ((133329/500000),(186451/500000)), ((16249/31250),(324187/500000)), ((430713/500000),1), ((40897/250000),(209701/500000)), ((78263/250000),(458979/1000000)), ((57629/62500),1)]
def cutGroup4 : List Cut := [⟨27,7,false,(319827/500000)⟩, ⟨28,9,true,(16249/31250)⟩, ⟨29,7,false,(63407/100000)⟩, ⟨30,8,false,(186451/500000)⟩, ⟨31,6,false,(387137/500000)⟩, ⟨32,3,false,(832433/1000000)⟩, ⟨33,2,true,(147301/200000)⟩, ⟨33,4,false,(432961/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((93711/500000),(13903/50000)), ((59911/200000),(2367/5000)), ((147301/200000),(860827/1000000)), ((708259/1000000),(830223/1000000)), ((147301/200000),(860827/1000000)), ((710537/1000000),(830223/1000000)), ((632101/1000000),(387137/500000)), ((117467/250000),(63407/100000)), ((133329/500000),(186451/500000)), ((16249/31250),(324187/500000)), ((430713/500000),1), ((41051/250000),(209701/500000)), ((78263/250000),(458979/1000000)), ((57629/62500),1)]
def cutGroup5 : List Cut := [⟨34,0,true,(41051/250000)⟩, ⟨35,11,true,(41051/250000)⟩, ⟨36,2,false,(860827/1000000)⟩, ⟨37,4,false,(860827/1000000)⟩, ⟨38,3,false,(830223/1000000)⟩, ⟨39,5,false,(830223/1000000)⟩, ⟨0,0,true,(33139/200000)⟩, ⟨40,0,true,(93711/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((93711/500000),(34021/125000)), ((193479/500000),(2367/5000)), ((742239/1000000),(860827/1000000)), ((729399/1000000),(830223/1000000)), ((147301/200000),(860827/1000000)), ((745477/1000000),(830223/1000000)), ((632101/1000000),(387137/500000)), ((117467/250000),(63407/100000)), ((133329/500000),(186451/500000)), ((16249/31250),(324187/500000)), ((430713/500000),1), ((41051/250000),(392411/1000000)), ((78263/250000),(458979/1000000)), ((57629/62500),1)]
def cutGroup6 : List Cut := [⟨40,1,true,(193479/500000)⟩, ⟨40,3,true,(729399/1000000)⟩, ⟨3,0,false,(11039/40000)⟩, ⟨3,2,true,(742239/1000000)⟩, ⟨3,5,true,(74167/100000)⟩, ⟨4,11,false,(392411/1000000)⟩, ⟨6,0,false,(34021/125000)⟩, ⟨6,5,true,(745477/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((93711/500000),(34021/125000)), ((193479/500000),(233087/500000)), ((781611/1000000),(860827/1000000)), ((729399/1000000),(830223/1000000)), ((742239/1000000),(844927/1000000)), ((745477/1000000),(830223/1000000)), ((632101/1000000),(387137/500000)), ((117467/250000),(63407/100000)), ((133329/500000),(186451/500000)), ((16249/31250),(324187/500000)), ((430713/500000),1), ((6133/31250),(392411/1000000)), ((161517/500000),(434163/1000000)), ((57629/62500),1)]
def cutGroup7 : List Cut := [⟨7,4,true,(184929/250000)⟩, ⟨7,12,false,(434163/1000000)⟩, ⟨41,4,true,(742239/1000000)⟩, ⟨8,11,true,(6133/31250)⟩, ⟨9,1,false,(233087/500000)⟩, ⟨9,2,true,(781611/1000000)⟩, ⟨42,4,false,(844927/1000000)⟩, ⟨10,12,true,(161517/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((93711/500000),(53341/200000)), ((193479/500000),(233087/500000)), ((781611/1000000),(170661/200000)), ((729399/1000000),(830223/1000000)), ((746879/1000000),(844927/1000000)), ((745477/1000000),(821803/1000000)), ((632101/1000000),(387137/500000)), ((14873/31250),(63407/100000)), ((133329/500000),(186451/500000)), ((16249/31250),(324187/500000)), ((945253/1000000),1), ((6133/31250),(392411/1000000)), ((161517/500000),(434163/1000000)), ((190571/200000),1)]
def cutGroup8 : List Cut := [⟨11,2,false,(170661/200000)⟩, ⟨11,10,true,(945253/1000000)⟩, ⟨12,4,true,(744533/1000000)⟩, ⟨14,4,true,(746879/1000000)⟩, ⟨17,5,false,(821803/1000000)⟩, ⟨17,13,true,(190571/200000)⟩, ⟨18,7,true,(14873/31250)⟩, ⟨19,0,false,(53341/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((93711/500000),(53341/200000)), ((193479/500000),(233087/500000)), ((781611/1000000),(170661/200000)), ((729399/1000000),(830223/1000000)), ((746879/1000000),(844927/1000000)), ((745477/1000000),(821803/1000000)), ((677507/1000000),(387137/500000)), ((25523/50000),(616331/1000000)), ((142907/500000),(341759/1000000)), ((16249/31250),(125233/200000)), ((945253/1000000),1), ((6133/31250),(92931/250000)), ((161517/500000),(434163/1000000)), ((190571/200000),1)]
def cutGroup9 : List Cut := [⟨19,6,true,(677507/1000000)⟩, ⟨20,7,true,(25523/50000)⟩, ⟨43,11,false,(92931/250000)⟩, ⟨22,8,true,(142907/500000)⟩, ⟨25,7,false,(617203/1000000)⟩, ⟨26,9,false,(125233/200000)⟩, ⟨27,7,false,(616331/1000000)⟩, ⟨28,8,false,(341759/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((200597/1000000),(53341/200000)), ((193479/500000),(233087/500000)), ((781611/1000000),(425287/500000)), ((729399/1000000),(821803/1000000)), ((746879/1000000),(844927/1000000)), ((745477/1000000),(821803/1000000)), ((677507/1000000),(756029/1000000)), ((25523/50000),(610023/1000000)), ((142907/500000),(341759/1000000)), ((572361/1000000),(125233/200000)), ((945253/1000000),1), ((99711/500000),(92931/250000)), ((161517/500000),(434163/1000000)), ((190571/200000),1)]
def cutGroup10 : List Cut := [⟨28,9,true,(572361/1000000)⟩, ⟨29,7,false,(610023/1000000)⟩, ⟨31,6,false,(756029/1000000)⟩, ⟨32,3,false,(821803/1000000)⟩, ⟨34,0,true,(99711/500000)⟩, ⟨35,11,true,(99711/500000)⟩, ⟨36,2,false,(425287/500000)⟩, ⟨0,0,true,(200597/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((50869/250000),(2057/8000)), ((50671/125000),(233087/500000)), ((781611/1000000),(425287/500000)), ((374699/500000),(821803/1000000)), ((758297/1000000),(844927/1000000)), ((152881/200000),(821803/1000000)), ((677507/1000000),(756029/1000000)), ((25523/50000),(610023/1000000)), ((142907/500000),(341759/1000000)), ((572361/1000000),(125233/200000)), ((945253/1000000),1), ((99711/500000),(92931/250000)), ((161517/500000),(6401/15625)), ((190571/200000),1)]
def cutGroup11 : List Cut := [⟨40,0,true,(50869/250000)⟩, ⟨40,1,true,(50671/125000)⟩, ⟨40,3,true,(374699/500000)⟩, ⟨3,0,false,(130437/500000)⟩, ⟨3,5,true,(152881/200000)⟩, ⟨7,4,true,(758297/1000000)⟩, ⟨7,12,false,(6401/15625)⟩, ⟨41,0,false,(2057/8000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((50869/250000),(2057/8000)), ((50671/125000),(455921/1000000)), ((800021/1000000),(424133/500000)), ((374699/500000),(821803/1000000)), ((771617/1000000),(826549/1000000)), ((384077/500000),(821803/1000000)), ((677507/1000000),(756029/1000000)), ((25523/50000),(610023/1000000)), ((142907/500000),(341759/1000000)), ((572361/1000000),(125233/200000)), ((945253/1000000),1), ((52223/250000),(92931/250000)), ((66071/200000),(6401/15625)), ((190571/200000),1)]
def cutGroup12 : List Cut := [⟨41,4,true,(771617/1000000)⟩, ⟨41,5,true,(384077/500000)⟩, ⟨8,11,true,(52223/250000)⟩, ⟨9,1,false,(455921/1000000)⟩, ⟨9,2,true,(800021/1000000)⟩, ⟨42,4,false,(826549/1000000)⟩, ⟨10,12,true,(66071/200000)⟩, ⟨11,2,false,(424133/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((50869/250000),(3051/12500)), ((50671/125000),(455921/1000000)), ((800021/1000000),(424133/500000)), ((374699/500000),(821803/1000000)), ((771617/1000000),(826549/1000000)), ((77197/100000),(406287/500000)), ((70563/100000),(756029/1000000)), ((267163/500000),(610023/1000000)), ((142907/500000),(341759/1000000)), ((572361/1000000),(125233/200000)), ((482009/500000),1), ((52223/250000),(71351/200000)), ((66071/200000),(6401/15625)), ((486667/500000),1)]
def cutGroup13 : List Cut := [⟨11,10,true,(482009/500000)⟩, ⟨11,11,false,(71351/200000)⟩, ⟨17,5,false,(406287/500000)⟩, ⟨17,13,true,(486667/500000)⟩, ⟨19,0,false,(3051/12500)⟩, ⟨19,5,true,(77197/100000)⟩, ⟨19,6,true,(70563/100000)⟩, ⟨20,7,true,(267163/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((50869/250000),(41103/200000)), ((50671/125000),(455921/1000000)), ((800021/1000000),(424133/500000)), ((374699/500000),(821803/1000000)), ((411929/500000),(826549/1000000)), ((77197/100000),(406287/500000)), ((70563/100000),(756029/1000000)), ((267163/500000),(595671/1000000)), ((297677/1000000),(299031/1000000)), ((120571/200000),(1888/3125)), ((482009/500000),1), ((52223/250000),(175503/500000)), ((66071/200000),(6401/15625)), ((486667/500000),1)]
def cutGroup14 : List Cut := [⟨43,11,false,(175503/500000)⟩, ⟨22,8,true,(297677/1000000)⟩, ⟨25,7,false,(595671/1000000)⟩, ⟨26,9,false,(1888/3125)⟩, ⟨28,0,false,(41103/200000)⟩, ⟨28,4,true,(411929/500000)⟩, ⟨28,8,false,(299031/1000000)⟩, ⟨28,9,true,(120571/200000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((50869/250000),(41103/200000)), ((86277/200000),(455921/1000000)), ((800021/1000000),(424133/500000)), ((190861/250000),(821803/1000000)), ((411929/500000),(826549/1000000)), ((77197/100000),(406287/500000)), ((360989/500000),(743663/1000000)), ((267163/500000),(578447/1000000)), ((297677/1000000),(299031/1000000)), ((120571/200000),(1888/3125)), ((482009/500000),1), ((52223/250000),(175503/500000)), ((69539/200000),(363859/1000000)), ((486667/500000),1)]
def cutGroup15 : List Cut := [⟨29,3,true,(190861/250000)⟩, ⟨29,7,false,(578447/1000000)⟩, ⟨44,12,false,(363859/1000000)⟩, ⟨45,6,false,(746343/1000000)⟩, ⟨46,6,true,(360989/500000)⟩, ⟨30,1,true,(86277/200000)⟩, ⟨30,12,true,(69539/200000)⟩, ⟨31,6,false,(743663/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def cutGroup16 : List Cut := [⟨32,3,false,(406287/500000)⟩, ⟨33,2,true,(411929/500000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  have hbox := refineBox_sound hbox hf cutCheck16
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hHPR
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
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
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  exact coordinate_false p hbox hs hstate82


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRmpmppmmp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hHPR
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmmpm
