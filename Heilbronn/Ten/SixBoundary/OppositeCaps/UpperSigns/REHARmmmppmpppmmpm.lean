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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpppmmp

/-! The scalar contradiction of the RE/HA route Rmmmppmpppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds false (Bracket.eval W (6,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: Bracket.fact (6,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (6,8,9) false hPRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-12680801763/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-221108642947/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-24001265951/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((12722347/196878125))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-13615483854707/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((19831199790673/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((5470929429/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2651397683101/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-1068143231/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((103463063143/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((23168247597/1960937500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-86302959253/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((19689759073889/31375000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79531053311207/125500000000000)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10345205471/12600200000)⟩, ⟨348, false, (16157799/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51852997713/63001000000)⟩, ⟨126, false, (10450227451/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19689759073889/31375000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (20861090823/31500500000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (19736518698889/31375000000000)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨26, false, (11934270513/25000000000)⟩, ⟨25, false, (86004631397963/125500000000000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (86326045941163/251000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (10578990858189/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2335124320721/6275000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5409555593/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5409555593/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25900903257/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25900903257/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (10806871673/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((10806871673/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (79531053311207/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((79531053311207/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (31562836616707/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((31562836616707/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10345205471/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10345205471/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (16157799/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((16157799/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51852997713/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51852997713/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (10450227451/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((10450227451/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (19689759073889/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((19689759073889/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (20861090823/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((20861090823/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (6480141461/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((6480141461/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (19736518698889/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((19736518698889/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51863470939/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51863470939/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25900903257/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25900903257/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (11934270513/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((11934270513/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (86004631397963/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((86004631397963/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (84461187897963/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((84461187897963/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (86326045941163/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-86326045941163/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (10578990858189/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-10578990858189/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (2335124320721/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2335124320721/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (1,[68, 569]), (-1,[69, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [[(1,[237, 49]), (-1,[379, 24]), (-1,[279, 34]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (-1,[69, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 2 3 5 6
def clause : Clause := [[(-1,[235, 168]), (-1,[356, 128]), (-1,[256, 138]), (1,[236, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [[(-1,[135, 689]), (-1,[159, 368]), (-1,[139, 568]), (1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(-1,[134, 689]), (1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (-1,[46, 289]), (1,[26, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (-1,[(0,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(-1,[356, 49]), (1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(-1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(1,[13]), (-1,[17]), (-1,[37]), (1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (-1,[136, 467]), (1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(-1,[23, 167]), (-1,[236, 17]), (1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 1 8 0 3 6 7
def clause : Clause := [[(-1,[36, 178]), (1,[367, 18]), (-1,[67, 138]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (-1,[356, 78]), (-1,[56, 378]), (1,[36, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.supportQuad (5,0,6,4) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C152

namespace C153
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(1,[35, 145]), (-1,[45, 135]), (1,[15, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (1,[16, 367]), (-1,[67, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(-1,[456, 167]), (1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(1,[136, 48]), (-1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(-1,[45, 367]), (1,[457, 36]), (-1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (-1,[689, 37]), (1,[89, 367]), (-1,[69, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 4 1 0 6 8 9
def clause : Clause := [[(-1,[68, 149]), (-1,[689, 14]), (-1,[89, 146]), (1,[69, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 4 7 3 5 6 8
def clause : Clause := [[(-1,[356, 478]), (1,[568, 347]), (-1,[368, 457]), (-1,[358, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 1 8 0 3 4 7
def clause : Clause := [[(-1,[34, 178]), (1,[347, 18]), (-1,[47, 138]), (-1,[37, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (-1,[467, 138]), (1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C70.terms (by simpa [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C71.terms (by
      have h := p.upper_area.1
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have h := p.upper_area.2
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C78.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (5,0,6,4) [7] true 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 85, 55], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [21, 86, 36], ⟨68, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [9, 57, 54], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [101, 89, 98, 96, 32], ⟨13, true, (53401/500000)⟩⟩, ⟨.polynomial 4, [102, 87, 100, 96, 30], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [88, 83, 87, 84, 22], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [104, 76, 101, 80, 36], ⟨123, true, (108753/1000000)⟩⟩, ⟨.polynomial 7, [104, 70, 102, 74, 21], ⟨29, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103239/1000000)⟩, ⟨123, true, (108753/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (53401/500000)⟩, ⟨156, false, (100899/200000)⟩, ⟨68, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 69, 76, 71, 21], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [107, 63, 102, 81, 25], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [103, 62, 6, 65, 17], ⟨36, true, (232241/1000000)⟩⟩, ⟨.polynomial 11, [4, 69, 83, 70, 16], ⟨234, true, (59369/500000)⟩⟩, ⟨.polynomial 12, [72, 64, 71, 67, 19], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [73, 63, 71, 69, 23], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [103, 81, 101, 83, 44], ⟨469, true, (16807/125000)⟩⟩, ⟨.polynomial 15, [9, 70, 100, 71, 41], ⟨156, true, (231863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (231863/1000000)⟩, ⟨469, true, (16807/125000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (59369/500000)⟩, ⟨36, true, (232241/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 2, 99, 71, 42], ⟨568, true, (10959/100000)⟩⟩, ⟨.polynomial 17, [112, 58, 95, 87, 40], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 18, [77, 54, 67, 64, 25], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 19, [78, 52, 70, 61, 24], ⟨147, true, (1799/12500)⟩⟩, ⟨.polynomial 20, [72, 56, 69, 4, 27], ⟨169, true, (6463/62500)⟩⟩, ⟨.polynomial 21, [71, 57, 70, 58, 28], ⟨189, true, (3477/25000)⟩⟩, ⟨.polynomial 22, [107, 53, 98, 5, 20], ⟨569, true, (112037/1000000)⟩⟩, ⟨.polynomial 23, [70, 120, 84, 117, 94, 111, 45], ⟨237, true, (105123/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (105123/1000000)⟩, ⟨569, true, (112037/1000000)⟩, ⟨189, true, (3477/25000)⟩, ⟨169, true, (6463/62500)⟩, ⟨147, true, (1799/12500)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨568, true, (10959/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 101, 76, 108, 79, 104, 21], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 25, [61, 15, 74, 108, 78, 104, 32], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 26, [68, 97, 76, 93, 84, 8, 36], ⟨289, true, (10001/31250)⟩⟩, ⟨.polynomial 27, [117, 82, 108, 87, 116, 83, 53], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 28, [59, 121, 2, 83, 104, 14, 34], ⟨68, true, (167091/1000000)⟩⟩, ⟨.polynomial 29, [60, 85, 7, 84, 8, 15, 35], ⟨168, true, (118403/1000000)⟩⟩, ⟨.polynomial 30, [10, 102, 21, 88, 98, 80, 44], ⟨378, true, (57517/500000)⟩⟩, ⟨.polynomial 31, [99, 10, 92, 3, 98, 65, 43], ⟨479, true, (160739/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (160739/1000000)⟩, ⟨378, true, (57517/500000)⟩, ⟨168, true, (118403/1000000)⟩, ⟨68, true, (167091/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨289, true, (10001/31250)⟩, ⟨89, true, (10001/31250)⟩, ⟨37, true, (196509/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [125, 66, 87, 112, 117, 83, 31], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 33, [126, 3, 88, 112, 118, 83, 32], ⟨158, true, (73721/200000)⟩⟩, ⟨.polynomial 34, [125, 67, 118, 76, 122, 0, 53], ⟨457, true, (114443/1000000)⟩⟩, ⟨.polynomial 35, [120, 68, 112, 1, 119, 5, 54], ⟨567, true, (5913/62500)⟩⟩, ⟨.polynomial 36, [109, 6, 91, 100, 102, 86, 37], ⟨236, true, (103289/1000000)⟩⟩, ⟨.polynomial 37, [92, 115, 122, 86, 26, 73, 63], ⟨169, true, (123319/1000000)⟩⟩, ⟨.polynomial 38, [131, 70, 24, 115, 28, 2, 58], ⟨367, true, (6007/62500)⟩⟩, ⟨.polynomial 39, [20, 101, 21, 79, 106, 73, 53], ⟨679, true, (47967/500000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (47967/500000)⟩, ⟨367, true, (6007/62500)⟩, ⟨169, true, (123319/1000000)⟩, ⟨236, true, (103289/1000000)⟩, ⟨567, true, (5913/62500)⟩, ⟨457, true, (114443/1000000)⟩, ⟨158, true, (73721/200000)⟩, ⟨157, true, (196509/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (47967/500000)⟩, ⟨367, true, (6007/62500)⟩, ⟨169, true, (123319/1000000)⟩, ⟨236, true, (103289/1000000)⟩, ⟨457, true, (114443/1000000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (160739/1000000)⟩, ⟨378, true, (57517/500000)⟩, ⟨68, true, (167091/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨289, true, (10001/31250)⟩, ⟨89, true, (10001/31250)⟩, ⟨37, true, (196509/1000000)⟩, ⟨237, true, (105123/1000000)⟩, ⟨569, true, (112037/1000000)⟩, ⟨147, true, (1799/12500)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨568, true, (10959/100000)⟩, ⟨469, true, (16807/125000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (59369/500000)⟩, ⟨36, true, (232241/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79531053311207/125500000000000)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10345205471/12600200000)⟩, ⟨348, false, (16157799/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51852997713/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19689759073889/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (20861090823/31500500000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (19736518698889/31375000000000)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨26, false, (11934270513/25000000000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (10578990858189/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 98, 99, 100, 101, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117, 118, 120, 121, 123, 124, 128, 129, 135, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 57, 65, 1, 72, 61, 37], ⟨567, true, (25071/250000)⟩⟩, ⟨.polynomial 41, [23, 56, 81, 68, 85, 61, 36], ⟨268, true, (61831/500000)⟩⟩, ⟨.polynomial 42, [74, 57, 60, 69, 70, 20, 35], ⟨168, true, (68903/500000)⟩⟩, ⟨.polynomial 43, [78, 58, 72, 22, 77, 5, 33], ⟨369, true, (37691/250000)⟩⟩, ⟨.polynomial 44, [20, 11, 72, 63, 77, 60, 41], ⟨789, true, (139409/1000000)⟩⟩, ⟨.polynomial 45, [101, 60, 87, 16, 99, 15, 34], ⟨26, true, (12457/100000)⟩⟩, ⟨.polynomial 46, [88, 1, 67, 16, 87, 61, 35], ⟨267, true, (12511/125000)⟩⟩, ⟨.polynomial 47, [58, 30, 78], ⟨56, false, (275627/500000)⟩⟩]
def state5 : List Endpoint := [⟨56, false, (275627/500000)⟩, ⟨267, true, (12511/125000)⟩, ⟨26, true, (12457/100000)⟩, ⟨789, true, (139409/1000000)⟩, ⟨369, true, (37691/250000)⟩, ⟨168, true, (68903/500000)⟩, ⟨268, true, (61831/500000)⟩, ⟨567, true, (25071/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [59, 20, 100], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 49, [102, 101, 13], ⟨45, true, (300443/1000000)⟩⟩, ⟨.polynomial 50, [104, 18, 70], ⟨48, true, (353091/1000000)⟩⟩, ⟨.polynomial 51, [104, 97, 17], ⟨49, true, (346739/1000000)⟩⟩, ⟨.polynomial 52, [104, 99, 11], ⟨56, true, (71571/250000)⟩⟩, ⟨.polynomial 53, [100, 99, 13], ⟨69, true, (140967/500000)⟩⟩, ⟨.polynomial 54, [17, 93, 85], ⟨235, true, (289289/1000000)⟩⟩, ⟨.polynomial 55, [28, 92, 81], ⟨239, true, (291123/1000000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (291123/1000000)⟩, ⟨235, true, (289289/1000000)⟩, ⟨69, true, (140967/500000)⟩, ⟨56, true, (71571/250000)⟩, ⟨49, true, (346739/1000000)⟩, ⟨48, true, (353091/1000000)⟩, ⟨45, true, (300443/1000000)⟩, ⟨357, false, (293493/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [98, 9, 77], ⟨247, true, (35761/125000)⟩⟩, ⟨.polynomial 57, [99, 56, 36], ⟨269, false, (649039/1000000)⟩⟩, ⟨.polynomial 58, [97, 16, 36], ⟨258, true, (81563/250000)⟩⟩, ⟨.polynomial 59, [43, 12, 76], ⟨126, true, (296327/1000000)⟩⟩, ⟨.polynomial 60, [41, 21, 81], ⟨347, true, (151031/500000)⟩⟩, ⟨.polynomial 61, [92, 22, 20], ⟨357, true, (72349/250000)⟩⟩, ⟨.polynomial 62, [93, 18, 36], ⟨359, true, (355801/1000000)⟩⟩, ⟨.polynomial 63, [93, 24, 80], ⟨136, true, (4408/15625)⟩⟩]
def state7 : List Endpoint := [⟨136, true, (4408/15625)⟩, ⟨359, true, (355801/1000000)⟩, ⟨357, true, (72349/250000)⟩, ⟨347, true, (151031/500000)⟩, ⟨126, true, (296327/1000000)⟩, ⟨258, true, (81563/250000)⟩, ⟨269, false, (649039/1000000)⟩, ⟨247, true, (35761/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [94, 31, 80], ⟨138, true, (150517/500000)⟩⟩, ⟨.polynomial 65, [34, 85, 22], ⟨148, true, (373359/1000000)⟩⟩, ⟨.polynomial 66, [86, 45, 81], ⟨489, true, (40057/125000)⟩⟩, ⟨.polynomial 67, [45, 41, 82], ⟨589, true, (314627/1000000)⟩⟩, ⟨.polynomial 68, [118, 20], ⟨15, true, (64329/500000)⟩⟩, ⟨.polynomial 69, [13, 11], ⟨236, true, (5321/50000)⟩⟩, ⟨.polynomial 70, [1], ⟨13, true, (64329/500000)⟩⟩, ⟨.polynomial 71, [106], ⟨145, false, (153/500)⟩⟩]
def state8 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (64329/500000)⟩, ⟨236, true, (5321/50000)⟩, ⟨15, true, (64329/500000)⟩, ⟨589, true, (314627/1000000)⟩, ⟨489, true, (40057/125000)⟩, ⟨148, true, (373359/1000000)⟩, ⟨138, true, (150517/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [104], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [87, 115, 127, 27, 128, 73], ⟨126, false, (310701/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [88, 116, 128, 28, 59, 73], ⟨269, false, (619987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [89, 117, 129, 29, 23, 115], ⟨469, true, (143817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [87, 107, 23, 59, 87], ⟨36, false, (497211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [88, 108, 24, 60, 6, 71], ⟨136, false, (483559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [89, 109, 25, 61, 9, 110], ⟨156, true, (30041/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [90, 110, 26, 62, 130, 59], ⟨568, true, (1727/15625)⟩⟩]
def state9 : List Endpoint := [⟨568, true, (1727/15625)⟩, ⟨156, true, (30041/125000)⟩, ⟨136, false, (483559/1000000)⟩, ⟨36, false, (497211/1000000)⟩, ⟨469, true, (143817/1000000)⟩, ⟨269, false, (619987/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨345, false, (153/500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 111, 27, 63, 128, 108, 98], ⟨169, true, (19219/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 19, 133, 53, 129, 109, 99], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [92, 108, 128, 54, 32, 118, 104], ⟨457, true, (119881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [92, 0, 135, 136, 32, 134], ⟨78, true, (154803/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [36, 43, 131, 136, 141, 29, 14], ⟨237, true, (128379/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,8, false⟩, [37, 44, 132, 137, 71, 26, 43], ⟨278, true, (36077/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [90, 102, 2, 135, 34, 62, 19], ⟨479, true, (167453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 6,9, false⟩, [91, 103, 3, 136, 33, 6, 102], ⟨679, true, (16103/125000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (16103/125000)⟩, ⟨479, true, (167453/1000000)⟩, ⟨278, true, (36077/250000)⟩, ⟨237, true, (128379/1000000)⟩, ⟨78, true, (154803/1000000)⟩, ⟨457, true, (119881/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨169, true, (19219/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨679, true, (16103/125000)⟩, ⟨479, true, (167453/1000000)⟩, ⟨278, true, (36077/250000)⟩, ⟨237, true, (128379/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨169, true, (19219/125000)⟩, ⟨568, true, (1727/15625)⟩, ⟨156, true, (30041/125000)⟩, ⟨136, false, (483559/1000000)⟩, ⟨36, false, (497211/1000000)⟩, ⟨469, true, (143817/1000000)⟩, ⟨269, false, (619987/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (64329/500000)⟩, ⟨15, true, (64329/500000)⟩, ⟨589, true, (314627/1000000)⟩, ⟨489, true, (40057/125000)⟩, ⟨148, true, (373359/1000000)⟩, ⟨138, true, (150517/500000)⟩, ⟨136, true, (4408/15625)⟩, ⟨359, true, (355801/1000000)⟩, ⟨347, true, (151031/500000)⟩, ⟨126, true, (296327/1000000)⟩, ⟨247, true, (35761/125000)⟩, ⟨239, true, (291123/1000000)⟩, ⟨235, true, (289289/1000000)⟩, ⟨56, true, (71571/250000)⟩, ⟨45, true, (300443/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨267, true, (12511/125000)⟩, ⟨369, true, (37691/250000)⟩, ⟨168, true, (68903/500000)⟩, ⟨567, true, (25071/250000)⟩, ⟨367, true, (6007/62500)⟩, ⟨157, true, (196509/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨147, true, (1799/12500)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79531053311207/125500000000000)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16157799/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51852997713/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19689759073889/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (20861090823/31500500000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨26, false, (11934270513/25000000000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 33, 35, 38, 39, 41, 44, 45, 47, 49, 53, 57, 63, 64, 65, 69, 72, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 116, 118, 119, 122, 123, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135, 136, 138, 140, 141, 142, 143, 145] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [58, 0, 92, 93, 29, 76, 74], ⟨457, true, (133353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 38, 25, 90, 92, 83, 21], ⟨368, true, (115073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 40, 44, 27, 93, 84, 22], ⟨378, true, (80451/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [57, 4, 88, 28, 93, 43], ⟨127, true, (52681/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [57, 74, 6, 0, 92, 43, 22], ⟨479, true, (205169/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 5, 90, 36, 104, 100, 99], ⟨17, true, (1209/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [58, 43, 27, 47, 19, 20], ⟨456, false, (20751/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [59, 45, 87, 30, 20, 21], ⟨457, false, (273533/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, false, (273533/1000000)⟩, ⟨456, false, (20751/100000)⟩, ⟨17, true, (1209/10000)⟩, ⟨479, true, (205169/1000000)⟩, ⟨127, true, (52681/500000)⟩, ⟨378, true, (80451/500000)⟩, ⟨368, true, (115073/1000000)⟩, ⟨457, true, (133353/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [58, 15, 29, 89, 92, 91], ⟨346, true, (28347/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [59, 16, 30, 90, 91, 84, 28], ⟨468, true, (122747/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 81, 45, 90, 93, 47], ⟨147, true, (160889/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,8, false⟩, [59, 81, 8, 91, 62, 57], ⟨478, false, (288921/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [60, 82, 9, 92, 34, 84, 29], ⟨579, true, (164653/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [60, 17, 91, 93, 11, 46, 82], ⟨678, true, (51751/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 0, 4, 87, 88, 1, 31], ⟨569, true, (14389/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,1, true⟩, [60, 84, 25, 5, 98, 35, 94], ⟨136, true, (339867/1000000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (339867/1000000)⟩, ⟨569, true, (14389/100000)⟩, ⟨678, true, (51751/500000)⟩, ⟨579, true, (164653/1000000)⟩, ⟨478, false, (288921/500000)⟩, ⟨147, true, (160889/1000000)⟩, ⟨468, true, (122747/1000000)⟩, ⟨346, true, (28347/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [61, 85, 26, 6, 39, 13, 94], ⟨367, true, (8473/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [60, 86, 2, 23, 44, 108, 43], ⟨236, true, (151453/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 1,7, false⟩, [61, 87, 3, 24, 54, 88, 22], ⟨167, true, (110189/1000000)⟩⟩, ⟨.polynomial 73, [112, 2], ⟨35, true, (367709/500000)⟩⟩, ⟨.polynomial 74, [113, 6], ⟨58, true, (87919/125000)⟩⟩, ⟨.polynomial 75, [94, 2], ⟨124, true, (710039/1000000)⟩⟩, ⟨.polynomial 76, [95, 22], ⟨249, true, (364337/500000)⟩⟩, ⟨.polynomial 77, [96, 4], ⟨134, true, (710039/1000000)⟩⟩]
def state13 : List Endpoint := [⟨134, true, (710039/1000000)⟩, ⟨249, true, (364337/500000)⟩, ⟨124, true, (710039/1000000)⟩, ⟨58, true, (87919/125000)⟩, ⟨35, true, (367709/500000)⟩, ⟨167, true, (110189/1000000)⟩, ⟨236, true, (151453/1000000)⟩, ⟨367, true, (8473/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨134, true, (710039/1000000)⟩, ⟨249, true, (364337/500000)⟩, ⟨124, true, (710039/1000000)⟩, ⟨58, true, (87919/125000)⟩, ⟨35, true, (367709/500000)⟩, ⟨167, true, (110189/1000000)⟩, ⟨236, true, (151453/1000000)⟩, ⟨367, true, (8473/62500)⟩, ⟨136, true, (339867/1000000)⟩, ⟨569, true, (14389/100000)⟩, ⟨678, true, (51751/500000)⟩, ⟨579, true, (164653/1000000)⟩, ⟨147, true, (160889/1000000)⟩, ⟨468, true, (122747/1000000)⟩, ⟨346, true, (28347/250000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (20751/100000)⟩, ⟨17, true, (1209/10000)⟩, ⟨479, true, (205169/1000000)⟩, ⟨378, true, (80451/500000)⟩, ⟨368, true, (115073/1000000)⟩, ⟨457, true, (133353/1000000)⟩, ⟨679, true, (16103/125000)⟩, ⟨237, true, (128379/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨169, true, (19219/125000)⟩, ⟨568, true, (1727/15625)⟩, ⟨156, true, (30041/125000)⟩, ⟨136, false, (483559/1000000)⟩, ⟨36, false, (497211/1000000)⟩, ⟨469, true, (143817/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨13, true, (64329/500000)⟩, ⟨15, true, (64329/500000)⟩, ⟨247, true, (35761/125000)⟩, ⟨56, true, (71571/250000)⟩, ⟨357, false, (293493/500000)⟩, ⟨369, true, (37691/250000)⟩, ⟨168, true, (68903/500000)⟩, ⟨567, true, (25071/250000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19689759073889/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨26, false, (11934270513/25000000000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 36, 39, 40, 49, 52, 54, 56, 57, 58, 61, 63, 64, 67, 68, 69, 70, 73, 74, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 120, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [39, 5], ⟨135, true, (717323/1000000)⟩⟩, ⟨.polynomial 79, [87, 86, 22], ⟨45, true, (319353/1000000)⟩⟩, ⟨.polynomial 80, [88, 19, 14], ⟨14, true, (374789/1000000)⟩⟩, ⟨.polynomial 81, [89, 85, 21], ⟨49, true, (391169/1000000)⟩⟩, ⟨.polynomial 82, [10, 83, 78], ⟨235, true, (337453/1000000)⟩⟩, ⟨.polynomial 83, [28, 82, 77], ⟨239, true, (314379/1000000)⟩⟩, ⟨.polynomial 84, [20, 43, 36], ⟨349, true, (407969/1000000)⟩⟩, ⟨.polynomial 2, [55, 81, 15], ⟨156, false, (110907/250000)⟩⟩]
def state14 : List Endpoint := [⟨156, false, (110907/250000)⟩, ⟨349, true, (407969/1000000)⟩, ⟨239, true, (314379/1000000)⟩, ⟨235, true, (337453/1000000)⟩, ⟨49, true, (391169/1000000)⟩, ⟨14, true, (374789/1000000)⟩, ⟨45, true, (319353/1000000)⟩, ⟨135, true, (717323/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [82, 45, 17], ⟨359, true, (193827/500000)⟩⟩, ⟨.polynomial 86, [82, 28, 74], ⟨138, true, (173451/500000)⟩⟩, ⟨.polynomial 87, [83, 82, 34], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 88, [51, 24, 49], ⟨148, true, (201553/500000)⟩⟩, ⟨.polynomial 89, [79, 25, 22], ⟨478, true, (319249/1000000)⟩⟩, ⟨.polynomial 90, [40, 39, 51], ⟨158, true, (244331/500000)⟩⟩, ⟨.polynomial 91, [53, 40, 24], ⟨578, true, (157157/500000)⟩⟩, ⟨.polynomial 8, [17, 92, 49, 57, 65], ⟨127, true, (13383/125000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (13383/125000)⟩, ⟨578, true, (157157/500000)⟩, ⟨158, true, (244331/500000)⟩, ⟨478, true, (319249/1000000)⟩, ⟨148, true, (201553/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (173451/500000)⟩, ⟨359, true, (193827/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 10, [20, 24, 48, 90, 64], ⟨36, true, (149407/500000)⟩⟩, ⟨.polynomial 12, [93, 25, 17, 91, 65], ⟨346, true, (30807/250000)⟩⟩, ⟨.polynomial 13, [94, 8, 93, 17, 67], ⟨358, true, (1953/15625)⟩⟩, ⟨.polynomial 92, [16, 99, 106, 21, 82], ⟨146, true, (149909/1000000)⟩⟩, ⟨.polynomial 14, [107, 21, 16, 100, 83], ⟨469, true, (38687/250000)⟩⟩, ⟨.polynomial 93, [25, 90, 19, 2, 76], ⟨345, true, (30893/250000)⟩⟩, ⟨.polynomial 15, [55, 96, 57, 21, 82], ⟨156, true, (123973/500000)⟩⟩, ⟨.polynomial 16, [58, 4, 26, 97, 83], ⟨568, true, (57727/500000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (57727/500000)⟩, ⟨156, true, (123973/500000)⟩, ⟨345, true, (30893/250000)⟩, ⟨469, true, (38687/250000)⟩, ⟨146, true, (149909/1000000)⟩, ⟨358, true, (1953/15625)⟩, ⟨346, true, (30807/250000)⟩, ⟨36, true, (149407/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [112, 65, 108, 26, 82], ⟨129, true, (20329/200000)⟩⟩, ⟨.polynomial 18, [25, 91, 14, 96, 73], ⟨149, true, (14679/125000)⟩⟩, ⟨.polynomial 94, [26, 31, 99, 6, 54], ⟨147, true, (47657/250000)⟩⟩, ⟨.polynomial 95, [26, 32, 100, 4, 55], ⟨157, true, (105571/500000)⟩⟩, ⟨.polynomial 21, [18, 94, 17, 14, 76], ⟨189, true, (101679/500000)⟩⟩, ⟨.polynomial 96, [116, 108, 64, 109, 45], ⟨26, true, (2656/15625)⟩⟩, ⟨.polynomial 96, [92, 46, 117, 109, 65], ⟨246, false, (315807/1000000)⟩⟩, ⟨.polynomial 97, [117, 109, 116, 65, 46], ⟨27, true, (16111/125000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (16111/125000)⟩, ⟨246, false, (315807/1000000)⟩, ⟨26, true, (2656/15625)⟩, ⟨189, true, (101679/500000)⟩, ⟨157, true, (105571/500000)⟩, ⟨147, true, (47657/250000)⟩, ⟨149, true, (14679/125000)⟩, ⟨129, true, (20329/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 98, [118, 4, 117, 5, 47], ⟨17, true, (683/5000)⟩⟩, ⟨.polynomial 99, [119, 18, 118, 20, 48], ⟨78, true, (13463/62500)⟩⟩, ⟨.polynomial 100, [120, 45, 119, 52, 49], ⟨79, true, (125737/1000000)⟩⟩, ⟨.polynomial 101, [109, 31, 72, 33, 26, 122, 96], ⟨569, true, (29329/200000)⟩⟩, ⟨.polynomial 24, [35, 119, 44, 121, 110, 3, 28], ⟨37, true, (12513/50000)⟩⟩, ⟨.polynomial 26, [25, 31, 27, 38, 112, 12, 86], ⟨289, true, (443767/1000000)⟩⟩, ⟨.polynomial 102, [43, 16, 105, 37, 11, 112, 74], ⟨146, true, (167049/1000000)⟩⟩, ⟨.polynomial 29, [103, 38, 10, 113, 64, 20, 86], ⟨168, true, (139233/1000000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (139233/1000000)⟩, ⟨146, true, (167049/1000000)⟩, ⟨289, true, (443767/1000000)⟩, ⟨37, true, (12513/50000)⟩, ⟨569, true, (29329/200000)⟩, ⟨79, true, (125737/1000000)⟩, ⟨78, true, (13463/62500)⟩, ⟨17, true, (683/5000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨168, true, (139233/1000000)⟩, ⟨146, true, (167049/1000000)⟩, ⟨289, true, (443767/1000000)⟩, ⟨37, true, (12513/50000)⟩, ⟨569, true, (29329/200000)⟩, ⟨79, true, (125737/1000000)⟩, ⟨78, true, (13463/62500)⟩, ⟨17, true, (683/5000)⟩, ⟨27, true, (16111/125000)⟩, ⟨246, false, (315807/1000000)⟩, ⟨26, true, (2656/15625)⟩, ⟨147, true, (47657/250000)⟩, ⟨149, true, (14679/125000)⟩, ⟨129, true, (20329/200000)⟩, ⟨568, true, (57727/500000)⟩, ⟨345, true, (30893/250000)⟩, ⟨469, true, (38687/250000)⟩, ⟨358, true, (1953/15625)⟩, ⟨346, true, (30807/250000)⟩, ⟨36, true, (149407/500000)⟩, ⟨127, true, (13383/125000)⟩, ⟨158, true, (244331/500000)⟩, ⟨478, true, (319249/1000000)⟩, ⟨148, true, (201553/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (173451/500000)⟩, ⟨349, true, (407969/1000000)⟩, ⟨239, true, (314379/1000000)⟩, ⟨235, true, (337453/1000000)⟩, ⟨45, true, (319353/1000000)⟩, ⟨135, true, (717323/1000000)⟩, ⟨134, true, (710039/1000000)⟩, ⟨249, true, (364337/500000)⟩, ⟨124, true, (710039/1000000)⟩, ⟨58, true, (87919/125000)⟩, ⟨35, true, (367709/500000)⟩, ⟨167, true, (110189/1000000)⟩, ⟨367, true, (8473/62500)⟩, ⟨136, true, (339867/1000000)⟩, ⟨678, true, (51751/500000)⟩, ⟨579, true, (164653/1000000)⟩, ⟨468, true, (122747/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨378, true, (80451/500000)⟩, ⟨368, true, (115073/1000000)⟩, ⟨679, true, (16103/125000)⟩, ⟨169, true, (19219/125000)⟩, ⟨136, false, (483559/1000000)⟩, ⟨36, false, (497211/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨247, true, (35761/125000)⟩, ⟨56, true, (71571/250000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19689759073889/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 53, 55, 59, 60, 62, 65, 68, 69, 71, 74, 75, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [50, 46, 83, 1, 32, 36, 49], ⟨479, true, (224997/1000000)⟩⟩, ⟨.polynomial 32, [36, 37, 82, 8, 52, 81, 49], ⟨157, true, (60519/250000)⟩⟩, ⟨.polynomial 34, [31, 74, 92, 25, 93, 23, 64], ⟨457, true, (149583/1000000)⟩⟩, ⟨.polynomial 35, [54, 75, 91, 24, 93, 3, 65], ⟨567, true, (28227/250000)⟩⟩, ⟨.polynomial 103, [33, 43, 94, 45, 95, 18, 46], ⟨68, true, (201827/1000000)⟩⟩, ⟨.polynomial 42, [35, 76, 78, 49, 29, 19, 61], ⟨168, true, (148611/1000000)⟩⟩, ⟨.polynomial 43, [37, 77, 31, 22, 88, 52, 61], ⟨369, true, (177977/1000000)⟩⟩, ⟨.polynomial 44, [19, 50, 31, 29, 33, 79, 64], ⟨789, true, (86827/500000)⟩⟩]
def state19 : List Endpoint := [⟨789, true, (86827/500000)⟩, ⟨369, true, (177977/1000000)⟩, ⟨168, true, (148611/1000000)⟩, ⟨68, true, (201827/1000000)⟩, ⟨567, true, (28227/250000)⟩, ⟨457, true, (149583/1000000)⟩, ⟨157, true, (60519/250000)⟩, ⟨479, true, (224997/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [94, 0, 82, 10, 58, 79, 62], ⟨267, true, (61231/500000)⟩⟩, ⟨.polynomial 104, [17, 99, 93], ⟨25, true, (39361/125000)⟩⟩, ⟨.polynomial 47, [78, 29, 91], ⟨56, false, (484681/1000000)⟩⟩, ⟨.polynomial 48, [79, 14, 101], ⟨357, false, (106647/200000)⟩⟩, ⟨.polynomial 49, [103, 102, 9], ⟨45, true, (335583/1000000)⟩⟩, ⟨.polynomial 51, [104, 18, 12], ⟨49, true, (221867/500000)⟩⟩, ⟨.polynomial 52, [104, 102, 10], ⟨56, true, (74727/250000)⟩⟩, ⟨.polynomial 105, [22, 103, 51], ⟨16, true, (339789/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (339789/1000000)⟩, ⟨56, true, (74727/250000)⟩, ⟨49, true, (221867/500000)⟩, ⟨45, true, (335583/1000000)⟩, ⟨357, false, (106647/200000)⟩, ⟨56, false, (484681/1000000)⟩, ⟨25, true, (39361/125000)⟩, ⟨267, true, (61231/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 106, [23, 22, 88], ⟨18, true, (27813/62500)⟩⟩, ⟨.polynomial 53, [105, 22, 62], ⟨69, true, (347561/1000000)⟩⟩, ⟨.polynomial 107, [77, 104, 19], ⟨126, false, (308223/500000)⟩⟩, ⟨.polynomial 56, [105, 10, 93], ⟨247, true, (154231/500000)⟩⟩, ⟨.polynomial 59, [40, 11, 56], ⟨126, true, (67943/200000)⟩⟩, ⟨.polynomial 60, [39, 58, 95], ⟨347, true, (87949/250000)⟩⟩, ⟨.polynomial 61, [103, 59, 18], ⟨357, true, (85369/250000)⟩⟩, ⟨.polynomial 62, [104, 16, 27], ⟨359, true, (208811/500000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (208811/500000)⟩, ⟨357, true, (85369/250000)⟩, ⟨347, true, (87949/250000)⟩, ⟨126, true, (67943/200000)⟩, ⟨247, true, (154231/500000)⟩, ⟨126, false, (308223/500000)⟩, ⟨69, true, (347561/1000000)⟩, ⟨18, true, (27813/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 108, [20, 38, 63], ⟨578, true, (41483/125000)⟩⟩, ⟨.polynomial 109, [9, 72], ⟨13, true, (7167/40000)⟩⟩, ⟨.polynomial 68, [10, 15], ⟨15, true, (89401/500000)⟩⟩, ⟨.polynomial 110, [55, 87], ⟨234, true, (130441/1000000)⟩⟩, ⟨.polynomial 71, [59], ⟨145, false, (289961/1000000)⟩⟩, ⟨.polynomial 72, [44], ⟨135, false, (219107/250000)⟩⟩, ⟨.polynomial 72, [60], ⟨345, false, (282677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [101, 117, 123, 41, 17, 63], ⟨469, true, (40503/250000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (40503/250000)⟩, ⟨345, false, (282677/1000000)⟩, ⟨135, false, (219107/250000)⟩, ⟨145, false, (289961/1000000)⟩, ⟨234, true, (130441/1000000)⟩, ⟨15, true, (89401/500000)⟩, ⟨13, true, (7167/40000)⟩, ⟨578, true, (41483/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [100, 113, 17, 51, 100], ⟨36, false, (484587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [101, 114, 18, 52, 7, 3], ⟨136, false, (465539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [102, 115, 19, 53, 7, 64], ⟨156, true, (131799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [103, 116, 20, 54, 69, 52], ⟨568, true, (58627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [104, 117, 21, 55, 19, 61, 89], ⟨168, false, (28907/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 118, 22, 56, 126, 61, 110], ⟨169, true, (163161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [106, 15, 128, 41, 107, 7], ⟨347, false, (290469/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [107, 16, 129, 42, 128, 63, 112], ⟨179, true, (114829/1000000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (114829/1000000)⟩, ⟨347, false, (290469/500000)⟩, ⟨169, true, (163161/1000000)⟩, ⟨168, false, (28907/100000)⟩, ⟨568, true, (58627/500000)⟩, ⟨156, true, (131799/500000)⟩, ⟨136, false, (465539/1000000)⟩, ⟨36, false, (484587/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨179, true, (114829/1000000)⟩, ⟨347, false, (290469/500000)⟩, ⟨169, true, (163161/1000000)⟩, ⟨168, false, (28907/100000)⟩, ⟨568, true, (58627/500000)⟩, ⟨156, true, (131799/500000)⟩, ⟨136, false, (465539/1000000)⟩, ⟨36, false, (484587/1000000)⟩, ⟨469, true, (40503/250000)⟩, ⟨345, false, (282677/1000000)⟩, ⟨135, false, (219107/250000)⟩, ⟨145, false, (289961/1000000)⟩, ⟨234, true, (130441/1000000)⟩, ⟨15, true, (89401/500000)⟩, ⟨578, true, (41483/125000)⟩, ⟨359, true, (208811/500000)⟩, ⟨357, true, (85369/250000)⟩, ⟨347, true, (87949/250000)⟩, ⟨126, true, (67943/200000)⟩, ⟨247, true, (154231/500000)⟩, ⟨126, false, (308223/500000)⟩, ⟨69, true, (347561/1000000)⟩, ⟨18, true, (27813/62500)⟩, ⟨56, true, (74727/250000)⟩, ⟨45, true, (335583/1000000)⟩, ⟨357, false, (106647/200000)⟩, ⟨25, true, (39361/125000)⟩, ⟨267, true, (61231/500000)⟩, ⟨369, true, (177977/1000000)⟩, ⟨168, true, (148611/1000000)⟩, ⟨68, true, (201827/1000000)⟩, ⟨567, true, (28227/250000)⟩, ⟨157, true, (60519/250000)⟩, ⟨479, true, (224997/1000000)⟩, ⟨146, true, (167049/1000000)⟩, ⟨37, true, (12513/50000)⟩, ⟨79, true, (125737/1000000)⟩, ⟨78, true, (13463/62500)⟩, ⟨17, true, (683/5000)⟩, ⟨246, false, (315807/1000000)⟩, ⟨147, true, (47657/250000)⟩, ⟨149, true, (14679/125000)⟩, ⟨129, true, (20329/200000)⟩, ⟨345, true, (30893/250000)⟩, ⟨346, true, (30807/250000)⟩, ⟨127, true, (13383/125000)⟩, ⟨478, true, (319249/1000000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (173451/500000)⟩, ⟨239, true, (314379/1000000)⟩, ⟨235, true, (337453/1000000)⟩, ⟨135, true, (717323/1000000)⟩, ⟨134, true, (710039/1000000)⟩, ⟨249, true, (364337/500000)⟩, ⟨124, true, (710039/1000000)⟩, ⟨167, true, (110189/1000000)⟩, ⟨367, true, (8473/62500)⟩, ⟨136, true, (339867/1000000)⟩, ⟨579, true, (164653/1000000)⟩, ⟨368, true, (115073/1000000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 33, 34, 35, 36, 38, 39, 41, 43, 45, 46, 47, 49, 51, 52, 53, 55, 58, 60, 62, 64, 65, 67, 68, 70, 71, 72, 73, 76, 77, 78, 80, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [74, 84, 36, 35, 30, 59, 76], ⟨678, true, (21733/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 15, 38, 95, 99, 51, 92], ⟨237, true, (153077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 6,9, false⟩, [71, 79, 39, 40, 23, 4, 78], ⟨679, true, (144511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 37, 21, 93, 94, 90, 51], ⟨368, true, (5997/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 44, 49, 23, 95, 91, 52], ⟨378, true, (91177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [71, 38, 93, 24, 59, 47], ⟨127, true, (111109/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [26, 61, 33, 0, 59, 47, 14], ⟨479, true, (9389/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [8, 86, 63, 51, 22, 87, 65], ⟨569, true, (80083/500000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (80083/500000)⟩, ⟨479, true, (9389/40000)⟩, ⟨127, true, (111109/1000000)⟩, ⟨378, true, (91177/500000)⟩, ⟨368, true, (5997/50000)⟩, ⟨679, true, (144511/1000000)⟩, ⟨237, true, (153077/1000000)⟩, ⟨678, true, (21733/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [18, 13, 65, 94, 83, 21], ⟨56, false, (212311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [19, 14, 66, 95, 52, 61], ⟨346, true, (123263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [20, 15, 67, 96, 19, 21], ⟨456, false, (5479/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [21, 43, 96, 27, 20, 22], ⟨457, false, (257181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [37, 43, 68, 98, 99, 93, 58], ⟨468, true, (132459/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [19, 68, 69, 98, 25, 80, 52], ⟨247, false, (263077/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 69, 70, 99, 29, 92, 6], ⟨579, true, (45813/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [77, 91, 23, 2, 32, 10, 99], ⟨367, true, (5967/40000)⟩⟩]
def state25 : List Endpoint := [⟨367, true, (5967/40000)⟩, ⟨579, true, (45813/250000)⟩, ⟨247, false, (263077/500000)⟩, ⟨468, true, (132459/1000000)⟩, ⟨457, false, (257181/1000000)⟩, ⟨456, false, (5479/31250)⟩, ⟨346, true, (123263/1000000)⟩, ⟨56, false, (212311/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨367, true, (5967/40000)⟩, ⟨579, true, (45813/250000)⟩, ⟨247, false, (263077/500000)⟩, ⟨468, true, (132459/1000000)⟩, ⟨457, false, (257181/1000000)⟩, ⟨456, false, (5479/31250)⟩, ⟨346, true, (123263/1000000)⟩, ⟨56, false, (212311/500000)⟩, ⟨569, true, (80083/500000)⟩, ⟨479, true, (9389/40000)⟩, ⟨378, true, (91177/500000)⟩, ⟨368, true, (5997/50000)⟩, ⟨679, true, (144511/1000000)⟩, ⟨237, true, (153077/1000000)⟩, ⟨678, true, (21733/200000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨169, true, (163161/1000000)⟩, ⟨168, false, (28907/100000)⟩, ⟨568, true, (58627/500000)⟩, ⟨136, false, (465539/1000000)⟩, ⟨36, false, (484587/1000000)⟩, ⟨469, true, (40503/250000)⟩, ⟨135, false, (219107/250000)⟩, ⟨15, true, (89401/500000)⟩, ⟨247, true, (154231/500000)⟩, ⟨18, true, (27813/62500)⟩, ⟨56, true, (74727/250000)⟩, ⟨45, true, (335583/1000000)⟩, ⟨357, false, (106647/200000)⟩, ⟨25, true, (39361/125000)⟩, ⟨369, true, (177977/1000000)⟩, ⟨168, true, (148611/1000000)⟩, ⟨567, true, (28227/250000)⟩, ⟨157, true, (60519/250000)⟩, ⟨146, true, (167049/1000000)⟩, ⟨79, true, (125737/1000000)⟩, ⟨17, true, (683/5000)⟩, ⟨149, true, (14679/125000)⟩, ⟨345, true, (30893/250000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (173451/500000)⟩, ⟨239, true, (314379/1000000)⟩, ⟨235, true, (337453/1000000)⟩, ⟨135, true, (717323/1000000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 29, 35, 38, 39, 40, 41, 42, 44, 45, 47, 48, 50, 52, 54, 57, 59, 63, 64, 65, 66, 67, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [44, 59, 8, 18, 42, 73, 41], ⟨236, true, (40971/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,1, true⟩, [45, 60, 9, 19, 44, 41, 40], ⟨136, true, (366637/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 1,7, false⟩, [46, 61, 10, 20, 35, 62, 17], ⟨167, true, (116909/1000000)⟩⟩, ⟨.polynomial 73, [77, 3], ⟨35, true, (29961/40000)⟩⟩, ⟨.polynomial 74, [78, 18], ⟨58, true, (141703/200000)⟩⟩, ⟨.polynomial 75, [67, 2], ⟨124, true, (716759/1000000)⟩⟩, ⟨.polynomial 76, [68, 18], ⟨249, true, (744361/1000000)⟩⟩, ⟨.polynomial 77, [69, 4], ⟨134, true, (716759/1000000)⟩⟩]
def state26 : List Endpoint := [⟨134, true, (716759/1000000)⟩, ⟨249, true, (744361/1000000)⟩, ⟨124, true, (716759/1000000)⟩, ⟨58, true, (141703/200000)⟩, ⟨35, true, (29961/40000)⟩, ⟨167, true, (116909/1000000)⟩, ⟨136, true, (366637/1000000)⟩, ⟨236, true, (40971/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [40, 5], ⟨135, true, (736667/1000000)⟩⟩, ⟨.polynomial 111, [45, 83, 6], ⟨16, true, (346509/1000000)⟩⟩, ⟨.polynomial 112, [84, 45, 22], ⟨69, true, (22703/62500)⟩⟩, ⟨.polynomial 82, [10, 82, 79], ⟨235, true, (87471/250000)⟩⟩, ⟨.polynomial 83, [25, 82, 78], ⟨239, true, (339077/1000000)⟩⟩, ⟨.polynomial 84, [19, 43, 34], ⟨349, true, (115813/250000)⟩⟩, ⟨.polynomial 2, [36, 82, 12], ⟨156, false, (416791/1000000)⟩⟩, ⟨.polynomial 113, [34, 15, 12], ⟨137, false, (39891/200000)⟩⟩]
def state27 : List Endpoint := [⟨137, false, (39891/200000)⟩, ⟨156, false, (416791/1000000)⟩, ⟨349, true, (115813/250000)⟩, ⟨239, true, (339077/1000000)⟩, ⟨235, true, (87471/250000)⟩, ⟨69, true, (22703/62500)⟩, ⟨16, true, (346509/1000000)⟩, ⟨135, true, (736667/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 86, [83, 26, 76], ⟨138, true, (184177/500000)⟩⟩, ⟨.polynomial 87, [84, 83, 32], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 88, [52, 21, 49], ⟨148, true, (448119/1000000)⟩⟩, ⟨.polynomial 89, [81, 22, 33], ⟨478, true, (83531/250000)⟩⟩, ⟨.polynomial 91, [52, 38, 34], ⟨578, true, (338827/1000000)⟩⟩, ⟨.polynomial 12, [59, 19, 13, 89, 43], ⟨346, true, (127751/1000000)⟩⟩, ⟨.polynomial 13, [60, 5, 91, 13, 71], ⟨358, true, (26019/200000)⟩⟩, ⟨.polynomial 114, [95, 32, 16, 85, 25], ⟨469, true, (173057/1000000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (173057/1000000)⟩, ⟨358, true, (26019/200000)⟩, ⟨346, true, (127751/1000000)⟩, ⟨578, true, (338827/1000000)⟩, ⟨478, true, (83531/250000)⟩, ⟨148, true, (448119/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (184177/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 93, [20, 87, 51, 1, 77], ⟨345, true, (32321/250000)⟩⟩, ⟨.polynomial 16, [51, 2, 20, 93, 83], ⟨568, true, (59771/500000)⟩⟩, ⟨.polynomial 17, [105, 63, 101, 20, 82], ⟨129, true, (103029/1000000)⟩⟩, ⟨.polynomial 18, [19, 88, 9, 92, 49], ⟨149, true, (118449/1000000)⟩⟩, ⟨.polynomial 94, [20, 25, 95, 62, 47], ⟨147, true, (26671/125000)⟩⟩, ⟨.polynomial 96, [107, 100, 55, 101, 34], ⟨26, true, (207881/1000000)⟩⟩, ⟨.polynomial 115, [56, 28, 20, 98, 15], ⟨36, true, (340257/1000000)⟩⟩, ⟨.polynomial 115, [57, 29, 21, 99, 51], ⟨156, true, (292653/1000000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (292653/1000000)⟩, ⟨36, true, (340257/1000000)⟩, ⟨26, true, (207881/1000000)⟩, ⟨147, true, (26671/125000)⟩, ⟨149, true, (118449/1000000)⟩, ⟨129, true, (103029/1000000)⟩, ⟨568, true, (59771/500000)⟩, ⟨345, true, (32321/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 116, [58, 62, 21, 100, 52], ⟨569, true, (89747/500000)⟩⟩, ⟨.polynomial 98, [110, 66, 109, 4, 37], ⟨17, true, (82347/500000)⟩⟩, ⟨.polynomial 99, [111, 13, 110, 14, 38], ⟨78, true, (243347/1000000)⟩⟩, ⟨.polynomial 100, [112, 36, 111, 44, 39], ⟨79, true, (30229/200000)⟩⟩, ⟨.polynomial 24, [27, 110, 34, 112, 104, 2, 21], ⟨37, true, (70733/250000)⟩⟩, ⟨.polynomial 26, [18, 24, 20, 30, 106, 10, 86], ⟨289, true, (497113/1000000)⟩⟩, ⟨.polynomial 102, [35, 13, 100, 29, 9, 106, 66], ⟨146, true, (194037/1000000)⟩⟩, ⟨.polynomial 117, [119, 72, 27, 5, 68, 106, 97], ⟨127, true, (124839/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (124839/1000000)⟩, ⟨146, true, (194037/1000000)⟩, ⟨289, true, (497113/1000000)⟩, ⟨37, true, (70733/250000)⟩, ⟨79, true, (30229/200000)⟩, ⟨78, true, (243347/1000000)⟩, ⟨17, true, (82347/500000)⟩, ⟨569, true, (89747/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [36, 37, 108, 6, 66, 107, 60], ⟨157, true, (134839/500000)⟩⟩, ⟨.polynomial 33, [37, 72, 109, 66, 67, 24, 61], ⟨158, true, (542323/1000000)⟩⟩, ⟨.polynomial 34, [69, 102, 118, 23, 119, 0, 94], ⟨457, true, (81887/500000)⟩⟩, ⟨.polynomial 35, [69, 103, 117, 1, 119, 74, 95], ⟨567, true, (122253/1000000)⟩⟩, ⟨.polynomial 103, [71, 58, 120, 47, 121, 18, 48], ⟨68, true, (116459/500000)⟩⟩, ⟨.polynomial 118, [68, 104, 106, 0, 120, 19, 62], ⟨59, true, (85459/500000)⟩⟩, ⟨.polynomial 42, [37, 105, 107, 57, 28, 20, 94], ⟨168, true, (38389/250000)⟩⟩, ⟨.polynomial 43, [39, 106, 30, 23, 116, 63, 94], ⟨369, true, (96667/500000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (96667/500000)⟩, ⟨168, true, (38389/250000)⟩, ⟨59, true, (85459/500000)⟩, ⟨68, true, (116459/500000)⟩, ⟨567, true, (122253/1000000)⟩, ⟨457, true, (81887/500000)⟩, ⟨158, true, (542323/1000000)⟩, ⟨157, true, (134839/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨369, true, (96667/500000)⟩, ⟨168, true, (38389/250000)⟩, ⟨59, true, (85459/500000)⟩, ⟨68, true, (116459/500000)⟩, ⟨567, true, (122253/1000000)⟩, ⟨457, true, (81887/500000)⟩, ⟨157, true, (134839/500000)⟩, ⟨127, true, (124839/1000000)⟩, ⟨146, true, (194037/1000000)⟩, ⟨289, true, (497113/1000000)⟩, ⟨37, true, (70733/250000)⟩, ⟨79, true, (30229/200000)⟩, ⟨78, true, (243347/1000000)⟩, ⟨17, true, (82347/500000)⟩, ⟨569, true, (89747/500000)⟩, ⟨156, true, (292653/1000000)⟩, ⟨36, true, (340257/1000000)⟩, ⟨26, true, (207881/1000000)⟩, ⟨147, true, (26671/125000)⟩, ⟨149, true, (118449/1000000)⟩, ⟨129, true, (103029/1000000)⟩, ⟨345, true, (32321/250000)⟩, ⟨358, true, (26019/200000)⟩, ⟨346, true, (127751/1000000)⟩, ⟨478, true, (83531/250000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (184177/500000)⟩, ⟨137, false, (39891/200000)⟩, ⟨349, true, (115813/250000)⟩, ⟨239, true, (339077/1000000)⟩, ⟨235, true, (87471/250000)⟩, ⟨134, true, (716759/1000000)⟩, ⟨249, true, (744361/1000000)⟩, ⟨58, true, (141703/200000)⟩, ⟨167, true, (116909/1000000)⟩, ⟨136, true, (366637/1000000)⟩, ⟨236, true, (40971/250000)⟩, ⟨367, true, (5967/40000)⟩, ⟨456, false, (5479/31250)⟩, ⟨56, false, (212311/500000)⟩, ⟨378, true, (91177/500000)⟩, ⟨368, true, (5997/50000)⟩, ⟨679, true, (144511/1000000)⟩, ⟨247, true, (154231/500000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 30, 31, 32, 34, 35, 36, 40, 41, 43, 45, 46, 47, 48, 53, 55, 58, 59, 60, 72, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 44, [19, 40, 25, 24, 28, 59, 48], ⟨789, true, (188473/1000000)⟩⟩, ⟨.polynomial 46, [72, 0, 62, 10, 44, 59, 47], ⟨267, true, (67367/500000)⟩⟩, ⟨.polynomial 119, [19, 79, 73], ⟨24, true, (393881/1000000)⟩⟩, ⟨.polynomial 48, [60, 13, 78], ⟨357, false, (500563/1000000)⟩⟩, ⟨.polynomial 120, [14, 17, 31], ⟨13, true, (248171/1000000)⟩⟩, ⟨.polynomial 121, [15, 16, 70], ⟨39, true, (527077/1000000)⟩⟩, ⟨.polynomial 122, [83, 45, 44], ⟨45, false, (10139/20000)⟩⟩, ⟨.polynomial 49, [83, 82, 12], ⟨45, true, (174887/500000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (174887/500000)⟩, ⟨45, false, (10139/20000)⟩, ⟨39, true, (527077/1000000)⟩, ⟨13, true, (248171/1000000)⟩, ⟨357, false, (500563/1000000)⟩, ⟨24, true, (393881/1000000)⟩, ⟨267, true, (67367/500000)⟩, ⟨789, true, (188473/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 123, [84, 21, 26], ⟨14, true, (235531/500000)⟩⟩, ⟨.polynomial 52, [84, 82, 13], ⟨56, true, (308253/1000000)⟩⟩, ⟨.polynomial 106, [23, 22, 69], ⟨18, true, (501041/1000000)⟩⟩, ⟨.polynomial 53, [84, 22, 53], ⟨69, true, (24291/62500)⟩⟩, ⟨.polynomial 107, [61, 83, 20], ⟨126, false, (294729/500000)⟩⟩, ⟨.polynomial 56, [84, 11, 74], ⟨247, true, (160367/500000)⟩⟩, ⟨.polynomial 59, [21, 12, 48], ⟨126, true, (188241/500000)⟩⟩, ⟨.polynomial 60, [38, 52, 76], ⟨347, true, (184963/500000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (184963/500000)⟩, ⟨126, true, (188241/500000)⟩, ⟨247, true, (160367/500000)⟩, ⟨126, false, (294729/500000)⟩, ⟨69, true, (24291/62500)⟩, ⟨18, true, (501041/1000000)⟩, ⟨56, true, (308253/1000000)⟩, ⟨14, true, (235531/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 124, [83, 51, 31], ⟨135, true, (75229/100000)⟩⟩, ⟨.polynomial 61, [84, 54, 21], ⟨357, true, (91107/250000)⟩⟩, ⟨.polynomial 62, [85, 18, 32], ⟨359, true, (116457/250000)⟩⟩, ⟨.polynomial 125, [10, 12], ⟨15, true, (118813/500000)⟩⟩, ⟨.polynomial 71, [51], ⟨145, false, (283241/1000000)⟩⟩, ⟨.polynomial 72, [42], ⟨135, false, (217679/250000)⟩⟩, ⟨.polynomial 72, [5], ⟨345, false, (24771/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [80, 90, 13, 39, 80], ⟨36, false, (237621/500000)⟩⟩]
def state34 : List Endpoint := [⟨36, false, (237621/500000)⟩, ⟨345, false, (24771/100000)⟩, ⟨135, false, (217679/250000)⟩, ⟨145, false, (283241/1000000)⟩, ⟨15, true, (118813/500000)⟩, ⟨359, true, (116457/250000)⟩, ⟨357, true, (91107/250000)⟩, ⟨135, true, (75229/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [81, 91, 14, 40, 19, 2], ⟨136, false, (445777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, false⟩, [82, 92, 15, 41, 19, 72], ⟨369, false, (7047/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [83, 93, 16, 42, 59, 48], ⟨568, true, (120929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, false⟩, [84, 94, 17, 43, 29, 8], ⟨569, true, (181961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [85, 95, 18, 44, 17, 54, 73], ⟨168, false, (52623/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 96, 19, 45, 103, 54, 89], ⟨169, true, (166091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [87, 12, 105, 40, 87], ⟨37, false, (419067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 13, 106, 41, 105, 56, 91], ⟨179, true, (115051/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (115051/1000000)⟩, ⟨37, false, (419067/1000000)⟩, ⟨169, true, (166091/1000000)⟩, ⟨168, false, (52623/200000)⟩, ⟨569, true, (181961/1000000)⟩, ⟨568, true, (120929/1000000)⟩, ⟨369, false, (7047/20000)⟩, ⟨136, false, (445777/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [88, 97, 43, 42, 35, 73, 90], ⟨678, true, (113753/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [72, 37, 106, 108, 112, 63, 69], ⟨237, true, (164787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 6,9, false⟩, [85, 93, 46, 47, 22, 4, 92], ⟨679, true, (153137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [84, 43, 20, 106, 107, 103, 61], ⟨368, true, (15277/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [85, 44, 21, 107, 68, 55], ⟨469, true, (177353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [86, 55, 44, 23, 109, 105, 63], ⟨378, true, (193759/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [25, 72, 36, 45, 70, 57, 1], ⟨479, true, (255063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [87, 47, 74, 62, 118, 36, 117], ⟨26, true, (109429/500000)⟩⟩]
def state36 : List Endpoint := [⟨26, true, (109429/500000)⟩, ⟨479, true, (255063/1000000)⟩, ⟨378, true, (193759/1000000)⟩, ⟨469, true, (177353/1000000)⟩, ⟨368, true, (15277/125000)⟩, ⟨679, true, (153137/1000000)⟩, ⟨237, true, (164787/1000000)⟩, ⟨678, true, (113753/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨26, true, (109429/500000)⟩, ⟨479, true, (255063/1000000)⟩, ⟨378, true, (193759/1000000)⟩, ⟨469, true, (177353/1000000)⟩, ⟨368, true, (15277/125000)⟩, ⟨679, true, (153137/1000000)⟩, ⟨237, true, (164787/1000000)⟩, ⟨678, true, (113753/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨37, false, (419067/1000000)⟩, ⟨169, true, (166091/1000000)⟩, ⟨168, false, (52623/200000)⟩, ⟨569, true, (181961/1000000)⟩, ⟨568, true, (120929/1000000)⟩, ⟨369, false, (7047/20000)⟩, ⟨136, false, (445777/1000000)⟩, ⟨36, false, (237621/500000)⟩, ⟨345, false, (24771/100000)⟩, ⟨135, false, (217679/250000)⟩, ⟨145, false, (283241/1000000)⟩, ⟨15, true, (118813/500000)⟩, ⟨359, true, (116457/250000)⟩, ⟨357, true, (91107/250000)⟩, ⟨135, true, (75229/100000)⟩, ⟨347, true, (184963/500000)⟩, ⟨247, true, (160367/500000)⟩, ⟨18, true, (501041/1000000)⟩, ⟨56, true, (308253/1000000)⟩, ⟨45, true, (174887/500000)⟩, ⟨13, true, (248171/1000000)⟩, ⟨357, false, (500563/1000000)⟩, ⟨267, true, (67367/500000)⟩, ⟨369, true, (96667/500000)⟩, ⟨168, true, (38389/250000)⟩, ⟨68, true, (116459/500000)⟩, ⟨567, true, (122253/1000000)⟩, ⟨157, true, (134839/500000)⟩, ⟨127, true, (124839/1000000)⟩, ⟨146, true, (194037/1000000)⟩, ⟨79, true, (30229/200000)⟩, ⟨17, true, (82347/500000)⟩, ⟨156, true, (292653/1000000)⟩, ⟨129, true, (103029/1000000)⟩, ⟨345, true, (32321/250000)⟩, ⟨478, true, (83531/250000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (184177/500000)⟩, ⟨239, true, (339077/1000000)⟩, ⟨235, true, (87471/250000)⟩, ⟨134, true, (716759/1000000)⟩, ⟨167, true, (116909/1000000)⟩, ⟨136, true, (366637/1000000)⟩, ⟨367, true, (5967/40000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 32, 35, 36, 38, 40, 41, 43, 44, 46, 47, 48, 51, 53, 55, 60, 61, 64, 65, 66, 69, 70, 71, 74, 75, 77, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [18, 41, 51, 75, 65, 20], ⟨56, false, (388427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [19, 42, 52, 76, 44, 50], ⟨346, true, (65497/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [20, 43, 53, 77, 19, 21], ⟨456, false, (76017/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [21, 39, 77, 25, 20, 22], ⟨457, false, (3781/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [34, 39, 56, 79, 80, 74, 48], ⟨468, true, (68899/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 55, 57, 79, 26, 73, 17], ⟨579, true, (26167/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [60, 72, 9, 1, 30, 8, 79], ⟨367, true, (78289/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [60, 73, 19, 20, 55, 87, 54], ⟨236, true, (171099/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (171099/1000000)⟩, ⟨367, true, (78289/500000)⟩, ⟨579, true, (26167/125000)⟩, ⟨468, true, (68899/500000)⟩, ⟨457, false, (3781/15625)⟩, ⟨456, false, (76017/500000)⟩, ⟨346, true, (65497/500000)⟩, ⟨56, false, (388427/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,9,8), 6, 3,1, true⟩, [61, 74, 20, 21, 31, 54, 53], ⟨136, true, (189919/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 1,7, false⟩, [62, 75, 21, 22, 45, 76, 17], ⟨167, true, (120801/1000000)⟩⟩, ⟨.polynomial 73, [91, 3], ⟨35, true, (189107/250000)⟩⟩, ⟨.polynomial 76, [80, 16], ⟨249, true, (752987/1000000)⟩⟩, ⟨.polynomial 77, [81, 2], ⟨134, true, (720651/1000000)⟩⟩, ⟨.polynomial 126, [13, 98, 92], ⟨24, true, (202429/500000)⟩⟩, ⟨.polynomial 127, [99, 48, 9], ⟨48, true, (115929/250000)⟩⟩, ⟨.polynomial 111, [55, 96, 5], ⟨16, true, (75699/200000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (75699/200000)⟩, ⟨48, true, (115929/250000)⟩, ⟨24, true, (202429/500000)⟩, ⟨134, true, (720651/1000000)⟩, ⟨249, true, (752987/1000000)⟩, ⟨35, true, (189107/250000)⟩, ⟨167, true, (120801/1000000)⟩, ⟨136, true, (189919/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 112, [97, 55, 21], ⟨69, true, (198641/500000)⟩⟩, ⟨.polynomial 82, [9, 95, 92], ⟨235, true, (357099/1000000)⟩⟩, ⟨.polynomial 83, [24, 95, 91], ⟨239, true, (350787/1000000)⟩⟩, ⟨.polynomial 128, [56, 50, 9], ⟨126, true, (190187/500000)⟩⟩, ⟨.polynomial 129, [18, 13, 89], ⟨347, true, (95143/250000)⟩⟩, ⟨.polynomial 84, [19, 53, 24], ⟨349, true, (501681/1000000)⟩⟩, ⟨.polynomial 2, [97, 13, 63], ⟨135, true, (765491/1000000)⟩⟩, ⟨.polynomial 2, [41, 98, 14], ⟨156, false, (198939/500000)⟩⟩]
def state39 : List Endpoint := [⟨156, false, (198939/500000)⟩, ⟨135, true, (765491/1000000)⟩, ⟨349, true, (501681/1000000)⟩, ⟨347, true, (95143/250000)⟩, ⟨126, true, (190187/500000)⟩, ⟨239, true, (350787/1000000)⟩, ⟨235, true, (357099/1000000)⟩, ⟨69, true, (198641/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 130, [99, 17, 59], ⟨357, true, (371831/1000000)⟩⟩, ⟨.polynomial 113, [40, 18, 15], ⟨137, false, (84199/500000)⟩⟩, ⟨.polynomial 113, [41, 100, 16], ⟨367, false, (28997/125000)⟩⟩, ⟨.polynomial 86, [101, 29, 94], ⟨138, true, (379759/1000000)⟩⟩, ⟨.polynomial 87, [102, 101, 36], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 88, [67, 24, 62], ⟨148, true, (485391/1000000)⟩⟩, ⟨.polynomial 89, [99, 25, 37], ⟨478, true, (344551/1000000)⟩⟩, ⟨.polynomial 91, [66, 44, 38], ⟨578, true, (71387/200000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (71387/200000)⟩, ⟨478, true, (344551/1000000)⟩, ⟨148, true, (485391/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (379759/1000000)⟩, ⟨367, false, (28997/125000)⟩, ⟨137, false, (84199/500000)⟩, ⟨357, true, (371831/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨578, true, (71387/200000)⟩, ⟨478, true, (344551/1000000)⟩, ⟨148, true, (485391/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (379759/1000000)⟩, ⟨367, false, (28997/125000)⟩, ⟨137, false, (84199/500000)⟩, ⟨357, true, (371831/1000000)⟩, ⟨156, false, (198939/500000)⟩, ⟨135, true, (765491/1000000)⟩, ⟨349, true, (501681/1000000)⟩, ⟨347, true, (95143/250000)⟩, ⟨126, true, (190187/500000)⟩, ⟨239, true, (350787/1000000)⟩, ⟨235, true, (357099/1000000)⟩, ⟨69, true, (198641/500000)⟩, ⟨16, true, (75699/200000)⟩, ⟨48, true, (115929/250000)⟩, ⟨24, true, (202429/500000)⟩, ⟨134, true, (720651/1000000)⟩, ⟨249, true, (752987/1000000)⟩, ⟨35, true, (189107/250000)⟩, ⟨167, true, (120801/1000000)⟩, ⟨136, true, (189919/500000)⟩, ⟨579, true, (26167/125000)⟩, ⟨468, true, (68899/500000)⟩, ⟨457, false, (3781/15625)⟩, ⟨456, false, (76017/500000)⟩, ⟨56, false, (388427/1000000)⟩, ⟨479, true, (255063/1000000)⟩, ⟨378, true, (193759/1000000)⟩, ⟨368, true, (15277/125000)⟩, ⟨679, true, (153137/1000000)⟩, ⟨678, true, (113753/1000000)⟩, ⟨37, false, (419067/1000000)⟩, ⟨169, true, (166091/1000000)⟩, ⟨168, false, (52623/200000)⟩, ⟨369, false, (7047/20000)⟩, ⟨136, false, (445777/1000000)⟩, ⟨36, false, (237621/500000)⟩, ⟨345, false, (24771/100000)⟩, ⟨135, false, (217679/250000)⟩, ⟨247, true, (160367/500000)⟩, ⟨18, true, (501041/1000000)⟩, ⟨56, true, (308253/1000000)⟩, ⟨45, true, (174887/500000)⟩, ⟨13, true, (248171/1000000)⟩, ⟨369, true, (96667/500000)⟩, ⟨157, true, (134839/500000)⟩, ⟨146, true, (194037/1000000)⟩, ⟨129, true, (103029/1000000)⟩, ⟨345, true, (32321/250000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 33, 34, 36, 37, 39, 41, 42, 43, 46, 47, 48, 49, 50, 57, 58, 59, 60, 61, 64, 68, 70, 74, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 7, [18, 50, 84, 20, 56], ⟨29, true, (25497/200000)⟩⟩, ⟨.polynomial 131, [86, 10, 47, 15, 65], ⟨123, true, (182331/1000000)⟩⟩, ⟨.polynomial 13, [53, 6, 77, 11, 57], ⟨358, true, (137237/1000000)⟩⟩, ⟨.polynomial 93, [24, 72, 48, 0, 62], ⟨345, true, (67513/500000)⟩⟩, ⟨.polynomial 18, [23, 71, 7, 75, 45], ⟨149, true, (59837/500000)⟩⟩, ⟨.polynomial 94, [24, 27, 78, 54, 43], ⟨147, true, (235769/1000000)⟩⟩, ⟨.polynomial 132, [79, 41, 9, 28, 44], ⟨179, true, (14529/125000)⟩⟩, ⟨.polynomial 96, [90, 83, 51, 84, 34], ⟨26, true, (30681/125000)⟩⟩]
def state41 : List Endpoint := [⟨26, true, (30681/125000)⟩, ⟨179, true, (14529/125000)⟩, ⟨147, true, (235769/1000000)⟩, ⟨149, true, (59837/500000)⟩, ⟨345, true, (67513/500000)⟩, ⟨358, true, (137237/1000000)⟩, ⟨123, true, (182331/1000000)⟩, ⟨29, true, (25497/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 115, [52, 31, 24, 82, 16], ⟨36, true, (191373/500000)⟩⟩, ⟨.polynomial 115, [53, 32, 25, 83, 48], ⟨156, true, (320439/1000000)⟩⟩, ⟨.polynomial 116, [54, 57, 25, 84, 49], ⟨569, true, (25393/125000)⟩⟩, ⟨.polynomial 133, [87, 34, 23, 85, 19], ⟨236, true, (177691/1000000)⟩⟩, ⟨.polynomial 134, [86, 61, 35, 82, 20], ⟨346, true, (134137/1000000)⟩⟩, ⟨.polynomial 135, [0, 35, 36, 81, 18], ⟨146, true, (222129/1000000)⟩⟩, ⟨.polynomial 136, [37, 79, 45, 49, 50], ⟨369, true, (42281/200000)⟩⟩, ⟨.polynomial 136, [38, 80, 46, 50, 52], ⟨168, true, (31573/200000)⟩⟩]
def state42 : List Endpoint := [⟨168, true, (31573/200000)⟩, ⟨369, true, (42281/200000)⟩, ⟨146, true, (222129/1000000)⟩, ⟨346, true, (134137/1000000)⟩, ⟨236, true, (177691/1000000)⟩, ⟨569, true, (25393/125000)⟩, ⟨156, true, (320439/1000000)⟩, ⟨36, true, (191373/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 137, [98, 23, 97, 27, 50], ⟨457, true, (83487/500000)⟩⟩, ⟨.polynomial 98, [99, 65, 98, 11, 43], ⟨17, true, (97127/500000)⟩⟩, ⟨.polynomial 99, [100, 18, 99, 19, 44], ⟨78, true, (269597/1000000)⟩⟩, ⟨.polynomial 100, [101, 43, 100, 48, 45], ⟨79, true, (178479/1000000)⟩⟩, ⟨.polynomial 138, [19, 15, 100, 40, 81], ⟨129, true, (103643/1000000)⟩⟩, ⟨.polynomial 24, [30, 100, 44, 102, 95, 3, 29], ⟨37, true, (156557/500000)⟩⟩, ⟨.polynomial 26, [24, 35, 26, 42, 97, 1, 77], ⟨289, true, (106301/200000)⟩⟩, ⟨.polynomial 139, [68, 54, 92, 14, 40, 97, 82], ⟨346, true, (27717/200000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (27717/200000)⟩, ⟨289, true, (106301/200000)⟩, ⟨37, true, (156557/500000)⟩, ⟨129, true, (103643/1000000)⟩, ⟨79, true, (178479/1000000)⟩, ⟨78, true, (269597/1000000)⟩, ⟨17, true, (97127/500000)⟩, ⟨457, true, (83487/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 140, [33, 92, 47, 7, 98, 18, 32], ⟨347, true, (393437/1000000)⟩⟩, ⟨.polynomial 141, [27, 99, 29, 95, 100, 15, 80], ⟨568, true, (31449/250000)⟩⟩, ⟨.polynomial 142, [71, 48, 107, 12, 108, 16, 52], ⟨16, true, (95783/250000)⟩⟩, ⟨.polynomial 143, [112, 49, 15, 9, 19, 100, 66], ⟨127, true, (144301/1000000)⟩⟩, ⟨.polynomial 32, [49, 50, 102, 10, 72, 101, 67], ⟨157, true, (29061/100000)⟩⟩, ⟨.polynomial 33, [50, 13, 103, 72, 73, 33, 68], ⟨158, true, (595637/1000000)⟩⟩, ⟨.polynomial 144, [21, 96, 109, 34, 8, 14, 88], ⟨367, true, (7991/50000)⟩⟩, ⟨.polynomial 34, [76, 97, 112, 33, 113, 1, 89], ⟨457, true, (35343/200000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (35343/200000)⟩, ⟨367, true, (7991/50000)⟩, ⟨158, true, (595637/1000000)⟩, ⟨157, true, (29061/100000)⟩, ⟨127, true, (144301/1000000)⟩, ⟨16, true, (95783/250000)⟩, ⟨568, true, (31449/250000)⟩, ⟨347, true, (393437/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨457, true, (35343/200000)⟩, ⟨367, true, (7991/50000)⟩, ⟨158, true, (595637/1000000)⟩, ⟨157, true, (29061/100000)⟩, ⟨127, true, (144301/1000000)⟩, ⟨16, true, (95783/250000)⟩, ⟨568, true, (31449/250000)⟩, ⟨347, true, (393437/1000000)⟩, ⟨346, true, (27717/200000)⟩, ⟨289, true, (106301/200000)⟩, ⟨37, true, (156557/500000)⟩, ⟨129, true, (103643/1000000)⟩, ⟨79, true, (178479/1000000)⟩, ⟨78, true, (269597/1000000)⟩, ⟨17, true, (97127/500000)⟩, ⟨168, true, (31573/200000)⟩, ⟨369, true, (42281/200000)⟩, ⟨146, true, (222129/1000000)⟩, ⟨236, true, (177691/1000000)⟩, ⟨569, true, (25393/125000)⟩, ⟨156, true, (320439/1000000)⟩, ⟨36, true, (191373/500000)⟩, ⟨26, true, (30681/125000)⟩, ⟨179, true, (14529/125000)⟩, ⟨147, true, (235769/1000000)⟩, ⟨149, true, (59837/500000)⟩, ⟨345, true, (67513/500000)⟩, ⟨358, true, (137237/1000000)⟩, ⟨123, true, (182331/1000000)⟩, ⟨478, true, (344551/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (379759/1000000)⟩, ⟨137, false, (84199/500000)⟩, ⟨349, true, (501681/1000000)⟩, ⟨249, true, (752987/1000000)⟩, ⟨35, true, (189107/250000)⟩, ⟨167, true, (120801/1000000)⟩, ⟨136, true, (189919/500000)⟩, ⟨579, true, (26167/125000)⟩, ⟨468, true, (68899/500000)⟩, ⟨457, false, (3781/15625)⟩, ⟨56, false, (388427/1000000)⟩, ⟨378, true, (193759/1000000)⟩, ⟨368, true, (15277/125000)⟩, ⟨679, true, (153137/1000000)⟩, ⟨678, true, (113753/1000000)⟩, ⟨36, false, (237621/500000)⟩, ⟨345, false, (24771/100000)⟩, ⟨247, true, (160367/500000)⟩, ⟨56, true, (308253/1000000)⟩, ⟨45, true, (174887/500000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 38, 42, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 71, 72, 74, 76, 77, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [49, 64, 75, 2, 77, 15, 57], ⟨567, true, (26227/200000)⟩⟩, ⟨.polynomial 103, [51, 46, 78, 40, 79, 7, 41], ⟨68, true, (4152/15625)⟩⟩, ⟨.polynomial 145, [37, 47, 72, 15, 51, 44, 48], ⟨578, true, (359491/1000000)⟩⟩, ⟨.polynomial 44, [28, 45, 33, 32, 36, 67, 57], ⟨789, true, (198029/1000000)⟩⟩, ⟨.polynomial 46, [77, 0, 70, 13, 52, 67, 56], ⟨267, true, (71177/500000)⟩⟩, ⟨.polynomial 119, [27, 84, 78], ⟨24, true, (53931/125000)⟩⟩, ⟨.polynomial 146, [68, 56, 53], ⟨34, false, (774431/1000000)⟩⟩, ⟨.polynomial 48, [69, 17, 84], ⟨357, false, (470381/1000000)⟩⟩]
def state45 : List Endpoint := [⟨357, false, (470381/1000000)⟩, ⟨34, false, (774431/1000000)⟩, ⟨24, true, (53931/125000)⟩, ⟨267, true, (71177/500000)⟩, ⟨789, true, (198029/1000000)⟩, ⟨578, true, (359491/1000000)⟩, ⟨68, true, (4152/15625)⟩, ⟨567, true, (26227/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 120, [18, 22, 40], ⟨13, true, (33897/100000)⟩⟩, ⟨.polynomial 121, [19, 21, 77], ⟨39, true, (584593/1000000)⟩⟩, ⟨.polynomial 49, [88, 87, 10], ⟨45, true, (72543/200000)⟩⟩, ⟨.polynomial 147, [52, 16, 31], ⟨15, true, (39393/125000)⟩⟩, ⟨.polynomial 52, [89, 87, 11], ⟨56, true, (63427/200000)⟩⟩, ⟨.polynomial 52, [54, 88, 12], ⟨57, false, (41073/250000)⟩⟩, ⟨.polynomial 148, [91, 27, 11], ⟨58, true, (90261/125000)⟩⟩, ⟨.polynomial 149, [1, 27, 53], ⟨59, true, (223523/1000000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (223523/1000000)⟩, ⟨58, true, (90261/125000)⟩, ⟨57, false, (41073/250000)⟩, ⟨56, true, (63427/200000)⟩, ⟨15, true, (39393/125000)⟩, ⟨45, true, (72543/200000)⟩, ⟨39, true, (584593/1000000)⟩, ⟨13, true, (33897/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 53, [91, 28, 60], ⟨69, true, (53077/125000)⟩⟩, ⟨.polynomial 54, [35, 89, 87], ⟨235, true, (363691/1000000)⟩⟩, ⟨.polynomial 107, [73, 91, 35], ⟨126, false, (280683/500000)⟩⟩, ⟨.polynomial 56, [92, 14, 85], ⟨247, true, (164177/500000)⟩⟩, ⟨.polynomial 59, [24, 15, 56], ⟨126, true, (12733/31250)⟩⟩, ⟨.polynomial 150, [29, 58, 38], ⟨134, true, (92569/125000)⟩⟩, ⟨.polynomial 124, [92, 59, 42], ⟨135, true, (793277/1000000)⟩⟩, ⟨.polynomial 61, [93, 24, 22], ⟨357, true, (76791/200000)⟩⟩]
def state47 : List Endpoint := [⟨357, true, (76791/200000)⟩, ⟨135, true, (793277/1000000)⟩, ⟨134, true, (92569/125000)⟩, ⟨126, true, (12733/31250)⟩, ⟨247, true, (164177/500000)⟩, ⟨126, false, (280683/500000)⟩, ⟨235, true, (363691/1000000)⟩, ⟨69, true, (53077/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [94, 40, 43], ⟨359, true, (507549/1000000)⟩⟩, ⟨.polynomial 151, [94, 93, 48], ⟨139, true, (37779/125000)⟩⟩, ⟨.polynomial 152, [15, 67], ⟨456, true, (1269/12500)⟩⟩, ⟨.polynomial 71, [5], ⟨145, false, (32431/125000)⟩⟩, ⟨.polynomial 72, [54], ⟨135, false, (432487/500000)⟩⟩, ⟨.polynomial 72, [6], ⟨345, false, (206723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [92, 100, 17, 51, 92], ⟨36, false, (11659/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [93, 101, 18, 52, 22, 2], ⟨136, false, (53033/125000)⟩⟩]
def state48 : List Endpoint := [⟨136, false, (53033/125000)⟩, ⟨36, false, (11659/25000)⟩, ⟨345, false, (206723/1000000)⟩, ⟨135, false, (432487/500000)⟩, ⟨145, false, (32431/125000)⟩, ⟨456, true, (1269/12500)⟩, ⟨139, true, (37779/125000)⟩, ⟨359, true, (507549/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨136, false, (53033/125000)⟩, ⟨36, false, (11659/25000)⟩, ⟨345, false, (206723/1000000)⟩, ⟨135, false, (432487/500000)⟩, ⟨145, false, (32431/125000)⟩, ⟨456, true, (1269/12500)⟩, ⟨139, true, (37779/125000)⟩, ⟨359, true, (507549/1000000)⟩, ⟨357, true, (76791/200000)⟩, ⟨135, true, (793277/1000000)⟩, ⟨134, true, (92569/125000)⟩, ⟨126, true, (12733/31250)⟩, ⟨247, true, (164177/500000)⟩, ⟨126, false, (280683/500000)⟩, ⟨235, true, (363691/1000000)⟩, ⟨69, true, (53077/125000)⟩, ⟨59, true, (223523/1000000)⟩, ⟨58, true, (90261/125000)⟩, ⟨56, true, (63427/200000)⟩, ⟨15, true, (39393/125000)⟩, ⟨45, true, (72543/200000)⟩, ⟨39, true, (584593/1000000)⟩, ⟨357, false, (470381/1000000)⟩, ⟨34, false, (774431/1000000)⟩, ⟨24, true, (53931/125000)⟩, ⟨68, true, (4152/15625)⟩, ⟨567, true, (26227/200000)⟩, ⟨367, true, (7991/50000)⟩, ⟨157, true, (29061/100000)⟩, ⟨127, true, (144301/1000000)⟩, ⟨347, true, (393437/1000000)⟩, ⟨346, true, (27717/200000)⟩, ⟨37, true, (156557/500000)⟩, ⟨129, true, (103643/1000000)⟩, ⟨79, true, (178479/1000000)⟩, ⟨78, true, (269597/1000000)⟩, ⟨17, true, (97127/500000)⟩, ⟨146, true, (222129/1000000)⟩, ⟨36, true, (191373/500000)⟩, ⟨147, true, (235769/1000000)⟩, ⟨149, true, (59837/500000)⟩, ⟨345, true, (67513/500000)⟩, ⟨358, true, (137237/1000000)⟩, ⟨123, true, (182331/1000000)⟩, ⟨478, true, (344551/1000000)⟩, ⟨138, true, (379759/1000000)⟩, ⟨249, true, (752987/1000000)⟩, ⟨167, true, (120801/1000000)⟩, ⟨136, true, (189919/500000)⟩, ⟨368, true, (15277/125000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51863470939/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 30, 31, 33, 35, 36, 39, 40, 42, 43, 44, 45, 46, 49, 53, 56, 57, 58, 59, 60, 61, 63, 66, 68, 69, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, false⟩, [61, 69, 18, 38, 21, 52], ⟨369, false, (338617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [62, 70, 19, 39, 20, 10], ⟨156, true, (320463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [63, 71, 20, 40, 19, 44], ⟨568, true, (1973/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, false⟩, [64, 72, 21, 41, 19, 10], ⟨569, true, (207359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 73, 22, 42, 79, 10, 68], ⟨169, true, (2636/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [66, 13, 81, 37, 66], ⟨37, false, (19977/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [67, 14, 82, 38, 29, 8], ⟨347, false, (30591/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [67, 74, 41, 39, 32, 56, 69], ⟨678, true, (118847/1000000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (118847/1000000)⟩, ⟨347, false, (30591/62500)⟩, ⟨37, false, (19977/50000)⟩, ⟨169, true, (2636/15625)⟩, ⟨569, true, (207359/1000000)⟩, ⟨568, true, (1973/15625)⟩, ⟨156, true, (320463/1000000)⟩, ⟨369, false, (338617/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 6,9, false⟩, [64, 71, 43, 44, 23, 3, 70], ⟨679, true, (161061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 46, 20, 81, 82, 79, 54], ⟨368, true, (61713/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [64, 47, 21, 82, 56, 50], ⟨469, true, (101763/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 50, 40, 23, 84, 81, 56], ⟨378, true, (100213/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [5, 77, 39, 43, 5], ⟨346, false, (59159/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [16, 11, 61, 82, 27, 56], ⟨236, true, (11207/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [17, 12, 62, 83, 55, 24], ⟨346, true, (34729/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 13, 63, 84, 17, 19], ⟨456, false, (62991/500000)⟩⟩]
def state50 : List Endpoint := [⟨456, false, (62991/500000)⟩, ⟨346, true, (34729/250000)⟩, ⟨236, true, (11207/62500)⟩, ⟨346, false, (59159/250000)⟩, ⟨378, true, (100213/500000)⟩, ⟨469, true, (101763/500000)⟩, ⟨368, true, (61713/500000)⟩, ⟨679, true, (161061/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 14, 64, 85, 19], ⟨156, false, (49017/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [20, 45, 85, 25, 19, 21], ⟨457, false, (213839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [40, 44, 45, 87, 88, 84, 62], ⟨468, true, (71367/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,6, true⟩, [19, 66, 46, 87, 5, 32], ⟨267, false, (11371/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [20, 67, 47, 88, 73, 7], ⟨347, false, (486671/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 68, 48, 89, 31, 58], ⟨147, true, (259549/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 69, 49, 90, 31, 20], ⟨157, true, (74029/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,6, false⟩, [23, 70, 50, 91, 92, 6], ⟨567, false, (84023/500000)⟩⟩]
def state51 : List Endpoint := [⟨567, false, (84023/500000)⟩, ⟨157, true, (74029/250000)⟩, ⟨147, true, (259549/1000000)⟩, ⟨347, false, (486671/1000000)⟩, ⟨267, false, (11371/50000)⟩, ⟨468, true, (71367/500000)⟩, ⟨457, false, (213839/1000000)⟩, ⟨156, false, (49017/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨567, false, (84023/500000)⟩, ⟨157, true, (74029/250000)⟩, ⟨147, true, (259549/1000000)⟩, ⟨347, false, (486671/1000000)⟩, ⟨267, false, (11371/50000)⟩, ⟨468, true, (71367/500000)⟩, ⟨457, false, (213839/1000000)⟩, ⟨456, false, (62991/500000)⟩, ⟨346, true, (34729/250000)⟩, ⟨378, true, (100213/500000)⟩, ⟨469, true, (101763/500000)⟩, ⟨368, true, (61713/500000)⟩, ⟨679, true, (161061/1000000)⟩, ⟨678, true, (118847/1000000)⟩, ⟨37, false, (19977/50000)⟩, ⟨169, true, (2636/15625)⟩, ⟨569, true, (207359/1000000)⟩, ⟨568, true, (1973/15625)⟩, ⟨156, true, (320463/1000000)⟩, ⟨369, false, (338617/1000000)⟩, ⟨136, false, (53033/125000)⟩, ⟨36, false, (11659/25000)⟩, ⟨345, false, (206723/1000000)⟩, ⟨135, false, (432487/500000)⟩, ⟨456, true, (1269/12500)⟩, ⟨139, true, (37779/125000)⟩, ⟨135, true, (793277/1000000)⟩, ⟨56, true, (63427/200000)⟩, ⟨15, true, (39393/125000)⟩, ⟨45, true, (72543/200000)⟩, ⟨24, true, (53931/125000)⟩, ⟨567, true, (26227/200000)⟩, ⟨367, true, (7991/50000)⟩, ⟨347, true, (393437/1000000)⟩, ⟨129, true, (103643/1000000)⟩, ⟨17, true, (97127/500000)⟩, ⟨146, true, (222129/1000000)⟩, ⟨36, true, (191373/500000)⟩, ⟨345, true, (67513/500000)⟩, ⟨138, true, (379759/1000000)⟩, ⟨167, true, (120801/1000000)⟩, ⟨589, false, (5409555593/7875125000)⟩, ⟨489, false, (10806871673/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 42, 43, 44, 48, 50, 51, 54, 57, 60, 61, 62, 65, 69, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [20, 40, 32, 57, 25, 15], ⟨179, true, (24607/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [43, 53, 11, 6, 34, 10, 57], ⟨367, true, (82793/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,1, true⟩, [43, 54, 18, 19, 28, 41, 27], ⟨136, true, (98029/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 1,7, false⟩, [44, 55, 19, 20, 4, 56, 2], ⟨167, true, (6301/50000)⟩⟩, ⟨.polynomial 76, [59, 16], ⟨249, true, (760911/1000000)⟩⟩, ⟨.polynomial 0, [42, 32, 63], ⟨35, true, (792881/1000000)⟩⟩, ⟨.polynomial 80, [71, 41, 8], ⟨14, true, (546803/1000000)⟩⟩, ⟨.polynomial 111, [42, 69, 3], ⟨16, true, (206637/500000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (206637/500000)⟩, ⟨14, true, (546803/1000000)⟩, ⟨35, true, (792881/1000000)⟩, ⟨249, true, (760911/1000000)⟩, ⟨167, true, (6301/50000)⟩, ⟨136, true, (98029/250000)⟩, ⟨367, true, (82793/500000)⟩, ⟨179, true, (24607/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 153, [16, 5, 44], ⟨134, true, (753161/1000000)⟩⟩, ⟨.polynomial 129, [17, 7, 64], ⟨347, true, (198751/500000)⟩⟩, ⟨.polynomial 2, [68, 7, 28], ⟨135, true, (805579/1000000)⟩⟩, ⟨.polynomial 2, [34, 69, 8], ⟨156, false, (189929/500000)⟩⟩, ⟨.polynomial 130, [70, 10, 43], ⟨357, true, (389721/1000000)⟩⟩, ⟨.polynomial 113, [33, 70, 9], ⟨367, false, (51311/250000)⟩⟩, ⟨.polynomial 86, [71, 23, 67], ⟨138, true, (193213/500000)⟩⟩, ⟨.polynomial 87, [72, 71, 14], ⟨139, true, (61807/200000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (61807/200000)⟩, ⟨138, true, (193213/500000)⟩, ⟨367, false, (51311/250000)⟩, ⟨357, true, (389721/1000000)⟩, ⟨156, false, (189929/500000)⟩, ⟨135, true, (805579/1000000)⟩, ⟨347, true, (198751/500000)⟩, ⟨134, true, (753161/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 89, [71, 21, 29], ⟨478, true, (354581/1000000)⟩⟩, ⟨.polynomial 7, [47, 51, 84, 12, 62], ⟨29, true, (131753/1000000)⟩⟩, ⟨.polynomial 13, [56, 3, 77, 7, 62], ⟨358, true, (29001/200000)⟩⟩, ⟨.polynomial 154, [48, 8, 67, 41, 70], ⟨145, true, (44427/250000)⟩⟩, ⟨.polynomial 15, [48, 78, 47, 9, 71], ⟨156, true, (162457/500000)⟩⟩, ⟨.polynomial 155, [65, 9, 18, 1, 10], ⟨146, false, (163399/500000)⟩⟩, ⟨.polynomial 18, [13, 76, 6, 2, 45], ⟨149, true, (144469/1000000)⟩⟩, ⟨.polynomial 95, [12, 19, 80, 2, 43], ⟨157, true, (38813/125000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (38813/125000)⟩, ⟨149, true, (144469/1000000)⟩, ⟨146, false, (163399/500000)⟩, ⟨156, true, (162457/500000)⟩, ⟨145, true, (44427/250000)⟩, ⟨358, true, (29001/200000)⟩, ⟨29, true, (131753/1000000)⟩, ⟨478, true, (354581/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨157, true, (38813/125000)⟩, ⟨149, true, (144469/1000000)⟩, ⟨146, false, (163399/500000)⟩, ⟨358, true, (29001/200000)⟩, ⟨29, true, (131753/1000000)⟩, ⟨478, true, (354581/1000000)⟩, ⟨139, true, (61807/200000)⟩, ⟨138, true, (193213/500000)⟩, ⟨367, false, (51311/250000)⟩, ⟨357, true, (389721/1000000)⟩, ⟨156, false, (189929/500000)⟩, ⟨135, true, (805579/1000000)⟩, ⟨347, true, (198751/500000)⟩, ⟨16, true, (206637/500000)⟩, ⟨14, true, (546803/1000000)⟩, ⟨35, true, (792881/1000000)⟩, ⟨249, true, (760911/1000000)⟩, ⟨167, true, (6301/50000)⟩, ⟨136, true, (98029/250000)⟩, ⟨567, false, (84023/500000)⟩, ⟨347, false, (486671/1000000)⟩, ⟨267, false, (11371/50000)⟩, ⟨457, false, (213839/1000000)⟩, ⟨456, false, (62991/500000)⟩, ⟨368, true, (61713/500000)⟩, ⟨678, true, (118847/1000000)⟩, ⟨37, false, (19977/50000)⟩, ⟨169, true, (2636/15625)⟩, ⟨369, false, (338617/1000000)⟩, ⟨136, false, (53033/125000)⟩, ⟨36, false, (11659/25000)⟩, ⟨456, true, (1269/12500)⟩, ⟨56, true, (63427/200000)⟩, ⟨45, true, (72543/200000)⟩, ⟨146, true, (222129/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 27, 28, 30, 31, 35, 37, 38, 39, 43, 44, 45, 48, 51, 53, 60, 67, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 96, [54, 48, 32, 49, 23], ⟨26, true, (302761/1000000)⟩⟩, ⟨.polynomial 115, [33, 19, 14, 48, 11], ⟨36, true, (8571/20000)⟩⟩, ⟨.polynomial 115, [34, 20, 15, 49, 32], ⟨156, true, (349061/1000000)⟩⟩, ⟨.polynomial 156, [1, 20, 53, 21, 11], ⟨16, true, (88161/200000)⟩⟩, ⟨.polynomial 157, [2, 29, 54, 28, 12], ⟨68, true, (304079/1000000)⟩⟩, ⟨.polynomial 158, [54, 2, 53, 39, 28], ⟨126, true, (105413/250000)⟩⟩, ⟨.polynomial 159, [55, 23, 0, 50, 27], ⟨146, true, (111981/500000)⟩⟩, ⟨.polynomial 134, [54, 0, 25, 38, 17], ⟨346, true, (39907/250000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (39907/250000)⟩, ⟨146, true, (111981/500000)⟩, ⟨126, true, (105413/250000)⟩, ⟨68, true, (304079/1000000)⟩, ⟨16, true, (88161/200000)⟩, ⟨156, true, (349061/1000000)⟩, ⟨36, true, (8571/20000)⟩, ⟨26, true, (302761/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 135, [0, 25, 26, 52, 16], ⟨146, true, (275687/1000000)⟩⟩, ⟨.polynomial 136, [27, 50, 33, 36, 37], ⟨168, true, (33837/200000)⟩⟩, ⟨.polynomial 160, [41, 27, 54, 7, 12], ⟨567, true, (138483/1000000)⟩⟩, ⟨.polynomial 137, [64, 20, 63, 23, 37], ⟨457, true, (4581/25000)⟩⟩, ⟨.polynomial 161, [65, 1, 64, 56, 34], ⟨67, true, (100673/1000000)⟩⟩, ⟨.polynomial 162, [65, 30, 0, 13, 32], ⟨17, true, (127879/500000)⟩⟩, ⟨.polynomial 163, [2, 31, 58, 14, 33], ⟨147, true, (309253/1000000)⟩⟩, ⟨.polynomial 138, [19, 16, 66, 31, 54], ⟨129, true, (10913/100000)⟩⟩]
def state56 : List Endpoint := [⟨129, true, (10913/100000)⟩, ⟨147, true, (309253/1000000)⟩, ⟨17, true, (127879/500000)⟩, ⟨67, true, (100673/1000000)⟩, ⟨457, true, (4581/25000)⟩, ⟨567, true, (138483/1000000)⟩, ⟨168, true, (33837/200000)⟩, ⟨146, true, (275687/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 164, [27, 70, 34, 49, 63, 30, 26], ⟨34, true, (705521/1000000)⟩⟩, ⟨.polynomial 165, [35, 70, 34, 0, 63, 71, 57], ⟨367, true, (177991/1000000)⟩⟩, ⟨.polynomial 165, [36, 71, 35, 1, 64, 72, 26], ⟨14, true, (130601/200000)⟩⟩, ⟨.polynomial 166, [9, 2, 43, 0, 26, 73, 48], ⟨48, true, (556019/1000000)⟩⟩, ⟨.polynomial 167, [66, 0, 62, 3, 27, 73, 60], ⟨378, true, (12721/62500)⟩⟩, ⟨.polynomial 168, [22, 20, 5, 75, 37, 17, 57], ⟨69, true, (222079/500000)⟩⟩, ⟨.polynomial 24, [33, 9, 40, 74, 69, 8, 32], ⟨37, true, (186059/500000)⟩⟩, ⟨.polynomial 169, [56, 5, 75, 15, 76, 70, 53], ⟨457, true, (47203/250000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (47203/250000)⟩, ⟨37, true, (186059/500000)⟩, ⟨69, true, (222079/500000)⟩, ⟨378, true, (12721/62500)⟩, ⟨48, true, (556019/1000000)⟩, ⟨14, true, (130601/200000)⟩, ⟨367, true, (177991/1000000)⟩, ⟨34, true, (705521/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨457, true, (47203/250000)⟩, ⟨37, true, (186059/500000)⟩, ⟨69, true, (222079/500000)⟩, ⟨378, true, (12721/62500)⟩, ⟨14, true, (130601/200000)⟩, ⟨34, true, (705521/1000000)⟩, ⟨147, true, (309253/1000000)⟩, ⟨168, true, (33837/200000)⟩, ⟨146, true, (275687/1000000)⟩, ⟨346, true, (39907/250000)⟩, ⟨68, true, (304079/1000000)⟩, ⟨149, true, (144469/1000000)⟩, ⟨358, true, (29001/200000)⟩, ⟨478, true, (354581/1000000)⟩, ⟨139, true, (61807/200000)⟩, ⟨138, true, (193213/500000)⟩, ⟨367, false, (51311/250000)⟩, ⟨156, false, (189929/500000)⟩, ⟨135, true, (805579/1000000)⟩, ⟨35, true, (792881/1000000)⟩, ⟨136, true, (98029/250000)⟩, ⟨347, false, (486671/1000000)⟩, ⟨368, true, (61713/500000)⟩, ⟨36, false, (11659/25000)⟩, ⟨56, true, (63427/200000)⟩, ⟨45, true, (72543/200000)⟩, ⟨359, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 5, 7, 9, 14, 15, 16, 19, 25, 27, 29, 30, 31, 32, 34, 35, 39, 42, 44, 48, 54, 56, 57, 59, 61, 62, 65, 66, 67, 68, 69, 71, 76, 77] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 170, [10, 33, 29, 1, 2, 3, 16], ⟨89, true, (746859/1000000)⟩⟩, ⟨.polynomial 170, [28, 17, 11, 34, 30, 2, 4], ⟨69, false, (574881/1000000)⟩⟩, ⟨.polynomial 171, [12, 13, 31, 6, 1, 10, 0], ⟨148, true, (270107/500000)⟩⟩, ⟨.polynomial 140, [21, 35, 23, 3, 37, 9, 20], ⟨347, true, (467847/1000000)⟩⟩, ⟨.polynomial 140, [21, 25, 22, 36, 38, 10, 24], ⟨457, false, (25881/125000)⟩⟩, ⟨.polynomial 172, [39, 18, 27, 5, 17, 37, 26], ⟨568, true, (143353/1000000)⟩⟩, ⟨.polynomial 173, [11, 36, 42, 21, 7, 3, 27], ⟨18, true, (310861/500000)⟩⟩, ⟨.polynomial 33, [26, 14, 41, 0, 31, 22, 30], ⟨158, true, (674399/1000000)⟩⟩]
def state58 : List Endpoint := [⟨158, true, (674399/1000000)⟩, ⟨18, true, (310861/500000)⟩, ⟨568, true, (143353/1000000)⟩, ⟨457, false, (25881/125000)⟩, ⟨347, true, (467847/1000000)⟩, ⟨148, true, (270107/500000)⟩, ⟨69, false, (574881/1000000)⟩, ⟨89, true, (746859/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 34, [3, 36, 33, 38, 44, 0, 43], ⟨148, false, (639281/1000000)⟩⟩, ⟨.polynomial 174, [25, 0, 18, 39, 41, 24, 5], ⟨168, false, (85953/500000)⟩⟩, ⟨.polynomial 42, [36, 0, 41, 32, 24, 4, 39], ⟨135, false, (792081/1000000)⟩⟩]
def state59 : List Endpoint := [⟨135, false, (792081/1000000)⟩, ⟨168, false, (85953/500000)⟩, ⟨148, false, (639281/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds false (Bracket.eval W (6,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 29) (u := 0) (low := (805579/1000000)) (high := (792081/1000000))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds false (Bracket.eval W (6,8,9))) : False := by
  have hbox := BoundsRmmmppmpppmmp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmpm
