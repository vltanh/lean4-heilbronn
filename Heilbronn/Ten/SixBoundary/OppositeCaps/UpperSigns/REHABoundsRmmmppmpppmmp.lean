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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpppmm

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpppmmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpppmm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-4967018204081/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((973974380061/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8486730361/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((13495427/196878125))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-12953259722857/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1115347534687/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((47019024647/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-567876015029/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-23109/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((3914758349343/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1957583227397/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-39458072211/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((79879062389731/125500000000000))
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

def seeds : List Endpoint := [⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (80022080889731/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨126, false, (167451573/252004000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (80022080889731/125500000000000)⟩, ⟨39, false, (51897551719/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52088108409/63001000000)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (42165724110269/125500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpppmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (25949301077/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25949301077/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (80022080889731/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((80022080889731/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (167451573/252004000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((167451573/252004000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (79879062389731/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((79879062389731/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25949301077/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25949301077/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (80022080889731/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((80022080889731/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51897551719/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51897551719/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52088108409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52088108409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (491092955341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((491092955341/1000000000000))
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
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (42165724110269/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-42165724110269/125500000000000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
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
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 76, 49], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [5, 50, 48], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [88, 79, 85, 84, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [77, 72, 76, 73, 15], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [89, 60, 87, 65, 13], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [69, 59, 67, 61, 13], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [92, 54, 88, 71, 17], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [89, 54, 4, 56, 11], ⟨36, true, (58041/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 55, 60, 57, 12], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [62, 54, 60, 59, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [6, 59, 86, 60, 31], ⟨156, true, (231863/1000000)⟩⟩, ⟨.polynomial 11, [94, 47, 80, 75, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [64, 43, 56, 53, 16], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [65, 40, 59, 50, 15], ⟨147, true, (28383/200000)⟩⟩, ⟨.polynomial 14, [61, 45, 58, 3, 18], ⟨169, true, (6463/62500)⟩⟩, ⟨.polynomial 15, [91, 58, 82, 64, 14], ⟨569, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (102863/1000000)⟩, ⟨169, true, (6463/62500)⟩, ⟨147, true, (28383/200000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (231863/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 63, 73, 65, 14], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [6, 103, 64, 101, 66, 100, 21], ⟨26, true, (61639/500000)⟩⟩, ⟨.polynomial 18, [68, 86, 65, 93, 67, 89, 16], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [99, 68, 91, 72, 98, 69, 40], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 20, [92, 10, 48, 102, 90, 69, 24], ⟨68, true, (139193/1000000)⟩⟩, ⟨.polynomial 21, [7, 86, 15, 72, 83, 66, 30], ⟨378, true, (114821/1000000)⟩⟩, ⟨.polynomial 22, [84, 7, 76, 2, 83, 51, 29], ⟨479, true, (160501/1000000)⟩⟩, ⟨.polynomial 23, [105, 52, 72, 94, 99, 69, 22], ⟨157, true, (196509/1000000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (196509/1000000)⟩, ⟨479, true, (160501/1000000)⟩, ⟨378, true, (114821/1000000)⟩, ⟨68, true, (139193/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨236, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [105, 51, 99, 61, 102, 56, 37], ⟨457, true, (110413/1000000)⟩⟩, ⟨.polynomial 25, [107, 51, 15, 93, 18, 55, 39], ⟨367, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [13, 81, 14, 61, 87, 55, 35], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 27, [80, 56, 68, 1, 77, 62, 32], ⟨567, true, (100259/1000000)⟩⟩, ⟨.polynomial 28, [49, 20, 77], ⟨56, false, (551331/1000000)⟩⟩, ⟨.polynomial 29, [50, 10, 104], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 30, [108, 105, 5], ⟨45, true, (296413/1000000)⟩⟩, ⟨.polynomial 31, [110, 10, 65], ⟨48, true, (325193/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (325193/1000000)⟩, ⟨45, true, (296413/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100259/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47967/500000)⟩, ⟨457, true, (110413/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (325193/1000000)⟩, ⟨45, true, (296413/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100259/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47967/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (160501/1000000)⟩, ⟨378, true, (114821/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨147, true, (28383/200000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (58041/250000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (80022080889731/125500000000000)⟩, ⟨39, false, (51897551719/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52088108409/63001000000)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 32, 33, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 65, 67, 70, 71, 72, 73, 74, 75, 76, 78, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 106, 107, 110, 111, 114, 115, 118] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 75, 8], ⟨49, true, (346501/1000000)⟩⟩, ⟨.polynomial 33, [82, 77, 5], ⟨56, true, (286259/1000000)⟩⟩, ⟨.polynomial 34, [15, 71, 62], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 35, [22, 9, 54], ⟨347, true, (75471/250000)⟩⟩, ⟨.polynomial 36, [64, 10, 8], ⟨357, true, (289193/1000000)⟩⟩, ⟨.polynomial 37, [65, 62, 19], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [65, 12, 54], ⟨136, true, (140967/500000)⟩⟩, ⟨.polynomial 39, [66, 16, 53], ⟨138, true, (300821/1000000)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (300821/1000000)⟩, ⟨136, true, (140967/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨357, true, (289193/1000000)⟩, ⟨347, true, (75471/250000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286259/1000000)⟩, ⟨49, true, (346501/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 11], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨13, true, (128637/1000000)⟩⟩, ⟨.polynomial 42, [73], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 43, [72], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [56, 84, 95, 24, 97, 42], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [57, 85, 96, 25, 35, 42], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 86, 97, 26, 13, 84], ⟨469, true, (140241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [56, 75, 13, 35, 56], ⟨36, false, (124309/250000)⟩⟩]
def state5 : List Endpoint := [⟨36, false, (124309/250000)⟩, ⟨469, true, (140241/1000000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [57, 76, 14, 36, 56, 51], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [58, 77, 15, 37, 7, 43], ⟨136, false, (483587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [59, 78, 16, 38, 9, 79], ⟨156, true, (120153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [60, 79, 17, 39, 99, 37], ⟨568, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [61, 15, 101, 31, 62, 8], ⟨347, false, (622299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 16, 102, 32, 98, 79, 70], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [61, 78, 97, 33, 23, 86, 74], ⟨457, true, (7463/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [61, 0, 104, 105, 23, 103], ⟨78, true, (37163/250000)⟩⟩]
def state6 : List Endpoint := [⟨78, true, (37163/250000)⟩, ⟨457, true, (7463/62500)⟩, ⟨179, true, (22547/200000)⟩, ⟨347, false, (622299/1000000)⟩, ⟨568, true, (4421/40000)⟩, ⟨156, true, (120153/500000)⟩, ⟨136, false, (483587/1000000)⟩, ⟨16, false, (294981/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [62, 1, 105, 106, 68, 55], ⟨247, false, (145389/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [63, 2, 106, 107, 59, 78], ⟨578, false, (607251/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [29, 30, 102, 107, 112, 23, 39], ⟨237, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [10, 75, 103, 105, 28, 82, 81], ⟨457, true, (64937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 43, 49, 99, 102, 90, 20], ⟨378, true, (9947/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 44, 50, 100, 96, 81, 78], ⟨579, true, (24623/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [5, 81, 96, 102, 97, 82, 0], ⟨569, true, (3189/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [60, 39, 96, 102, 104, 48], ⟨127, true, (1634/15625)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (1634/15625)⟩, ⟨569, true, (3189/25000)⟩, ⟨579, true, (24623/200000)⟩, ⟨378, true, (9947/62500)⟩, ⟨457, true, (64937/500000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (607251/1000000)⟩, ⟨247, false, (145389/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 80, 98, 0, 102, 48, 17], ⟨479, true, (101793/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 81, 99, 1, 100, 82, 2], ⟨579, true, (31579/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [20, 39, 99, 100, 119, 113, 111], ⟨17, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [62, 45, 28, 54, 23, 24], ⟨456, false, (51893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [63, 51, 95, 32, 24, 25], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [16, 88, 43, 56, 31, 89, 3], ⟨569, true, (128317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [64, 19, 31, 98, 122, 28], ⟨36, true, (236881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [65, 20, 32, 99, 80, 30], ⟨56, false, (60989/125000)⟩⟩]
def state8 : List Endpoint := [⟨56, false, (60989/125000)⟩, ⟨36, true, (236881/1000000)⟩, ⟨569, true, (128317/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51893/250000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (31579/250000)⟩, ⟨479, true, (101793/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨56, false, (60989/125000)⟩, ⟨36, true, (236881/1000000)⟩, ⟨569, true, (128317/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51893/250000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨479, true, (101793/500000)⟩, ⟨127, true, (1634/15625)⟩, ⟨378, true, (9947/62500)⟩, ⟨457, true, (64937/500000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (607251/1000000)⟩, ⟨78, true, (37163/250000)⟩, ⟨179, true, (22547/200000)⟩, ⟨568, true, (4421/40000)⟩, ⟨156, true, (120153/500000)⟩, ⟨136, false, (483587/1000000)⟩, ⟨36, false, (124309/250000)⟩, ⟨469, true, (140241/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨136, true, (140967/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286259/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨567, true, (100259/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47967/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 25, 29, 33, 34, 37, 38, 42, 44, 45, 46, 47, 50, 56, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 116, 117, 120, 121, 122, 123, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [34, 15, 20, 61, 64, 63], ⟨346, true, (113363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [35, 16, 21, 62, 35], ⟨156, false, (501561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [26, 27, 29, 63, 64, 58, 55], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 54, 30, 63, 66, 32], ⟨147, true, (160879/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 55, 31, 64, 25, 56, 6], ⟨579, true, (68729/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [16, 53, 19, 30, 27, 15, 77], ⟨236, true, (4041/31250)⟩⟩, ⟨.polynomial 44, [79, 33], ⟨35, true, (86973/125000)⟩⟩, ⟨.polynomial 45, [61, 33], ⟨249, true, (86973/125000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (86973/125000)⟩, ⟨35, true, (86973/125000)⟩, ⟨236, true, (4041/31250)⟩, ⟨579, true, (68729/500000)⟩, ⟨147, true, (160879/1000000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨156, false, (501561/1000000)⟩, ⟨346, true, (113363/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [33, 59], ⟨135, true, (700109/1000000)⟩⟩, ⟨.polynomial 47, [10, 87, 8], ⟨34, true, (110811/250000)⟩⟩, ⟨.polynomial 48, [87, 86, 19], ⟨45, true, (157937/500000)⟩⟩, ⟨.polynomial 49, [88, 16, 7], ⟨14, true, (187249/500000)⟩⟩, ⟨.polynomial 50, [17, 85, 63], ⟨16, true, (306619/1000000)⟩⟩, ⟨.polynomial 51, [18, 25, 62], ⟨18, true, (362271/1000000)⟩⟩, ⟨.polynomial 52, [8, 82, 75], ⟨235, true, (19707/62500)⟩⟩, ⟨.polynomial 53, [52, 80, 21], ⟨247, false, (579909/1000000)⟩⟩]
def state10 : List Endpoint := [⟨247, false, (579909/1000000)⟩, ⟨235, true, (19707/62500)⟩, ⟨18, true, (362271/1000000)⟩, ⟨16, true, (306619/1000000)⟩, ⟨14, true, (187249/500000)⟩, ⟨45, true, (157937/500000)⟩, ⟨34, true, (110811/250000)⟩, ⟨135, true, (700109/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [83, 81, 11], ⟨259, true, (161729/500000)⟩⟩, ⟨.polynomial 55, [16, 76, 35], ⟨349, true, (86651/250000)⟩⟩, ⟨.polynomial 56, [79, 77, 20], ⟨359, true, (314317/1000000)⟩⟩, ⟨.polynomial 57, [79, 27, 68], ⟨138, true, (5393/15625)⟩⟩, ⟨.polynomial 58, [80, 78, 33], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 59, [50, 18, 71], ⟨148, true, (179011/500000)⟩⟩, ⟨.polynomial 60, [76, 19, 70], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 61, [38, 37, 73], ⟨158, true, (443831/1000000)⟩⟩]
def state11 : List Endpoint := [⟨158, true, (443831/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨148, true, (179011/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (5393/15625)⟩, ⟨359, true, (314317/1000000)⟩, ⟨349, true, (86651/250000)⟩, ⟨259, true, (161729/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [49, 38, 72], ⟨578, true, (37973/125000)⟩⟩, ⟨.polynomial 9, [89, 5, 87, 16, 60], ⟨358, true, (122919/1000000)⟩⟩, ⟨.polynomial 63, [14, 96, 104, 97, 73], ⟨146, true, (72007/500000)⟩⟩, ⟨.polynomial 64, [50, 1, 102, 88, 72], ⟨568, true, (113781/1000000)⟩⟩, ⟨.polynomial 11, [107, 58, 102, 99, 72], ⟨129, true, (6229/62500)⟩⟩, ⟨.polynomial 12, [92, 81, 8, 86, 63], ⟨149, true, (115731/1000000)⟩⟩, ⟨.polynomial 65, [93, 81, 90, 3, 46], ⟨147, true, (4029/25000)⟩⟩, ⟨.polynomial 66, [109, 99, 54, 101, 35], ⟨26, true, (84961/500000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (84961/500000)⟩, ⟨147, true, (4029/25000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨129, true, (6229/62500)⟩, ⟨568, true, (113781/1000000)⟩, ⟨146, true, (72007/500000)⟩, ⟨358, true, (122919/1000000)⟩, ⟨578, true, (37973/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [109, 60, 108, 1, 35], ⟨17, true, (24321/200000)⟩⟩, ⟨.polynomial 68, [110, 8, 109, 10, 36], ⟨78, true, (208163/1000000)⟩⟩, ⟨.polynomial 69, [111, 29, 110, 40, 37], ⟨79, true, (115953/1000000)⟩⟩, ⟨.polynomial 70, [55, 112, 86, 25, 95, 113, 79], ⟨367, true, (101051/1000000)⟩⟩, ⟨.polynomial 18, [27, 109, 56, 112, 97, 3, 34], ⟨37, true, (204639/1000000)⟩⟩, ⟨.polynomial 71, [15, 47, 17, 106, 99, 44, 72], ⟨278, true, (277/1600)⟩⟩, ⟨.polynomial 19, [26, 99, 25, 102, 116, 29, 83], ⟨146, true, (78613/500000)⟩⟩, ⟨.polynomial 23, [32, 90, 100, 6, 62, 99, 56], ⟨157, true, (206419/1000000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (206419/1000000)⟩, ⟨146, true, (78613/500000)⟩, ⟨278, true, (277/1600)⟩, ⟨37, true, (204639/1000000)⟩, ⟨367, true, (101051/1000000)⟩, ⟨79, true, (115953/1000000)⟩, ⟨78, true, (208163/1000000)⟩, ⟨17, true, (24321/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨157, true, (206419/1000000)⟩, ⟨146, true, (78613/500000)⟩, ⟨278, true, (277/1600)⟩, ⟨37, true, (204639/1000000)⟩, ⟨367, true, (101051/1000000)⟩, ⟨79, true, (115953/1000000)⟩, ⟨78, true, (208163/1000000)⟩, ⟨17, true, (24321/200000)⟩, ⟨26, true, (84961/500000)⟩, ⟨147, true, (4029/25000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨129, true, (6229/62500)⟩, ⟨568, true, (113781/1000000)⟩, ⟨358, true, (122919/1000000)⟩, ⟨158, true, (443831/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨148, true, (179011/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (5393/15625)⟩, ⟨359, true, (314317/1000000)⟩, ⟨349, true, (86651/250000)⟩, ⟨259, true, (161729/500000)⟩, ⟨247, false, (579909/1000000)⟩, ⟨235, true, (19707/62500)⟩, ⟨18, true, (362271/1000000)⟩, ⟨45, true, (157937/500000)⟩, ⟨135, true, (700109/1000000)⟩, ⟨249, true, (86973/125000)⟩, ⟨35, true, (86973/125000)⟩, ⟨579, true, (68729/500000)⟩, ⟨346, true, (113363/1000000)⟩, ⟨56, false, (60989/125000)⟩, ⟨456, false, (51893/250000)⟩, ⟨479, true, (101793/500000)⟩, ⟨127, true, (1634/15625)⟩, ⟨378, true, (9947/62500)⟩, ⟨136, false, (483587/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨56, true, (286259/1000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 35, 39, 40, 44, 46, 47, 48, 56, 59, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [28, 58, 68, 24, 38, 18, 39], ⟨36, true, (59847/250000)⟩⟩, ⟨.polynomial 24, [26, 58, 84, 17, 85, 15, 50], ⟨457, true, (2157/15625)⟩⟩, ⟨.polynomial 73, [40, 59, 82, 16, 85, 60, 51], ⟨567, true, (50829/500000)⟩⟩, ⟨.polynomial 26, [13, 76, 14, 64, 30, 62, 49], ⟨679, true, (2417/25000)⟩⟩, ⟨.polynomial 74, [14, 39, 21, 19, 24, 61, 47], ⟨789, true, (6517/40000)⟩⟩, ⟨.polynomial 75, [13, 90, 82], ⟨24, true, (177961/500000)⟩⟩, ⟨.polynomial 76, [91, 37, 38], ⟨45, false, (150621/250000)⟩⟩, ⟨.polynomial 30, [91, 90, 5], ⟨45, true, (20253/62500)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (20253/62500)⟩, ⟨45, false, (150621/250000)⟩, ⟨24, true, (177961/500000)⟩, ⟨789, true, (6517/40000)⟩, ⟨679, true, (2417/25000)⟩, ⟨567, true, (50829/500000)⟩, ⟨457, true, (2157/15625)⟩, ⟨36, true, (59847/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [92, 13, 41], ⟨49, true, (412539/1000000)⟩⟩, ⟨.polynomial 33, [92, 89, 6], ⟨56, true, (143829/500000)⟩⟩, ⟨.polynomial 77, [17, 90, 69], ⟨16, true, (61521/200000)⟩⟩, ⟨.polynomial 78, [18, 17, 68], ⟨18, true, (26423/62500)⟩⟩, ⟨.polynomial 79, [58, 89, 13], ⟨126, false, (626269/1000000)⟩⟩, ⟨.polynomial 36, [81, 17, 10], ⟨357, true, (295709/1000000)⟩⟩, ⟨.polynomial 38, [81, 18, 73], ⟨136, true, (287051/1000000)⟩⟩, ⟨.polynomial 80, [12, 27, 71], ⟨578, true, (308439/1000000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (308439/1000000)⟩, ⟨136, true, (287051/1000000)⟩, ⟨357, true, (295709/1000000)⟩, ⟨126, false, (626269/1000000)⟩, ⟨18, true, (26423/62500)⟩, ⟨16, true, (61521/200000)⟩, ⟨56, true, (143829/500000)⟩, ⟨49, true, (412539/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [5, 52], ⟨13, true, (32439/200000)⟩⟩, ⟨.polynomial 40, [6, 48], ⟨15, true, (32179/200000)⟩⟩, ⟨.polynomial 82, [33, 40], ⟨248, true, (66803/500000)⟩⟩, ⟨.polynomial 43, [45], ⟨345, false, (299891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 97, 105, 28, 11, 47], ⟨469, true, (74691/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [74, 89, 11, 20, 74], ⟨36, false, (495837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [75, 90, 12, 21, 5, 64], ⟨136, false, (478627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [76, 91, 13, 22, 5, 49], ⟨156, true, (246841/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (246841/1000000)⟩, ⟨136, false, (478627/1000000)⟩, ⟨36, false, (495837/1000000)⟩, ⟨469, true, (74691/500000)⟩, ⟨345, false, (299891/1000000)⟩, ⟨248, true, (66803/500000)⟩, ⟨15, true, (32179/200000)⟩, ⟨13, true, (32439/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [77, 92, 14, 23, 106, 37], ⟨568, true, (113977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 11, 108, 28, 106, 42, 85], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [19, 24, 109, 110, 81, 73], ⟨247, false, (575231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 11, 33, 110, 114, 50, 106], ⟨237, true, (72899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [78, 12, 34, 111, 81, 41], ⟨357, false, (562289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 38, 63, 105, 108, 98, 47], ⟨378, true, (173263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [3, 91, 103, 107, 51, 92, 59], ⟨569, true, (68723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [76, 64, 103, 107, 109, 42], ⟨127, true, (1317/12500)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (1317/12500)⟩, ⟨569, true, (68723/500000)⟩, ⟨378, true, (173263/1000000)⟩, ⟨357, false, (562289/1000000)⟩, ⟨237, true, (72899/500000)⟩, ⟨247, false, (575231/1000000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨568, true, (113977/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨127, true, (1317/12500)⟩, ⟨569, true, (68723/500000)⟩, ⟨378, true, (173263/1000000)⟩, ⟨357, false, (562289/1000000)⟩, ⟨237, true, (72899/500000)⟩, ⟨247, false, (575231/1000000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨568, true, (113977/1000000)⟩, ⟨156, true, (246841/1000000)⟩, ⟨136, false, (478627/1000000)⟩, ⟨36, false, (495837/1000000)⟩, ⟨469, true, (74691/500000)⟩, ⟨345, false, (299891/1000000)⟩, ⟨248, true, (66803/500000)⟩, ⟨15, true, (32179/200000)⟩, ⟨13, true, (32439/200000)⟩, ⟨136, true, (287051/1000000)⟩, ⟨357, true, (295709/1000000)⟩, ⟨126, false, (626269/1000000)⟩, ⟨18, true, (26423/62500)⟩, ⟨56, true, (143829/500000)⟩, ⟨45, true, (20253/62500)⟩, ⟨24, true, (177961/500000)⟩, ⟨789, true, (6517/40000)⟩, ⟨679, true, (2417/25000)⟩, ⟨567, true, (50829/500000)⟩, ⟨157, true, (206419/1000000)⟩, ⟨146, true, (78613/500000)⟩, ⟨278, true, (277/1600)⟩, ⟨367, true, (101051/1000000)⟩, ⟨78, true, (208163/1000000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨359, true, (314317/1000000)⟩, ⟨249, true, (86973/125000)⟩, ⟨35, true, (86973/125000)⟩, ⟨346, true, (113363/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 32, 33, 34, 36, 38, 42, 47, 51, 59, 60, 62, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 57, 71, 0, 34, 31, 11], ⟨479, true, (207529/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [44, 24, 71, 29, 85, 20, 80], ⟨17, true, (127989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 29, 18, 38, 87, 24, 86], ⟨26, true, (89553/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 11, 19, 69, 38, 18], ⟨36, true, (122539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [45, 12, 20, 70, 55, 18], ⟨56, false, (119843/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [46, 13, 21, 71, 74, 73], ⟨346, true, (28521/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [47, 14, 22, 72, 18, 43], ⟨456, false, (40813/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [48, 15, 23, 73, 48], ⟨156, false, (124111/250000)⟩⟩]
def state18 : List Endpoint := [⟨156, false, (124111/250000)⟩, ⟨456, false, (40813/200000)⟩, ⟨346, true, (28521/250000)⟩, ⟨56, false, (119843/250000)⟩, ⟨36, true, (122539/500000)⟩, ⟨26, true, (89553/500000)⟩, ⟨17, true, (127989/1000000)⟩, ⟨479, true, (207529/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [49, 34, 73, 25, 20, 45], ⟨457, false, (136047/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 34, 38, 75, 76, 70, 41], ⟨468, true, (128637/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 67, 39, 75, 78, 37], ⟨147, true, (82699/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 68, 40, 76, 44, 69, 12], ⟨579, true, (144639/1000000)⟩⟩, ⟨.polynomial 44, [90, 41], ⟨35, true, (700901/1000000)⟩⟩, ⟨.polynomial 45, [72, 37], ⟨249, true, (69653/100000)⟩⟩, ⟨.polynomial 46, [39, 71], ⟨135, true, (175377/250000)⟩⟩, ⟨.polynomial 83, [12, 98, 90], ⟨24, true, (182553/500000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (182553/500000)⟩, ⟨135, true, (175377/250000)⟩, ⟨249, true, (69653/100000)⟩, ⟨35, true, (700901/1000000)⟩, ⟨579, true, (144639/1000000)⟩, ⟨147, true, (82699/500000)⟩, ⟨468, true, (128637/1000000)⟩, ⟨457, false, (136047/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [12, 99, 10], ⟨34, true, (226081/500000)⟩⟩, ⟨.polynomial 49, [99, 15, 6], ⟨14, true, (386387/1000000)⟩⟩, ⟨.polynomial 50, [16, 96, 75], ⟨16, true, (313989/1000000)⟩⟩, ⟨.polynomial 51, [17, 49, 74], ⟨18, true, (13411/31250)⟩⟩, ⟨.polynomial 84, [24, 90, 83], ⟨239, true, (165899/500000)⟩⟩, ⟨.polynomial 54, [93, 91, 9], ⟨259, true, (330639/1000000)⟩⟩, ⟨.polynomial 85, [22, 93, 79], ⟨126, true, (1821/6250)⟩⟩, ⟨.polynomial 55, [17, 87, 34], ⟨349, true, (178233/500000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (178233/500000)⟩, ⟨126, true, (1821/6250)⟩, ⟨259, true, (330639/1000000)⟩, ⟨239, true, (165899/500000)⟩, ⟨18, true, (13411/31250)⟩, ⟨16, true, (313989/1000000)⟩, ⟨14, true, (386387/1000000)⟩, ⟨34, true, (226081/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [90, 88, 25], ⟨359, true, (161723/500000)⟩⟩, ⟨.polynomial 57, [90, 27, 80], ⟨138, true, (359263/1000000)⟩⟩, ⟨.polynomial 58, [91, 89, 32], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 59, [54, 17, 83], ⟨148, true, (378863/1000000)⟩⟩, ⟨.polynomial 60, [87, 18, 82], ⟨478, true, (314637/1000000)⟩⟩, ⟨.polynomial 61, [37, 36, 85], ⟨158, true, (226909/500000)⟩⟩, ⟨.polynomial 62, [55, 37, 84], ⟨578, true, (61727/200000)⟩⟩, ⟨.polynomial 86, [108, 17, 10, 44, 74], ⟨234, true, (124481/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (124481/1000000)⟩, ⟨578, true, (61727/200000)⟩, ⟨158, true, (226909/500000)⟩, ⟨478, true, (314637/1000000)⟩, ⟨148, true, (378863/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (359263/1000000)⟩, ⟨359, true, (161723/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [101, 6, 99, 17, 74], ⟨358, true, (1954/15625)⟩⟩, ⟨.polynomial 64, [53, 0, 113, 99, 84], ⟨568, true, (57339/500000)⟩⟩, ⟨.polynomial 11, [118, 65, 113, 110, 84], ⟨129, true, (12501/125000)⟩⟩, ⟨.polynomial 12, [103, 93, 8, 97, 76], ⟨149, true, (58013/500000)⟩⟩, ⟨.polynomial 66, [88, 29, 119, 109, 56], ⟨246, false, (79579/250000)⟩⟩, ⟨.polynomial 68, [119, 6, 118, 8, 28], ⟨78, true, (21303/100000)⟩⟩, ⟨.polynomial 69, [120, 26, 119, 37, 29], ⟨79, true, (7523/62500)⟩⟩, ⟨.polynomial 87, [16, 121, 96, 23, 39, 122, 89], ⟨267, true, (94091/1000000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (94091/1000000)⟩, ⟨79, true, (7523/62500)⟩, ⟨78, true, (21303/100000)⟩, ⟨246, false, (79579/250000)⟩, ⟨149, true, (58013/500000)⟩, ⟨129, true, (12501/125000)⟩, ⟨568, true, (57339/500000)⟩, ⟨358, true, (1954/15625)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 88, [46, 24, 110, 22, 5, 122, 89], ⟨127, true, (21161/200000)⟩⟩, ⟨.polynomial 70, [57, 123, 98, 24, 106, 124, 91], ⟨367, true, (1606/15625)⟩⟩, ⟨.polynomial 18, [27, 120, 58, 123, 108, 40, 34], ⟨37, true, (41833/200000)⟩⟩, ⟨.polynomial 71, [15, 47, 17, 117, 110, 2, 85], ⟨278, true, (37721/200000)⟩⟩, ⟨.polynomial 89, [101, 113, 103, 29, 33, 110, 47], ⟨146, true, (163809/1000000)⟩⟩, ⟨.polynomial 23, [32, 102, 111, 43, 65, 110, 55], ⟨157, true, (209421/1000000)⟩⟩, ⟨.polynomial 72, [33, 102, 112, 26, 66, 20, 84], ⟨36, true, (25303/100000)⟩⟩, ⟨.polynomial 24, [68, 102, 128, 19, 129, 17, 94], ⟨457, true, (28573/200000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (28573/200000)⟩, ⟨36, true, (25303/100000)⟩, ⟨157, true, (209421/1000000)⟩, ⟨146, true, (163809/1000000)⟩, ⟨278, true, (37721/200000)⟩, ⟨37, true, (41833/200000)⟩, ⟨367, true, (1606/15625)⟩, ⟨127, true, (21161/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨457, true, (28573/200000)⟩, ⟨36, true, (25303/100000)⟩, ⟨157, true, (209421/1000000)⟩, ⟨146, true, (163809/1000000)⟩, ⟨278, true, (37721/200000)⟩, ⟨37, true, (41833/200000)⟩, ⟨367, true, (1606/15625)⟩, ⟨127, true, (21161/200000)⟩, ⟨267, true, (94091/1000000)⟩, ⟨79, true, (7523/62500)⟩, ⟨78, true, (21303/100000)⟩, ⟨246, false, (79579/250000)⟩, ⟨149, true, (58013/500000)⟩, ⟨129, true, (12501/125000)⟩, ⟨568, true, (57339/500000)⟩, ⟨358, true, (1954/15625)⟩, ⟨234, true, (124481/1000000)⟩, ⟨158, true, (226909/500000)⟩, ⟨478, true, (314637/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (359263/1000000)⟩, ⟨359, true, (161723/500000)⟩, ⟨349, true, (178233/500000)⟩, ⟨259, true, (330639/1000000)⟩, ⟨239, true, (165899/500000)⟩, ⟨16, true, (313989/1000000)⟩, ⟨24, true, (182553/500000)⟩, ⟨135, true, (175377/250000)⟩, ⟨249, true, (69653/100000)⟩, ⟨579, true, (144639/1000000)⟩, ⟨147, true, (82699/500000)⟩, ⟨468, true, (128637/1000000)⟩, ⟨457, false, (136047/500000)⟩, ⟨456, false, (40813/200000)⟩, ⟨346, true, (28521/250000)⟩, ⟨56, false, (119843/250000)⟩, ⟨26, true, (89553/500000)⟩, ⟨17, true, (127989/1000000)⟩, ⟨479, true, (207529/1000000)⟩, ⟨378, true, (173263/1000000)⟩, ⟨247, false, (575231/1000000)⟩, ⟨136, false, (478627/1000000)⟩, ⟨56, true, (143829/500000)⟩, ⟨45, true, (20253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 50, 53, 57, 68, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [42, 62, 83, 17, 86, 63, 54], ⟨567, true, (12883/125000)⟩⟩, ⟨.polynomial 26, [13, 9, 14, 67, 29, 65, 52], ⟨679, true, (96971/1000000)⟩⟩, ⟨.polynomial 90, [45, 63, 88, 33, 89, 16, 34], ⟨68, true, (193921/1000000)⟩⟩, ⟨.polynomial 74, [15, 42, 22, 21, 25, 65, 52], ⟨789, true, (168747/1000000)⟩⟩, ⟨.polynomial 76, [92, 39, 37], ⟨45, false, (590437/1000000)⟩⟩, ⟨.polynomial 30, [92, 91, 5], ⟨45, true, (65773/200000)⟩⟩, ⟨.polynomial 32, [93, 15, 44], ⟨49, true, (420897/1000000)⟩⟩, ⟨.polynomial 33, [93, 90, 6], ⟨56, true, (36133/125000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (36133/125000)⟩, ⟨49, true, (420897/1000000)⟩, ⟨45, true, (65773/200000)⟩, ⟨45, false, (590437/1000000)⟩, ⟨789, true, (168747/1000000)⟩, ⟨68, true, (193921/1000000)⟩, ⟨679, true, (96971/1000000)⟩, ⟨567, true, (12883/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [45, 18, 70], ⟨18, true, (434019/1000000)⟩⟩, ⟨.polynomial 79, [60, 89, 12], ⟨126, false, (309843/500000)⟩⟩, ⟨.polynomial 91, [90, 18, 76], ⟨247, true, (280091/1000000)⟩⟩, ⟨.polynomial 92, [18, 19, 75], ⟨126, true, (9153/31250)⟩⟩, ⟨.polynomial 36, [85, 18, 11], ⟨357, true, (9339/31250)⟩⟩, ⟨.polynomial 38, [85, 19, 77], ⟨136, true, (18049/62500)⟩⟩, ⟨.polynomial 80, [13, 28, 75], ⟨578, true, (155371/500000)⟩⟩, ⟨.polynomial 81, [40, 56], ⟨13, true, (41771/250000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (41771/250000)⟩, ⟨578, true, (155371/500000)⟩, ⟨136, true, (18049/62500)⟩, ⟨357, true, (9339/31250)⟩, ⟨126, true, (9153/31250)⟩, ⟨247, true, (280091/1000000)⟩, ⟨126, false, (309843/500000)⟩, ⟨18, true, (434019/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 40, [41, 51], ⟨15, true, (33371/200000)⟩⟩, ⟨.polynomial 82, [35, 57], ⟨248, true, (137717/1000000)⟩⟩, ⟨.polynomial 43, [45], ⟨345, false, (74623/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [79, 99, 107, 55, 12, 47], ⟨469, true, (150609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [78, 93, 12, 21, 78], ⟨36, false, (494431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [79, 94, 13, 22, 5, 69], ⟨136, false, (238351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [80, 95, 14, 23, 5, 49], ⟨156, true, (124529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [81, 96, 15, 24, 108, 38], ⟨568, true, (114879/1000000)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (114879/1000000)⟩, ⟨156, true, (124529/500000)⟩, ⟨136, false, (238351/500000)⟩, ⟨36, false, (494431/1000000)⟩, ⟨469, true, (150609/1000000)⟩, ⟨345, false, (74623/250000)⟩, ⟨248, true, (137717/1000000)⟩, ⟨15, true, (33371/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 11, 110, 29, 108, 43, 89], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [20, 25, 111, 112, 85, 77], ⟨247, false, (572889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [81, 11, 36, 112, 84, 41], ⟨357, false, (139299/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [80, 23, 36, 37, 117, 109, 51], ⟨237, true, (151039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 31, 16, 108, 110, 102, 48], ⟨368, true, (121251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 59, 36, 18, 111, 103, 49], ⟨378, true, (89043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 96, 38, 110, 53, 97, 59], ⟨569, true, (139959/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [21, 95, 39, 38, 59, 43, 11], ⟨479, true, (4181/20000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (4181/20000)⟩, ⟨569, true, (139959/1000000)⟩, ⟨378, true, (89043/500000)⟩, ⟨368, true, (121251/1000000)⟩, ⟨237, true, (151039/1000000)⟩, ⟨357, false, (139299/250000)⟩, ⟨247, false, (572889/1000000)⟩, ⟨179, true, (115051/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨479, true, (4181/20000)⟩, ⟨569, true, (139959/1000000)⟩, ⟨378, true, (89043/500000)⟩, ⟨368, true, (121251/1000000)⟩, ⟨237, true, (151039/1000000)⟩, ⟨357, false, (139299/250000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨568, true, (114879/1000000)⟩, ⟨156, true, (124529/500000)⟩, ⟨136, false, (238351/500000)⟩, ⟨36, false, (494431/1000000)⟩, ⟨469, true, (150609/1000000)⟩, ⟨345, false, (74623/250000)⟩, ⟨248, true, (137717/1000000)⟩, ⟨15, true, (33371/200000)⟩, ⟨136, true, (18049/62500)⟩, ⟨357, true, (9339/31250)⟩, ⟨126, true, (9153/31250)⟩, ⟨247, true, (280091/1000000)⟩, ⟨18, true, (434019/1000000)⟩, ⟨56, true, (36133/125000)⟩, ⟨45, true, (65773/200000)⟩, ⟨789, true, (168747/1000000)⟩, ⟨68, true, (193921/1000000)⟩, ⟨679, true, (96971/1000000)⟩, ⟨567, true, (12883/125000)⟩, ⟨36, true, (25303/100000)⟩, ⟨157, true, (209421/1000000)⟩, ⟨146, true, (163809/1000000)⟩, ⟨278, true, (37721/200000)⟩, ⟨367, true, (1606/15625)⟩, ⟨127, true, (21161/200000)⟩, ⟨78, true, (21303/100000)⟩, ⟨246, false, (79579/250000)⟩, ⟨149, true, (58013/500000)⟩, ⟨234, true, (124481/1000000)⟩, ⟨478, true, (314637/1000000)⟩, ⟨359, true, (161723/500000)⟩, ⟨24, true, (182553/500000)⟩, ⟨346, true, (28521/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 42, 43, 44, 48, 50, 53, 58, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [46, 22, 73, 29, 85, 19, 80], ⟨17, true, (129183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [46, 29, 16, 40, 87, 39, 86], ⟨26, true, (45663/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [46, 10, 17, 71, 56, 16], ⟨56, false, (238503/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [47, 11, 18, 72, 75, 74], ⟨346, true, (14291/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [48, 12, 19, 73, 16, 44], ⟨456, false, (203047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [49, 13, 20, 74, 49], ⟨156, false, (494711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [50, 33, 74, 22, 18, 46], ⟨457, false, (271739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 32, 37, 76, 77, 71, 43], ⟨468, true, (16249/125000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (16249/125000)⟩, ⟨457, false, (271739/1000000)⟩, ⟨156, false, (494711/1000000)⟩, ⟨456, false, (203047/1000000)⟩, ⟨346, true, (14291/125000)⟩, ⟨56, false, (238503/500000)⟩, ⟨26, true, (45663/250000)⟩, ⟨17, true, (129183/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [17, 68, 38, 76, 43, 55, 41], ⟨247, false, (572319/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 69, 39, 77, 80, 37], ⟨147, true, (3347/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 70, 40, 78, 47, 71, 11], ⟨579, true, (147119/1000000)⟩⟩, ⟨.polynomial 44, [90, 41], ⟨35, true, (351317/500000)⟩⟩, ⟨.polynomial 45, [74, 36], ⟨249, true, (696821/1000000)⟩⟩, ⟨.polynomial 46, [38, 73], ⟨135, true, (351457/500000)⟩⟩, ⟨.polynomial 83, [12, 98, 90], ⟨24, true, (92163/250000)⟩⟩, ⟨.polynomial 47, [41, 99, 11], ⟨34, true, (230179/500000)⟩⟩]
def state29 : List Endpoint := [⟨34, true, (230179/500000)⟩, ⟨24, true, (92163/250000)⟩, ⟨135, true, (351457/500000)⟩, ⟨249, true, (696821/1000000)⟩, ⟨35, true, (351317/500000)⟩, ⟨579, true, (147119/1000000)⟩, ⟨147, true, (3347/20000)⟩, ⟨247, false, (572319/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 49, [99, 15, 6], ⟨14, true, (389533/1000000)⟩⟩, ⟨.polynomial 93, [101, 40, 9], ⟨48, true, (416913/1000000)⟩⟩, ⟨.polynomial 50, [17, 97, 78], ⟨16, true, (315183/1000000)⟩⟩, ⟨.polynomial 51, [18, 51, 77], ⟨18, true, (435213/1000000)⟩⟩, ⟨.polynomial 84, [24, 93, 86], ⟨239, true, (337039/1000000)⟩⟩, ⟨.polynomial 54, [95, 94, 10], ⟨259, true, (333119/1000000)⟩⟩, ⟨.polynomial 55, [18, 89, 33], ⟨349, true, (357937/1000000)⟩⟩, ⟨.polynomial 56, [92, 90, 24], ⟨359, true, (325959/1000000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (325959/1000000)⟩, ⟨349, true, (357937/1000000)⟩, ⟨259, true, (333119/1000000)⟩, ⟨239, true, (337039/1000000)⟩, ⟨18, true, (435213/1000000)⟩, ⟨16, true, (315183/1000000)⟩, ⟨48, true, (416913/1000000)⟩, ⟨14, true, (389533/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [92, 26, 82], ⟨138, true, (182043/500000)⟩⟩, ⟨.polynomial 58, [93, 91, 31], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 59, [54, 18, 85], ⟨148, true, (386801/1000000)⟩⟩, ⟨.polynomial 60, [89, 19, 84], ⟨478, true, (39499/125000)⟩⟩, ⟨.polynomial 61, [36, 35, 87], ⟨158, true, (456937/1000000)⟩⟩, ⟨.polynomial 62, [54, 36, 86], ⟨578, true, (310943/1000000)⟩⟩, ⟨.polynomial 86, [108, 17, 9, 43, 76], ⟨234, true, (31723/250000)⟩⟩, ⟨.polynomial 9, [103, 6, 101, 17, 76], ⟨358, true, (25177/200000)⟩⟩]
def state31 : List Endpoint := [⟨358, true, (25177/200000)⟩, ⟨234, true, (31723/250000)⟩, ⟨578, true, (310943/1000000)⟩, ⟨158, true, (456937/1000000)⟩, ⟨478, true, (39499/125000)⟩, ⟨148, true, (386801/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (182043/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [52, 0, 113, 101, 86], ⟨568, true, (7197/62500)⟩⟩, ⟨.polynomial 11, [118, 67, 113, 110, 86], ⟨129, true, (25011/250000)⟩⟩, ⟨.polynomial 12, [105, 95, 8, 99, 78], ⟨149, true, (116057/1000000)⟩⟩, ⟨.polynomial 66, [90, 30, 119, 110, 55], ⟨246, false, (157519/500000)⟩⟩, ⟨.polynomial 68, [119, 6, 118, 8, 29], ⟨78, true, (107281/500000)⟩⟩, ⟨.polynomial 69, [120, 26, 119, 37, 30], ⟨79, true, (24379/200000)⟩⟩, ⟨.polynomial 87, [55, 121, 98, 23, 69, 122, 91], ⟨267, true, (47387/500000)⟩⟩, ⟨.polynomial 88, [45, 24, 112, 22, 5, 122, 91], ⟨127, true, (106757/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (106757/1000000)⟩, ⟨267, true, (47387/500000)⟩, ⟨79, true, (24379/200000)⟩, ⟨78, true, (107281/500000)⟩, ⟨246, false, (157519/500000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨129, true, (25011/250000)⟩, ⟨568, true, (7197/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [55, 123, 100, 24, 108, 124, 93], ⟨367, true, (104011/1000000)⟩⟩, ⟨.polynomial 18, [27, 120, 56, 123, 110, 40, 35], ⟨37, true, (26339/125000)⟩⟩, ⟨.polynomial 71, [15, 46, 17, 60, 112, 2, 87], ⟨278, true, (24291/125000)⟩⟩, ⟨.polynomial 89, [103, 115, 105, 29, 33, 112, 48], ⟨146, true, (165867/1000000)⟩⟩, ⟨.polynomial 94, [65, 47, 108, 70, 26, 113, 95], ⟨346, true, (116577/1000000)⟩⟩, ⟨.polynomial 23, [33, 105, 114, 44, 65, 113, 55], ⟨157, true, (13177/62500)⟩⟩, ⟨.polynomial 72, [34, 105, 115, 26, 66, 21, 87], ⟨36, true, (51243/200000)⟩⟩, ⟨.polynomial 24, [68, 105, 129, 20, 130, 18, 97], ⟨457, true, (5793/40000)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (5793/40000)⟩, ⟨36, true, (51243/200000)⟩, ⟨157, true, (13177/62500)⟩, ⟨346, true, (116577/1000000)⟩, ⟨146, true, (165867/1000000)⟩, ⟨278, true, (24291/125000)⟩, ⟨37, true, (26339/125000)⟩, ⟨367, true, (104011/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨457, true, (5793/40000)⟩, ⟨36, true, (51243/200000)⟩, ⟨157, true, (13177/62500)⟩, ⟨346, true, (116577/1000000)⟩, ⟨146, true, (165867/1000000)⟩, ⟨278, true, (24291/125000)⟩, ⟨37, true, (26339/125000)⟩, ⟨367, true, (104011/1000000)⟩, ⟨127, true, (106757/1000000)⟩, ⟨267, true, (47387/500000)⟩, ⟨79, true, (24379/200000)⟩, ⟨78, true, (107281/500000)⟩, ⟨246, false, (157519/500000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨129, true, (25011/250000)⟩, ⟨568, true, (7197/62500)⟩, ⟨358, true, (25177/200000)⟩, ⟨234, true, (31723/250000)⟩, ⟨158, true, (456937/1000000)⟩, ⟨478, true, (39499/125000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (182043/500000)⟩, ⟨359, true, (325959/1000000)⟩, ⟨349, true, (357937/1000000)⟩, ⟨259, true, (333119/1000000)⟩, ⟨239, true, (337039/1000000)⟩, ⟨16, true, (315183/1000000)⟩, ⟨24, true, (92163/250000)⟩, ⟨135, true, (351457/500000)⟩, ⟨249, true, (696821/1000000)⟩, ⟨579, true, (147119/1000000)⟩, ⟨147, true, (3347/20000)⟩, ⟨247, false, (572319/1000000)⟩, ⟨468, true, (16249/125000)⟩, ⟨457, false, (271739/1000000)⟩, ⟨456, false, (203047/1000000)⟩, ⟨56, false, (238503/500000)⟩, ⟨26, true, (45663/250000)⟩, ⟨17, true, (129183/1000000)⟩, ⟨479, true, (4181/20000)⟩, ⟨378, true, (89043/500000)⟩, ⟨136, false, (238351/500000)⟩, ⟨56, true, (36133/125000)⟩, ⟨45, true, (65773/200000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 50, 57, 68, 69, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [42, 62, 83, 18, 86, 63, 54], ⟨567, true, (103623/1000000)⟩⟩, ⟨.polynomial 26, [14, 10, 15, 67, 30, 65, 52], ⟨679, true, (971/10000)⟩⟩, ⟨.polynomial 90, [45, 63, 88, 35, 89, 17, 36], ⟨68, true, (6139/31250)⟩⟩, ⟨.polynomial 74, [16, 43, 23, 22, 26, 65, 52], ⟨789, true, (170093/1000000)⟩⟩, ⟨.polynomial 95, [5, 92, 7], ⟨34, true, (7278/15625)⟩⟩, ⟨.polynomial 76, [93, 41, 40], ⟨45, false, (587053/1000000)⟩⟩, ⟨.polynomial 30, [93, 92, 6], ⟨45, true, (13233/40000)⟩⟩, ⟨.polynomial 32, [94, 17, 46], ⟨49, true, (84789/200000)⟩⟩]
def state34 : List Endpoint := [⟨49, true, (84789/200000)⟩, ⟨45, true, (13233/40000)⟩, ⟨45, false, (587053/1000000)⟩, ⟨34, true, (7278/15625)⟩, ⟨789, true, (170093/1000000)⟩, ⟨68, true, (6139/31250)⟩, ⟨679, true, (971/10000)⟩, ⟨567, true, (103623/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [94, 91, 7], ⟨56, true, (289623/1000000)⟩⟩, ⟨.polynomial 78, [47, 20, 71], ⟨18, true, (87349/200000)⟩⟩, ⟨.polynomial 79, [61, 90, 14], ⟨126, false, (154407/250000)⟩⟩, ⟨.polynomial 91, [91, 20, 77], ⟨247, true, (140387/500000)⟩⟩, ⟨.polynomial 92, [20, 21, 76], ⟨126, true, (294531/1000000)⟩⟩, ⟨.polynomial 36, [86, 20, 12], ⟨357, true, (150317/500000)⟩⟩, ⟨.polynomial 38, [86, 21, 78], ⟨136, true, (290011/1000000)⟩⟩, ⟨.polynomial 80, [14, 30, 76], ⟨578, true, (12471/40000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (12471/40000)⟩, ⟨136, true, (290011/1000000)⟩, ⟨357, true, (150317/500000)⟩, ⟨126, true, (294531/1000000)⟩, ⟨247, true, (140387/500000)⟩, ⟨126, false, (154407/250000)⟩, ⟨18, true, (87349/200000)⟩, ⟨56, true, (289623/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 81, [42, 57], ⟨13, true, (21039/125000)⟩⟩, ⟨.polynomial 40, [43, 53], ⟨15, true, (84109/500000)⟩⟩, ⟨.polynomial 82, [37, 50], ⟨248, true, (139209/1000000)⟩⟩, ⟨.polynomial 43, [47], ⟨345, false, (148543/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [80, 100, 108, 57, 12, 49], ⟨469, true, (151059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [79, 94, 12, 22, 79], ⟨36, false, (30867/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [80, 95, 13, 23, 5, 70], ⟨136, false, (476013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [81, 96, 14, 24, 5, 51], ⟨156, true, (50023/200000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (50023/200000)⟩, ⟨136, false, (476013/1000000)⟩, ⟨36, false, (30867/62500)⟩, ⟨469, true, (151059/1000000)⟩, ⟨345, false, (148543/500000)⟩, ⟨248, true, (139209/1000000)⟩, ⟨15, true, (84109/500000)⟩, ⟨13, true, (21039/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [82, 97, 15, 25, 109, 40], ⟨568, true, (115233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 11, 111, 31, 109, 45, 90], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [20, 26, 112, 113, 86, 78], ⟨247, false, (286107/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [82, 11, 38, 113, 85, 43], ⟨357, false, (69447/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [81, 24, 38, 39, 118, 110, 53], ⟨237, true, (152739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 33, 16, 109, 111, 103, 50], ⟨368, true, (121763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [81, 61, 38, 18, 112, 104, 51], ⟨378, true, (179839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 97, 40, 111, 55, 98, 61], ⟨569, true, (140821/1000000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (140821/1000000)⟩, ⟨378, true, (179839/1000000)⟩, ⟨368, true, (121763/1000000)⟩, ⟨237, true, (152739/1000000)⟩, ⟨357, false, (69447/125000)⟩, ⟨247, false, (286107/500000)⟩, ⟨179, true, (4603/40000)⟩, ⟨568, true, (115233/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨569, true, (140821/1000000)⟩, ⟨378, true, (179839/1000000)⟩, ⟨368, true, (121763/1000000)⟩, ⟨237, true, (152739/1000000)⟩, ⟨357, false, (69447/125000)⟩, ⟨179, true, (4603/40000)⟩, ⟨568, true, (115233/1000000)⟩, ⟨156, true, (50023/200000)⟩, ⟨136, false, (476013/1000000)⟩, ⟨36, false, (30867/62500)⟩, ⟨469, true, (151059/1000000)⟩, ⟨345, false, (148543/500000)⟩, ⟨248, true, (139209/1000000)⟩, ⟨15, true, (84109/500000)⟩, ⟨136, true, (290011/1000000)⟩, ⟨357, true, (150317/500000)⟩, ⟨126, true, (294531/1000000)⟩, ⟨126, false, (154407/250000)⟩, ⟨18, true, (87349/200000)⟩, ⟨56, true, (289623/1000000)⟩, ⟨45, true, (13233/40000)⟩, ⟨34, true, (7278/15625)⟩, ⟨789, true, (170093/1000000)⟩, ⟨68, true, (6139/31250)⟩, ⟨679, true, (971/10000)⟩, ⟨567, true, (103623/1000000)⟩, ⟨36, true, (51243/200000)⟩, ⟨157, true, (13177/62500)⟩, ⟨346, true, (116577/1000000)⟩, ⟨146, true, (165867/1000000)⟩, ⟨278, true, (24291/125000)⟩, ⟨367, true, (104011/1000000)⟩, ⟨127, true, (106757/1000000)⟩, ⟨267, true, (47387/500000)⟩, ⟨78, true, (107281/500000)⟩, ⟨246, false, (157519/500000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨234, true, (31723/250000)⟩, ⟨478, true, (39499/125000)⟩, ⟨359, true, (325959/1000000)⟩, ⟨24, true, (92163/250000)⟩, ⟨249, true, (696821/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 23, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 45, 49, 51, 54, 59, 61, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 61, 33, 32, 41, 36, 10], ⟨479, true, (52389/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [49, 23, 75, 31, 87, 19, 82], ⟨17, true, (2023/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 31, 16, 30, 89, 42, 88], ⟨26, true, (92103/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [49, 10, 17, 73, 58, 16], ⟨56, false, (95127/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [50, 11, 18, 74, 15, 46], ⟨456, false, (202209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [51, 12, 19, 75, 51], ⟨156, false, (123371/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [52, 33, 75, 21, 17, 48], ⟨457, false, (67847/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 32, 38, 77, 78, 72, 45], ⟨468, true, (130327/1000000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (130327/1000000)⟩, ⟨457, false, (67847/250000)⟩, ⟨156, false, (123371/250000)⟩, ⟨456, false, (202209/1000000)⟩, ⟨56, false, (95127/200000)⟩, ⟨26, true, (92103/500000)⟩, ⟨17, true, (2023/15625)⟩, ⟨479, true, (52389/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [16, 69, 39, 77, 45, 57, 43], ⟨247, false, (570767/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 70, 40, 78, 81, 38], ⟨147, true, (83997/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 71, 41, 79, 49, 72, 10], ⟨579, true, (9241/62500)⟩⟩, ⟨.polynomial 44, [91, 42], ⟨35, true, (703861/1000000)⟩⟩, ⟨.polynomial 45, [75, 36], ⟨249, true, (13939/20000)⟩⟩, ⟨.polynomial 46, [38, 74], ⟨135, true, (703473/1000000)⟩⟩, ⟨.polynomial 83, [11, 99, 91], ⟨24, true, (185103/500000)⟩⟩, ⟨.polynomial 49, [99, 13, 5], ⟨14, true, (195233/500000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (195233/500000)⟩, ⟨24, true, (185103/500000)⟩, ⟨135, true, (703473/1000000)⟩, ⟨249, true, (13939/20000)⟩, ⟨35, true, (703861/1000000)⟩, ⟨579, true, (9241/62500)⟩, ⟨147, true, (83997/500000)⟩, ⟨247, false, (570767/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 93, [101, 39, 8], ⟨48, true, (16791/40000)⟩⟩, ⟨.polynomial 51, [15, 51, 76], ⟨18, true, (218517/500000)⟩⟩, ⟨.polynomial 84, [21, 92, 85], ⟨239, true, (338739/1000000)⟩⟩, ⟨.polynomial 54, [94, 93, 8], ⟨259, true, (10433/31250)⟩⟩, ⟨.polynomial 55, [48, 88, 30], ⟨349, true, (90159/250000)⟩⟩, ⟨.polynomial 56, [91, 89, 21], ⟨359, true, (326821/1000000)⟩⟩, ⟨.polynomial 57, [91, 23, 81], ⟨138, true, (365839/1000000)⟩⟩, ⟨.polynomial 58, [92, 90, 28], ⟨139, true, (12043/40000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (12043/40000)⟩, ⟨138, true, (365839/1000000)⟩, ⟨359, true, (326821/1000000)⟩, ⟨349, true, (90159/250000)⟩, ⟨259, true, (10433/31250)⟩, ⟨239, true, (338739/1000000)⟩, ⟨18, true, (218517/500000)⟩, ⟨48, true, (16791/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [53, 16, 84], ⟨148, true, (194597/500000)⟩⟩, ⟨.polynomial 60, [88, 17, 83], ⟨478, true, (316327/1000000)⟩⟩, ⟨.polynomial 61, [33, 32, 86], ⟨158, true, (114587/250000)⟩⟩, ⟨.polynomial 62, [52, 33, 85], ⟨578, true, (19491/62500)⟩⟩, ⟨.polynomial 86, [107, 15, 9, 40, 76], ⟨234, true, (127749/1000000)⟩⟩, ⟨.polynomial 9, [102, 6, 100, 15, 76], ⟨358, true, (126191/1000000)⟩⟩, ⟨.polynomial 64, [49, 0, 112, 100, 85], ⟨568, true, (57667/500000)⟩⟩, ⟨.polynomial 11, [117, 67, 112, 109, 85], ⟨129, true, (6253/62500)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (6253/62500)⟩, ⟨568, true, (57667/500000)⟩, ⟨358, true, (126191/1000000)⟩, ⟨234, true, (127749/1000000)⟩, ⟨578, true, (19491/62500)⟩, ⟨158, true, (114587/250000)⟩, ⟨478, true, (316327/1000000)⟩, ⟨148, true, (194597/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [104, 94, 8, 98, 78], ⟨149, true, (5803/50000)⟩⟩, ⟨.polynomial 66, [89, 28, 118, 109, 52], ⟨246, false, (313009/1000000)⟩⟩, ⟨.polynomial 67, [118, 61, 117, 24, 27], ⟨17, true, (129817/1000000)⟩⟩, ⟨.polynomial 68, [119, 7, 118, 9, 28], ⟨78, true, (215267/1000000)⟩⟩, ⟨.polynomial 69, [120, 25, 119, 35, 29], ⟨79, true, (61239/500000)⟩⟩, ⟨.polynomial 87, [53, 121, 98, 22, 69, 122, 91], ⟨267, true, (19057/200000)⟩⟩, ⟨.polynomial 88, [43, 23, 112, 22, 6, 122, 91], ⟨127, true, (107091/1000000)⟩⟩, ⟨.polynomial 70, [53, 123, 100, 60, 108, 124, 93], ⟨367, true, (104833/1000000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (104833/1000000)⟩, ⟨127, true, (107091/1000000)⟩, ⟨267, true, (19057/200000)⟩, ⟨79, true, (61239/500000)⟩, ⟨78, true, (215267/1000000)⟩, ⟨17, true, (129817/1000000)⟩, ⟨246, false, (313009/1000000)⟩, ⟨149, true, (5803/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨367, true, (104833/1000000)⟩, ⟨127, true, (107091/1000000)⟩, ⟨267, true, (19057/200000)⟩, ⟨79, true, (61239/500000)⟩, ⟨78, true, (215267/1000000)⟩, ⟨17, true, (129817/1000000)⟩, ⟨246, false, (313009/1000000)⟩, ⟨149, true, (5803/50000)⟩, ⟨129, true, (6253/62500)⟩, ⟨568, true, (57667/500000)⟩, ⟨358, true, (126191/1000000)⟩, ⟨234, true, (127749/1000000)⟩, ⟨158, true, (114587/250000)⟩, ⟨478, true, (316327/1000000)⟩, ⟨148, true, (194597/500000)⟩, ⟨139, true, (12043/40000)⟩, ⟨138, true, (365839/1000000)⟩, ⟨359, true, (326821/1000000)⟩, ⟨349, true, (90159/250000)⟩, ⟨259, true, (10433/31250)⟩, ⟨239, true, (338739/1000000)⟩, ⟨18, true, (218517/500000)⟩, ⟨48, true, (16791/40000)⟩, ⟨24, true, (185103/500000)⟩, ⟨135, true, (703473/1000000)⟩, ⟨249, true, (13939/20000)⟩, ⟨35, true, (703861/1000000)⟩, ⟨579, true, (9241/62500)⟩, ⟨147, true, (83997/500000)⟩, ⟨247, false, (570767/1000000)⟩, ⟨468, true, (130327/1000000)⟩, ⟨457, false, (67847/250000)⟩, ⟨156, false, (123371/250000)⟩, ⟨56, false, (95127/200000)⟩, ⟨26, true, (92103/500000)⟩, ⟨479, true, (52389/250000)⟩, ⟨378, true, (179839/1000000)⟩, ⟨368, true, (121763/1000000)⟩, ⟨357, false, (69447/125000)⟩, ⟨36, false, (30867/62500)⟩, ⟨136, true, (290011/1000000)⟩, ⟨56, true, (289623/1000000)⟩, ⟨45, true, (13233/40000)⟩, ⟨36, true, (51243/200000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 41, 42, 44, 49, 54, 59, 60, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [24, 81, 40, 84, 72, 5, 32], ⟨37, true, (52923/250000)⟩⟩, ⟨.polynomial 89, [64, 76, 66, 25, 29, 73, 39], ⟨146, true, (20819/125000)⟩⟩, ⟨.polynomial 94, [44, 39, 69, 45, 24, 74, 56], ⟨346, true, (117683/1000000)⟩⟩, ⟨.polynomial 23, [29, 66, 75, 8, 44, 74, 42], ⟨157, true, (105763/500000)⟩⟩, ⟨.polynomial 72, [30, 66, 76, 25, 45, 20, 49], ⟨36, true, (257423/1000000)⟩⟩, ⟨.polynomial 24, [47, 66, 89, 19, 90, 17, 58], ⟨457, true, (145537/1000000)⟩⟩, ⟨.polynomial 73, [47, 67, 87, 18, 90, 68, 59], ⟨567, true, (51933/500000)⟩⟩, ⟨.polynomial 26, [14, 9, 15, 72, 32, 70, 58], ⟨679, true, (48591/500000)⟩⟩]
def state43 : List Endpoint := [⟨679, true, (48591/500000)⟩, ⟨567, true, (51933/500000)⟩, ⟨457, true, (145537/1000000)⟩, ⟨36, true, (257423/1000000)⟩, ⟨157, true, (105763/500000)⟩, ⟨346, true, (117683/1000000)⟩, ⟨146, true, (20819/125000)⟩, ⟨37, true, (52923/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 90, [50, 68, 92, 38, 93, 17, 39], ⟨68, true, (197551/1000000)⟩⟩, ⟨.polynomial 74, [16, 45, 24, 22, 27, 70, 58], ⟨789, true, (10671/62500)⟩⟩, ⟨.polynomial 95, [5, 96, 7], ⟨34, true, (234053/500000)⟩⟩, ⟨.polynomial 30, [96, 95, 5], ⟨45, true, (331537/1000000)⟩⟩, ⟨.polynomial 32, [97, 15, 47], ⟨49, true, (212517/500000)⟩⟩, ⟨.polynomial 33, [97, 94, 6], ⟨56, true, (144933/500000)⟩⟩, ⟨.polynomial 77, [19, 95, 77], ⟨16, true, (315817/1000000)⟩⟩, ⟨.polynomial 78, [20, 19, 76], ⟨18, true, (109521/250000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (109521/250000)⟩, ⟨16, true, (315817/1000000)⟩, ⟨56, true, (144933/500000)⟩, ⟨49, true, (212517/500000)⟩, ⟨45, true, (331537/1000000)⟩, ⟨34, true, (234053/500000)⟩, ⟨789, true, (10671/62500)⟩, ⟨68, true, (197551/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 79, [67, 95, 14], ⟨126, false, (616943/1000000)⟩⟩, ⟨.polynomial 91, [96, 19, 82], ⟨247, true, (56257/200000)⟩⟩, ⟨.polynomial 92, [19, 20, 81], ⟨126, true, (18461/62500)⟩⟩, ⟨.polynomial 36, [91, 19, 12], ⟨357, true, (301699/1000000)⟩⟩, ⟨.polynomial 38, [91, 20, 83], ⟨136, true, (290833/1000000)⟩⟩, ⟨.polynomial 80, [14, 30, 81], ⟨578, true, (1561/5000)⟩⟩, ⟨.polynomial 40, [7, 55], ⟨15, true, (8449/50000)⟩⟩, ⟨.polynomial 82, [36, 52], ⟨248, true, (139837/1000000)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (139837/1000000)⟩, ⟨15, true, (8449/50000)⟩, ⟨578, true, (1561/5000)⟩, ⟨136, true, (290833/1000000)⟩, ⟨357, true, (301699/1000000)⟩, ⟨126, true, (18461/62500)⟩, ⟨247, true, (56257/200000)⟩, ⟨126, false, (616943/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 41, [1], ⟨13, true, (8449/50000)⟩⟩, ⟨.polynomial 43, [49], ⟨345, false, (296527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [85, 105, 112, 60, 13, 51], ⟨469, true, (151223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [84, 99, 13, 22, 84], ⟨36, false, (493629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [85, 100, 14, 23, 3, 76], ⟨136, false, (475699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [86, 101, 15, 24, 6, 53], ⟨156, true, (10023/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [87, 102, 16, 25, 113, 40], ⟨568, true, (115369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 11, 115, 30, 113, 46, 95], ⟨179, true, (115077/1000000)⟩⟩]
def state46 : List Endpoint := [⟨179, true, (115077/1000000)⟩, ⟨568, true, (115369/1000000)⟩, ⟨156, true, (10023/40000)⟩, ⟨136, false, (475699/1000000)⟩, ⟨36, false, (493629/1000000)⟩, ⟨469, true, (151223/1000000)⟩, ⟨345, false, (296527/1000000)⟩, ⟨13, true, (8449/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [86, 10, 36, 116, 89, 42], ⟨357, false, (277419/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [85, 23, 36, 37, 121, 113, 53], ⟨237, true, (153353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 32, 15, 113, 114, 107, 50], ⟨368, true, (121949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [86, 63, 36, 17, 115, 108, 51], ⟨378, true, (180559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [65, 101, 38, 115, 55, 102, 63], ⟨569, true, (70591/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [20, 100, 39, 38, 62, 44, 10], ⟨479, true, (3277/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [87, 36, 17, 35, 126, 61, 125], ⟨26, true, (9249/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [87, 9, 18, 111, 96, 16], ⟨56, false, (118683/250000)⟩⟩]
def state47 : List Endpoint := [⟨56, false, (118683/250000)⟩, ⟨26, true, (9249/50000)⟩, ⟨479, true, (3277/15625)⟩, ⟨569, true, (70591/500000)⟩, ⟨378, true, (180559/1000000)⟩, ⟨368, true, (121949/1000000)⟩, ⟨237, true, (153353/1000000)⟩, ⟨357, false, (277419/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨56, false, (118683/250000)⟩, ⟨26, true, (9249/50000)⟩, ⟨479, true, (3277/15625)⟩, ⟨569, true, (70591/500000)⟩, ⟨378, true, (180559/1000000)⟩, ⟨368, true, (121949/1000000)⟩, ⟨237, true, (153353/1000000)⟩, ⟨357, false, (277419/500000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨568, true, (115369/1000000)⟩, ⟨156, true, (10023/40000)⟩, ⟨136, false, (475699/1000000)⟩, ⟨36, false, (493629/1000000)⟩, ⟨469, true, (151223/1000000)⟩, ⟨345, false, (296527/1000000)⟩, ⟨248, true, (139837/1000000)⟩, ⟨136, true, (290833/1000000)⟩, ⟨357, true, (301699/1000000)⟩, ⟨126, true, (18461/62500)⟩, ⟨18, true, (109521/250000)⟩, ⟨56, true, (144933/500000)⟩, ⟨45, true, (331537/1000000)⟩, ⟨34, true, (234053/500000)⟩, ⟨68, true, (197551/1000000)⟩, ⟨679, true, (48591/500000)⟩, ⟨567, true, (51933/500000)⟩, ⟨36, true, (257423/1000000)⟩, ⟨157, true, (105763/500000)⟩, ⟨346, true, (117683/1000000)⟩, ⟨146, true, (20819/125000)⟩, ⟨367, true, (104833/1000000)⟩, ⟨127, true, (107091/1000000)⟩, ⟨17, true, (129817/1000000)⟩, ⟨246, false, (313009/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨234, true, (127749/1000000)⟩, ⟨478, true, (316327/1000000)⟩, ⟨359, true, (326821/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 24, 26, 28, 29, 31, 32, 33, 35, 36, 37, 38, 40, 41, 45, 46, 48, 51, 53, 57, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [42, 10, 16, 66, 14, 38], ⟨456, false, (201757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [43, 28, 66, 18, 15, 39], ⟨457, false, (135623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 27, 32, 68, 69, 63, 38], ⟨468, true, (130433/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [14, 60, 33, 68, 38, 48, 36], ⟨247, false, (570001/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 61, 34, 69, 72, 33], ⟨147, true, (168239/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 62, 35, 70, 42, 63, 8], ⟨579, true, (37033/250000)⟩⟩, ⟨.polynomial 44, [81, 36], ⟨35, true, (704683/1000000)⟩⟩, ⟨.polynomial 45, [66, 31], ⟨249, true, (87129/125000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (87129/125000)⟩, ⟨35, true, (704683/1000000)⟩, ⟨579, true, (37033/250000)⟩, ⟨147, true, (168239/1000000)⟩, ⟨247, false, (570001/1000000)⟩, ⟨468, true, (130433/1000000)⟩, ⟨457, false, (135623/500000)⟩, ⟨456, false, (201757/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 46, [33, 65], ⟨135, true, (175929/250000)⟩⟩, ⟨.polynomial 83, [10, 88, 82], ⟨24, true, (18549/50000)⟩⟩, ⟨.polynomial 49, [88, 42, 5], ⟨14, true, (24441/62500)⟩⟩, ⟨.polynomial 93, [90, 34, 8], ⟨48, true, (52623/125000)⟩⟩, ⟨.polynomial 84, [18, 82, 75], ⟨239, true, (339353/1000000)⟩⟩, ⟨.polynomial 54, [84, 83, 7], ⟨259, true, (83533/250000)⟩⟩, ⟨.polynomial 55, [42, 78, 27], ⟨349, true, (180953/500000)⟩⟩, ⟨.polynomial 56, [81, 79, 18], ⟨359, true, (163591/500000)⟩⟩]
def state49 : List Endpoint := [⟨359, true, (163591/500000)⟩, ⟨349, true, (180953/500000)⟩, ⟨259, true, (83533/250000)⟩, ⟨239, true, (339353/1000000)⟩, ⟨48, true, (52623/125000)⟩, ⟨14, true, (24441/62500)⟩, ⟨24, true, (18549/50000)⟩, ⟨135, true, (175929/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [81, 20, 71], ⟨138, true, (366559/1000000)⟩⟩, ⟨.polynomial 58, [82, 80, 25], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 59, [47, 15, 74], ⟨148, true, (77997/200000)⟩⟩, ⟨.polynomial 60, [78, 16, 73], ⟨478, true, (316433/1000000)⟩⟩, ⟨.polynomial 61, [30, 29, 76], ⟨158, true, (7171/15625)⟩⟩, ⟨.polynomial 62, [46, 30, 75], ⟨578, true, (62447/200000)⟩⟩, ⟨.polynomial 86, [96, 14, 9, 37, 66], ⟨234, true, (128099/1000000)⟩⟩, ⟨.polynomial 9, [92, 6, 90, 14, 66], ⟨358, true, (63159/500000)⟩⟩]
def state50 : List Endpoint := [⟨358, true, (63159/500000)⟩, ⟨234, true, (128099/1000000)⟩, ⟨578, true, (62447/200000)⟩, ⟨158, true, (7171/15625)⟩, ⟨478, true, (316433/1000000)⟩, ⟨148, true, (77997/200000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨138, true, (366559/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [44, 0, 100, 90, 75], ⟨568, true, (115411/1000000)⟩⟩, ⟨.polynomial 12, [93, 83, 7, 87, 67], ⟨149, true, (116061/1000000)⟩⟩, ⟨.polynomial 66, [78, 25, 105, 98, 46], ⟨246, false, (311981/1000000)⟩⟩, ⟨.polynomial 67, [105, 54, 104, 22, 25], ⟨17, true, (130207/1000000)⟩⟩, ⟨.polynomial 68, [106, 6, 105, 8, 26], ⟨78, true, (107773/500000)⟩⟩, ⟨.polynomial 69, [107, 23, 106, 31, 27], ⟨79, true, (15337/125000)⟩⟩, ⟨.polynomial 87, [48, 108, 87, 20, 61, 109, 80], ⟨267, true, (47763/500000)⟩⟩, ⟨.polynomial 88, [39, 21, 101, 20, 65, 109, 80], ⟨127, true, (107267/1000000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (107267/1000000)⟩, ⟨267, true, (47763/500000)⟩, ⟨79, true, (15337/125000)⟩, ⟨78, true, (107773/500000)⟩, ⟨17, true, (130207/1000000)⟩, ⟨246, false, (311981/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨568, true, (115411/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 70, [48, 110, 89, 54, 97, 111, 82], ⟨367, true, (105221/1000000)⟩⟩, ⟨.polynomial 89, [90, 102, 92, 24, 28, 99, 40], ⟨146, true, (33371/200000)⟩⟩, ⟨.polynomial 94, [55, 39, 95, 60, 22, 100, 82], ⟨346, true, (118109/1000000)⟩⟩, ⟨.polynomial 23, [28, 92, 101, 7, 55, 100, 47], ⟨157, true, (3311/15625)⟩⟩, ⟨.polynomial 72, [29, 92, 102, 55, 56, 19, 75], ⟨36, true, (51599/200000)⟩⟩, ⟨.polynomial 24, [58, 92, 114, 18, 115, 16, 84], ⟨457, true, (36449/250000)⟩⟩, ⟨.polynomial 73, [58, 93, 113, 17, 115, 94, 85], ⟨567, true, (10397/100000)⟩⟩, ⟨.polynomial 26, [13, 8, 73, 98, 31, 96, 84], ⟨679, true, (48611/500000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (48611/500000)⟩, ⟨567, true, (10397/100000)⟩, ⟨457, true, (36449/250000)⟩, ⟨36, true, (51599/200000)⟩, ⟨157, true, (3311/15625)⟩, ⟨346, true, (118109/1000000)⟩, ⟨146, true, (33371/200000)⟩, ⟨367, true, (105221/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨679, true, (48611/500000)⟩, ⟨567, true, (10397/100000)⟩, ⟨457, true, (36449/250000)⟩, ⟨36, true, (51599/200000)⟩, ⟨157, true, (3311/15625)⟩, ⟨346, true, (118109/1000000)⟩, ⟨146, true, (33371/200000)⟩, ⟨367, true, (105221/1000000)⟩, ⟨127, true, (107267/1000000)⟩, ⟨267, true, (47763/500000)⟩, ⟨79, true, (15337/125000)⟩, ⟨78, true, (107773/500000)⟩, ⟨17, true, (130207/1000000)⟩, ⟨246, false, (311981/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨568, true, (115411/1000000)⟩, ⟨358, true, (63159/500000)⟩, ⟨234, true, (128099/1000000)⟩, ⟨478, true, (316433/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨138, true, (366559/1000000)⟩, ⟨359, true, (163591/500000)⟩, ⟨349, true, (180953/500000)⟩, ⟨259, true, (83533/250000)⟩, ⟨239, true, (339353/1000000)⟩, ⟨24, true, (18549/50000)⟩, ⟨135, true, (175929/250000)⟩, ⟨249, true, (87129/125000)⟩, ⟨579, true, (37033/250000)⟩, ⟨147, true, (168239/1000000)⟩, ⟨247, false, (570001/1000000)⟩, ⟨468, true, (130433/1000000)⟩, ⟨457, false, (135623/500000)⟩, ⟨56, false, (118683/250000)⟩, ⟨26, true, (9249/50000)⟩, ⟨479, true, (3277/15625)⟩, ⟨378, true, (180559/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨45, true, (331537/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 44, 48, 61, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 90, [38, 56, 79, 31, 80, 15, 32], ⟨68, true, (98981/500000)⟩⟩, ⟨.polynomial 74, [15, 37, 20, 19, 23, 58, 46], ⟨789, true, (171003/1000000)⟩⟩, ⟨.polynomial 95, [5, 83, 7], ⟨34, true, (29319/62500)⟩⟩, ⟨.polynomial 30, [83, 82, 5], ⟨45, true, (82949/250000)⟩⟩, ⟨.polynomial 32, [84, 14, 39], ⟨49, true, (26589/62500)⟩⟩, ⟨.polynomial 33, [84, 82, 6], ⟨56, true, (28997/100000)⟩⟩, ⟨.polynomial 77, [18, 83, 65], ⟨16, true, (316207/1000000)⟩⟩, ⟨.polynomial 78, [19, 18, 64], ⟨18, true, (438753/1000000)⟩⟩]
def state53 : List Endpoint := [⟨18, true, (438753/1000000)⟩, ⟨16, true, (316207/1000000)⟩, ⟨56, true, (28997/100000)⟩, ⟨49, true, (26589/62500)⟩, ⟨45, true, (82949/250000)⟩, ⟨34, true, (29319/62500)⟩, ⟨789, true, (171003/1000000)⟩, ⟨68, true, (98981/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 79, [55, 83, 14], ⟨126, false, (1927/3125)⟩⟩, ⟨.polynomial 91, [84, 18, 70], ⟨247, true, (140763/500000)⟩⟩, ⟨.polynomial 92, [18, 19, 69], ⟨126, true, (295793/1000000)⟩⟩, ⟨.polynomial 36, [79, 18, 12], ⟨357, true, (302191/1000000)⟩⟩, ⟨.polynomial 38, [79, 19, 71], ⟨136, true, (291221/1000000)⟩⟩, ⟨.polynomial 80, [14, 28, 69], ⟨578, true, (312381/1000000)⟩⟩, ⟨.polynomial 40, [7, 47], ⟨15, true, (42367/250000)⟩⟩, ⟨.polynomial 82, [33, 45], ⟨248, true, (140121/1000000)⟩⟩]
def state54 : List Endpoint := [⟨248, true, (140121/1000000)⟩, ⟨15, true, (42367/250000)⟩, ⟨578, true, (312381/1000000)⟩, ⟨136, true, (291221/1000000)⟩, ⟨357, true, (302191/1000000)⟩, ⟨126, true, (295793/1000000)⟩, ⟨247, true, (140763/500000)⟩, ⟨126, false, (1927/3125)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 41, [1], ⟨13, true, (42367/250000)⟩⟩, ⟨.polynomial 43, [43], ⟨345, false, (74071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [73, 93, 99, 52, 13, 45], ⟨469, true, (151287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [72, 87, 13, 22, 72], ⟨36, false, (19741/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [73, 88, 14, 23, 3, 64], ⟨136, false, (475543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [74, 89, 15, 24, 6, 47], ⟨156, true, (250791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [75, 90, 16, 25, 100, 38], ⟨568, true, (57713/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [73, 9, 34, 102, 76, 39], ⟨357, false, (277273/500000)⟩⟩]
def state55 : List Endpoint := [⟨357, false, (277273/500000)⟩, ⟨568, true, (57713/500000)⟩, ⟨156, true, (250791/1000000)⟩, ⟨136, false, (475543/1000000)⟩, ⟨36, false, (19741/40000)⟩, ⟨469, true, (151287/1000000)⟩, ⟨345, false, (74071/250000)⟩, ⟨13, true, (42367/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [72, 22, 34, 35, 107, 100, 48], ⟨237, true, (76791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 31, 14, 100, 101, 94, 45], ⟨368, true, (4881/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 55, 34, 16, 102, 95, 46], ⟨378, true, (36173/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [57, 88, 36, 102, 50, 89, 55], ⟨569, true, (141337/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 87, 37, 36, 55, 42, 9], ⟨479, true, (209809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [74, 35, 16, 34, 112, 54, 111], ⟨26, true, (2317/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [74, 8, 17, 98, 83, 15], ⟨56, false, (118573/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [75, 9, 18, 99, 13, 71], ⟨456, false, (4031/20000)⟩⟩]
def state56 : List Endpoint := [⟨456, false, (4031/20000)⟩, ⟨56, false, (118573/250000)⟩, ⟨26, true, (2317/12500)⟩, ⟨479, true, (209809/1000000)⟩, ⟨569, true, (141337/1000000)⟩, ⟨378, true, (36173/200000)⟩, ⟨368, true, (4881/40000)⟩, ⟨237, true, (76791/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [76, 36, 99, 20, 14, 72], ⟨457, false, (16949/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 34, 40, 101, 102, 96, 51], ⟨468, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [13, 93, 41, 101, 51, 81, 47], ⟨247, false, (569631/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 94, 42, 102, 105, 41], ⟨147, true, (168353/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 95, 43, 103, 57, 96, 8], ⟨579, true, (148251/1000000)⟩⟩, ⟨.polynomial 44, [114, 44], ⟨35, true, (705071/1000000)⟩⟩, ⟨.polynomial 45, [99, 38], ⟨249, true, (43567/62500)⟩⟩, ⟨.polynomial 46, [40, 98], ⟨135, true, (35191/50000)⟩⟩]
def state57 : List Endpoint := [⟨135, true, (35191/50000)⟩, ⟨249, true, (43567/62500)⟩, ⟨35, true, (705071/1000000)⟩, ⟨579, true, (148251/1000000)⟩, ⟨147, true, (168353/1000000)⟩, ⟨247, false, (569631/1000000)⟩, ⟨468, true, (13047/100000)⟩, ⟨457, false, (16949/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨135, true, (35191/50000)⟩, ⟨249, true, (43567/62500)⟩, ⟨35, true, (705071/1000000)⟩, ⟨579, true, (148251/1000000)⟩, ⟨147, true, (168353/1000000)⟩, ⟨247, false, (569631/1000000)⟩, ⟨468, true, (13047/100000)⟩, ⟨457, false, (16949/62500)⟩, ⟨456, false, (4031/20000)⟩, ⟨56, false, (118573/250000)⟩, ⟨26, true, (2317/12500)⟩, ⟨479, true, (209809/1000000)⟩, ⟨569, true, (141337/1000000)⟩, ⟨378, true, (36173/200000)⟩, ⟨368, true, (4881/40000)⟩, ⟨237, true, (76791/500000)⟩, ⟨357, false, (277273/500000)⟩, ⟨568, true, (57713/500000)⟩, ⟨156, true, (250791/1000000)⟩, ⟨36, false, (19741/40000)⟩, ⟨469, true, (151287/1000000)⟩, ⟨248, true, (140121/1000000)⟩, ⟨136, true, (291221/1000000)⟩, ⟨126, true, (295793/1000000)⟩, ⟨18, true, (438753/1000000)⟩, ⟨56, true, (28997/100000)⟩, ⟨45, true, (82949/250000)⟩, ⟨34, true, (29319/62500)⟩, ⟨68, true, (98981/500000)⟩, ⟨567, true, (10397/100000)⟩, ⟨36, true, (51599/200000)⟩, ⟨157, true, (3311/15625)⟩, ⟨346, true, (118109/1000000)⟩, ⟨146, true, (33371/200000)⟩, ⟨127, true, (107267/1000000)⟩, ⟨17, true, (130207/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (491092955341/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 27, 29, 32, 34, 36, 37, 39, 41, 43, 44, 45, 46, 48, 52, 54, 59, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 83, [10, 81, 75], ⟨24, true, (2321/6250)⟩⟩, ⟨.polynomial 49, [81, 36, 5], ⟨14, true, (9789/25000)⟩⟩, ⟨.polynomial 93, [83, 30, 8], ⟨48, true, (52679/125000)⟩⟩, ⟨.polynomial 84, [18, 75, 68], ⟨239, true, (169791/500000)⟩⟩, ⟨.polynomial 54, [77, 76, 7], ⟨259, true, (334251/1000000)⟩⟩, ⟨.polynomial 55, [37, 71, 25], ⟨349, true, (90599/250000)⟩⟩, ⟨.polynomial 56, [74, 72, 18], ⟨359, true, (327337/1000000)⟩⟩, ⟨.polynomial 57, [74, 20, 64], ⟨138, true, (73373/200000)⟩⟩]
def state58 : List Endpoint := [⟨138, true, (73373/200000)⟩, ⟨359, true, (327337/1000000)⟩, ⟨349, true, (90599/250000)⟩, ⟨259, true, (334251/1000000)⟩, ⟨239, true, (169791/500000)⟩, ⟨48, true, (52679/125000)⟩, ⟨14, true, (9789/25000)⟩, ⟨24, true, (2321/6250)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 59, [41, 14, 66], ⟨148, true, (15613/40000)⟩⟩, ⟨.polynomial 60, [70, 15, 65], ⟨478, true, (31647/100000)⟩⟩, ⟨.polynomial 61, [28, 27, 68], ⟨158, true, (459217/1000000)⟩⟩, ⟨.polynomial 62, [40, 28, 67], ⟨578, true, (78099/250000)⟩⟩, ⟨.polynomial 86, [88, 13, 8, 33, 58], ⟨234, true, (128249/1000000)⟩⟩, ⟨.polynomial 9, [84, 5, 82, 13, 58], ⟨358, true, (126373/1000000)⟩⟩, ⟨.polynomial 64, [39, 0, 92, 82, 67], ⟨568, true, (28861/250000)⟩⟩, ⟨.polynomial 66, [69, 23, 96, 89, 40], ⟨246, false, (155759/500000)⟩⟩]
def state59 : List Endpoint := [⟨246, false, (155759/500000)⟩, ⟨568, true, (28861/250000)⟩, ⟨358, true, (126373/1000000)⟩, ⟨234, true, (128249/1000000)⟩, ⟨578, true, (78099/250000)⟩, ⟨158, true, (459217/1000000)⟩, ⟨478, true, (31647/100000)⟩, ⟨148, true, (15613/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [96, 47, 95, 20, 23], ⟨17, true, (26081/200000)⟩⟩, ⟨.polynomial 68, [97, 5, 96, 7, 24], ⟨78, true, (215663/1000000)⟩⟩, ⟨.polynomial 69, [98, 21, 97, 29, 25], ⟨79, true, (122793/1000000)⟩⟩, ⟨.polynomial 87, [42, 99, 78, 18, 53, 100, 71], ⟨267, true, (95647/1000000)⟩⟩, ⟨.polynomial 88, [58, 19, 92, 18, 59, 100, 71], ⟨127, true, (107377/1000000)⟩⟩, ⟨.polynomial 70, [43, 101, 80, 48, 88, 102, 73], ⟨367, true, (6587/62500)⟩⟩, ⟨.polynomial 89, [81, 93, 83, 22, 26, 90, 38], ⟨146, true, (8349/50000)⟩⟩, ⟨.polynomial 94, [49, 37, 86, 53, 20, 91, 73], ⟨346, true, (59141/500000)⟩⟩]
def state60 : List Endpoint := [⟨346, true, (59141/500000)⟩, ⟨146, true, (8349/50000)⟩, ⟨367, true, (6587/62500)⟩, ⟨127, true, (107377/1000000)⟩, ⟨267, true, (95647/1000000)⟩, ⟨79, true, (122793/1000000)⟩, ⟨78, true, (215663/1000000)⟩, ⟨17, true, (26081/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 23, [26, 83, 92, 7, 49, 91, 43], ⟨157, true, (212079/1000000)⟩⟩, ⟨.polynomial 72, [27, 83, 93, 49, 50, 17, 66], ⟨36, true, (258269/1000000)⟩⟩, ⟨.polynomial 24, [52, 83, 105, 17, 106, 15, 75], ⟨457, true, (9119/62500)⟩⟩, ⟨.polynomial 73, [52, 84, 104, 16, 106, 85, 76], ⟨567, true, (6501/62500)⟩⟩, ⟨.polynomial 26, [64, 8, 67, 89, 29, 87, 75], ⟨679, true, (97243/1000000)⟩⟩, ⟨.polynomial 90, [55, 85, 108, 35, 109, 14, 36], ⟨68, true, (4953/25000)⟩⟩, ⟨.polynomial 74, [66, 43, 67, 20, 24, 87, 75], ⟨789, true, (171109/1000000)⟩⟩, ⟨.polynomial 95, [5, 112, 7], ⟨34, true, (469551/1000000)⟩⟩]
def state61 : List Endpoint := [⟨34, true, (469551/1000000)⟩, ⟨789, true, (171109/1000000)⟩, ⟨68, true, (4953/25000)⟩, ⟨679, true, (97243/1000000)⟩, ⟨567, true, (6501/62500)⟩, ⟨457, true, (9119/62500)⟩, ⟨36, true, (258269/1000000)⟩, ⟨157, true, (212079/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨34, true, (469551/1000000)⟩, ⟨789, true, (171109/1000000)⟩, ⟨68, true, (4953/25000)⟩, ⟨679, true, (97243/1000000)⟩, ⟨567, true, (6501/62500)⟩, ⟨457, true, (9119/62500)⟩, ⟨36, true, (258269/1000000)⟩, ⟨157, true, (212079/1000000)⟩, ⟨346, true, (59141/500000)⟩, ⟨146, true, (8349/50000)⟩, ⟨367, true, (6587/62500)⟩, ⟨127, true, (107377/1000000)⟩, ⟨267, true, (95647/1000000)⟩, ⟨79, true, (122793/1000000)⟩, ⟨78, true, (215663/1000000)⟩, ⟨17, true, (26081/200000)⟩, ⟨246, false, (155759/500000)⟩, ⟨568, true, (28861/250000)⟩, ⟨358, true, (126373/1000000)⟩, ⟨234, true, (128249/1000000)⟩, ⟨478, true, (31647/100000)⟩, ⟨138, true, (73373/200000)⟩, ⟨359, true, (327337/1000000)⟩, ⟨259, true, (334251/1000000)⟩, ⟨239, true, (169791/500000)⟩, ⟨24, true, (2321/6250)⟩, ⟨135, true, (35191/50000)⟩, ⟨249, true, (43567/62500)⟩, ⟨579, true, (148251/1000000)⟩, ⟨147, true, (168353/1000000)⟩, ⟨247, false, (569631/1000000)⟩, ⟨56, false, (118573/250000)⟩, ⟨26, true, (2317/12500)⟩, ⟨479, true, (209809/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 27, 28, 31, 32, 33, 35, 36, 37, 41, 42, 43, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [75, 74, 5], ⟨45, true, (5186/15625)⟩⟩, ⟨.polynomial 32, [76, 14, 34], ⟨49, true, (212801/500000)⟩⟩, ⟨.polynomial 33, [76, 74, 6], ⟨56, true, (9063/31250)⟩⟩, ⟨.polynomial 77, [18, 75, 58], ⟨16, true, (63281/200000)⟩⟩, ⟨.polynomial 78, [19, 18, 57], ⟨18, true, (109767/250000)⟩⟩, ⟨.polynomial 79, [49, 75, 14], ⟨126, false, (123303/200000)⟩⟩, ⟨.polynomial 91, [76, 18, 63], ⟨247, true, (281647/1000000)⟩⟩, ⟨.polynomial 92, [18, 19, 62], ⟨126, true, (37003/125000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (37003/125000)⟩, ⟨247, true, (281647/1000000)⟩, ⟨126, false, (123303/200000)⟩, ⟨18, true, (109767/250000)⟩, ⟨16, true, (63281/200000)⟩, ⟨56, true, (9063/31250)⟩, ⟨49, true, (212801/500000)⟩, ⟨45, true, (5186/15625)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 36, [72, 18, 12], ⟨357, true, (37801/125000)⟩⟩, ⟨.polynomial 38, [72, 19, 64], ⟨136, true, (4553/15625)⟩⟩, ⟨.polynomial 80, [14, 27, 62], ⟨578, true, (15623/50000)⟩⟩, ⟨.polynomial 40, [7, 42], ⟨15, true, (16971/100000)⟩⟩, ⟨.polynomial 41, [0], ⟨13, true, (16971/100000)⟩⟩, ⟨.polynomial 43, [39], ⟨345, false, (14809/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 84, 90, 46, 12, 41], ⟨469, true, (37829/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 79, 12, 21, 65], ⟨36, false, (493479/1000000)⟩⟩]
def state63 : List Endpoint := [⟨36, false, (493479/1000000)⟩, ⟨469, true, (37829/250000)⟩, ⟨345, false, (14809/50000)⟩, ⟨13, true, (16971/100000)⟩, ⟨15, true, (16971/100000)⟩, ⟨578, true, (15623/50000)⟩, ⟨136, true, (4553/15625)⟩, ⟨357, true, (37801/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 80, 13, 22, 3, 58], ⟨136, false, (29717/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [67, 81, 14, 23, 5, 43], ⟨156, true, (31361/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [68, 82, 15, 24, 91, 36], ⟨568, true, (115451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 8, 33, 93, 69, 37], ⟨357, false, (554423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [65, 21, 33, 34, 98, 91, 44], ⟨237, true, (153671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 30, 13, 91, 92, 86, 42], ⟨368, true, (61029/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 51, 33, 15, 93, 87, 43], ⟨378, true, (90501/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [53, 80, 35, 93, 46, 81, 51], ⟨569, true, (141407/1000000)⟩⟩]
def state64 : List Endpoint := [⟨569, true, (141407/1000000)⟩, ⟨378, true, (90501/500000)⟩, ⟨368, true, (61029/500000)⟩, ⟨237, true, (153671/1000000)⟩, ⟨357, false, (554423/1000000)⟩, ⟨568, true, (115451/1000000)⟩, ⟨156, true, (31361/125000)⟩, ⟨136, false, (29717/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 79, 36, 35, 51, 58, 9], ⟨479, true, (41969/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [68, 34, 15, 33, 103, 50, 102], ⟨26, true, (185541/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [68, 8, 16, 90, 76, 14], ⟨56, false, (29631/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [69, 34, 90, 18, 13, 65], ⟨457, false, (67789/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 32, 38, 92, 93, 87, 48], ⟨468, true, (26097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [12, 84, 39, 92, 48, 73, 45], ⟨247, false, (113893/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 85, 40, 93, 96, 39], ⟨147, true, (168403/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 86, 41, 94, 53, 87, 7], ⟨579, true, (148303/1000000)⟩⟩]
def state65 : List Endpoint := [⟨579, true, (148303/1000000)⟩, ⟨147, true, (168403/1000000)⟩, ⟨247, false, (113893/200000)⟩, ⟨468, true, (26097/200000)⟩, ⟨457, false, (67789/250000)⟩, ⟨56, false, (29631/62500)⟩, ⟨26, true, (185541/1000000)⟩, ⟨479, true, (41969/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨579, true, (148303/1000000)⟩, ⟨147, true, (168403/1000000)⟩, ⟨247, false, (113893/200000)⟩, ⟨468, true, (26097/200000)⟩, ⟨457, false, (67789/250000)⟩, ⟨56, false, (29631/62500)⟩, ⟨26, true, (185541/1000000)⟩, ⟨479, true, (41969/200000)⟩, ⟨569, true, (141407/1000000)⟩, ⟨378, true, (90501/500000)⟩, ⟨368, true, (61029/500000)⟩, ⟨237, true, (153671/1000000)⟩, ⟨357, false, (554423/1000000)⟩, ⟨568, true, (115451/1000000)⟩, ⟨156, true, (31361/125000)⟩, ⟨36, false, (493479/1000000)⟩, ⟨469, true, (37829/250000)⟩, ⟨136, true, (4553/15625)⟩, ⟨126, true, (37003/125000)⟩, ⟨18, true, (109767/250000)⟩, ⟨56, true, (9063/31250)⟩, ⟨45, true, (5186/15625)⟩, ⟨34, true, (469551/1000000)⟩, ⟨68, true, (4953/25000)⟩, ⟨679, true, (97243/1000000)⟩, ⟨567, true, (6501/62500)⟩, ⟨36, true, (258269/1000000)⟩, ⟨157, true, (212079/1000000)⟩, ⟨346, true, (59141/500000)⟩, ⟨146, true, (8349/50000)⟩, ⟨367, true, (6587/62500)⟩, ⟨127, true, (107377/1000000)⟩, ⟨17, true, (26081/200000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 22, 24, 27, 29, 31, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 44, [71, 30], ⟨35, true, (352621/500000)⟩⟩, ⟨.polynomial 45, [57, 25], ⟨249, true, (697093/1000000)⟩⟩, ⟨.polynomial 46, [27, 56], ⟨135, true, (351933/500000)⟩⟩, ⟨.polynomial 83, [9, 78, 72], ⟨24, true, (371541/1000000)⟩⟩, ⟨.polynomial 49, [78, 36, 5], ⟨14, true, (6122/15625)⟩⟩, ⟨.polynomial 93, [80, 28, 8], ⟨48, true, (84321/200000)⟩⟩, ⟨.polynomial 84, [17, 73, 66], ⟨239, true, (339671/1000000)⟩⟩, ⟨.polynomial 54, [75, 74, 7], ⟨259, true, (334303/1000000)⟩⟩]
def state66 : List Endpoint := [⟨259, true, (334303/1000000)⟩, ⟨239, true, (339671/1000000)⟩, ⟨48, true, (84321/200000)⟩, ⟨14, true, (6122/15625)⟩, ⟨24, true, (371541/1000000)⟩, ⟨135, true, (351933/500000)⟩, ⟨249, true, (697093/1000000)⟩, ⟨35, true, (352621/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 55, [36, 69, 24], ⟨349, true, (181299/500000)⟩⟩, ⟨.polynomial 56, [72, 70, 17], ⟨359, true, (327407/1000000)⟩⟩, ⟨.polynomial 57, [72, 19, 62], ⟨138, true, (183501/500000)⟩⟩, ⟨.polynomial 59, [40, 14, 64], ⟨148, true, (78093/200000)⟩⟩, ⟨.polynomial 60, [68, 15, 63], ⟨478, true, (63297/200000)⟩⟩, ⟨.polynomial 61, [27, 26, 66], ⟨158, true, (459339/1000000)⟩⟩, ⟨.polynomial 62, [39, 27, 65], ⟨578, true, (312467/1000000)⟩⟩, ⟨.polynomial 9, [81, 4, 79, 12, 57], ⟨358, true, (126397/1000000)⟩⟩]
def state67 : List Endpoint := [⟨358, true, (126397/1000000)⟩, ⟨578, true, (312467/1000000)⟩, ⟨158, true, (459339/1000000)⟩, ⟨478, true, (63297/200000)⟩, ⟨148, true, (78093/200000)⟩, ⟨138, true, (183501/500000)⟩, ⟨359, true, (327407/1000000)⟩, ⟨349, true, (181299/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 64, [36, 0, 88, 79, 65], ⟨568, true, (115459/1000000)⟩⟩, ⟨.polynomial 67, [91, 44, 90, 18, 21], ⟨17, true, (2039/15625)⟩⟩, ⟨.polynomial 68, [92, 3, 91, 5, 22], ⟨78, true, (43143/200000)⟩⟩, ⟨.polynomial 69, [93, 19, 92, 26, 23], ⟨79, true, (30709/250000)⟩⟩, ⟨.polynomial 87, [38, 94, 74, 16, 51, 95, 68], ⟨267, true, (95711/1000000)⟩⟩, ⟨.polynomial 88, [56, 17, 88, 16, 57, 95, 68], ⟨127, true, (10743/100000)⟩⟩, ⟨.polynomial 70, [39, 96, 76, 44, 84, 97, 70], ⟨367, true, (26367/250000)⟩⟩, ⟨.polynomial 89, [77, 89, 79, 20, 24, 86, 35], ⟨146, true, (167033/1000000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (167033/1000000)⟩, ⟨367, true, (26367/250000)⟩, ⟨127, true, (10743/100000)⟩, ⟨267, true, (95711/1000000)⟩, ⟨79, true, (30709/250000)⟩, ⟨78, true, (43143/200000)⟩, ⟨17, true, (2039/15625)⟩, ⟨568, true, (115459/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 94, [45, 34, 82, 50, 18, 87, 70], ⟨346, true, (118357/1000000)⟩⟩, ⟨.polynomial 23, [24, 79, 88, 7, 45, 87, 40], ⟨157, true, (212157/1000000)⟩⟩, ⟨.polynomial 72, [25, 79, 89, 45, 46, 15, 64], ⟨36, true, (32299/125000)⟩⟩, ⟨.polynomial 24, [48, 79, 100, 15, 101, 13, 72], ⟨457, true, (2919/20000)⟩⟩, ⟨.polynomial 73, [48, 80, 99, 14, 101, 81, 73], ⟨567, true, (104037/1000000)⟩⟩, ⟨.polynomial 26, [62, 8, 65, 85, 27, 83, 72], ⟨679, true, (97253/1000000)⟩⟩, ⟨.polynomial 74, [63, 39, 64, 17, 21, 82, 72], ⟨789, true, (171153/1000000)⟩⟩, ⟨.polynomial 95, [4, 106, 6], ⟨34, true, (469749/1000000)⟩⟩]
def state69 : List Endpoint := [⟨34, true, (469749/1000000)⟩, ⟨789, true, (171153/1000000)⟩, ⟨679, true, (97253/1000000)⟩, ⟨567, true, (104037/1000000)⟩, ⟨457, true, (2919/20000)⟩, ⟨36, true, (32299/125000)⟩, ⟨157, true, (212157/1000000)⟩, ⟨346, true, (118357/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨34, true, (469749/1000000)⟩, ⟨789, true, (171153/1000000)⟩, ⟨679, true, (97253/1000000)⟩, ⟨567, true, (104037/1000000)⟩, ⟨457, true, (2919/20000)⟩, ⟨36, true, (32299/125000)⟩, ⟨157, true, (212157/1000000)⟩, ⟨346, true, (118357/1000000)⟩, ⟨146, true, (167033/1000000)⟩, ⟨367, true, (26367/250000)⟩, ⟨127, true, (10743/100000)⟩, ⟨267, true, (95711/1000000)⟩, ⟨79, true, (30709/250000)⟩, ⟨78, true, (43143/200000)⟩, ⟨17, true, (2039/15625)⟩, ⟨568, true, (115459/1000000)⟩, ⟨358, true, (126397/1000000)⟩, ⟨478, true, (63297/200000)⟩, ⟨138, true, (183501/500000)⟩, ⟨359, true, (327407/1000000)⟩, ⟨259, true, (334303/1000000)⟩, ⟨239, true, (339671/1000000)⟩, ⟨24, true, (371541/1000000)⟩, ⟨135, true, (351933/500000)⟩, ⟨249, true, (697093/1000000)⟩, ⟨579, true, (148303/1000000)⟩, ⟨147, true, (168403/1000000)⟩, ⟨247, false, (113893/200000)⟩, ⟨56, false, (29631/62500)⟩, ⟨26, true, (185541/1000000)⟩, ⟨479, true, (41969/200000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 24, 25, 28, 29, 30, 32, 33, 34, 37, 38, 39, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 30, [71, 70, 4], ⟨45, true, (6639/20000)⟩⟩, ⟨.polynomial 32, [72, 13, 31], ⟨49, true, (425681/1000000)⟩⟩, ⟨.polynomial 33, [72, 70, 5], ⟨56, true, (290037/1000000)⟩⟩, ⟨.polynomial 77, [17, 71, 55], ⟨16, true, (19781/62500)⟩⟩, ⟨.polynomial 78, [18, 17, 54], ⟨18, true, (439211/1000000)⟩⟩, ⟨.polynomial 79, [46, 71, 13], ⟨126, false, (308231/500000)⟩⟩, ⟨.polynomial 91, [72, 17, 60], ⟨247, true, (281711/1000000)⟩⟩, ⟨.polynomial 92, [17, 18, 59], ⟨126, true, (296141/1000000)⟩⟩]
def state70 : List Endpoint := [⟨126, true, (296141/1000000)⟩, ⟨247, true, (281711/1000000)⟩, ⟨126, false, (308231/500000)⟩, ⟨18, true, (439211/1000000)⟩, ⟨16, true, (19781/62500)⟩, ⟨56, true, (290037/1000000)⟩, ⟨49, true, (425681/1000000)⟩, ⟨45, true, (6639/20000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 36, [69, 17, 11], ⟨357, true, (60501/200000)⟩⟩, ⟨.polynomial 38, [69, 18, 61], ⟨136, true, (72867/250000)⟩⟩, ⟨.polynomial 80, [13, 25, 59], ⟨578, true, (19531/62500)⟩⟩, ⟨.polynomial 40, [7, 39], ⟨15, true, (8491/50000)⟩⟩, ⟨.polynomial 41, [0], ⟨13, true, (8491/50000)⟩⟩, ⟨.polynomial 43, [36], ⟨345, false, (148067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 80, 86, 43, 12, 38], ⟨469, true, (15133/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [62, 76, 12, 20, 62], ⟨36, false, (246729/500000)⟩⟩]
def state71 : List Endpoint := [⟨36, false, (246729/500000)⟩, ⟨469, true, (15133/100000)⟩, ⟨345, false, (148067/500000)⟩, ⟨13, true, (8491/50000)⟩, ⟨15, true, (8491/50000)⟩, ⟨578, true, (19531/62500)⟩, ⟨136, true, (72867/250000)⟩, ⟨357, true, (60501/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [63, 77, 13, 21, 3, 55], ⟨136, false, (475439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [64, 78, 14, 22, 5, 40], ⟨156, true, (62733/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [65, 79, 15, 23, 87, 34], ⟨568, true, (57731/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [63, 8, 32, 89, 66, 35], ⟨357, false, (8662/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 21, 32, 33, 94, 87, 41], ⟨237, true, (38427/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 47, 31, 14, 88, 83, 39], ⟨378, true, (90533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [49, 76, 33, 88, 42, 77, 47], ⟨569, true, (141439/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 75, 34, 33, 47, 54, 8], ⟨479, true, (104931/500000)⟩⟩]
def state72 : List Endpoint := [⟨479, true, (104931/500000)⟩, ⟨569, true, (141439/1000000)⟩, ⟨378, true, (90533/500000)⟩, ⟨237, true, (38427/250000)⟩, ⟨357, false, (8662/15625)⟩, ⟨568, true, (57731/500000)⟩, ⟨156, true, (62733/250000)⟩, ⟨136, false, (475439/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 32, 14, 31, 98, 46, 97], ⟨26, true, (297/1600)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [64, 7, 15, 86, 72, 13], ⟨56, false, (59251/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [65, 32, 86, 17, 12, 61], ⟨457, false, (33893/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [7, 30, 36, 88, 89, 83, 44], ⟨468, true, (130491/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 80, 37, 88, 91, 36], ⟨147, true, (6737/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 81, 38, 89, 48, 82, 6], ⟨579, true, (148327/1000000)⟩⟩, ⟨.polynomial 44, [98, 39], ⟨35, true, (352659/500000)⟩⟩, ⟨.polynomial 45, [85, 33], ⟨249, true, (697103/1000000)⟩⟩]
def state73 : List Endpoint := [⟨249, true, (697103/1000000)⟩, ⟨35, true, (352659/500000)⟩, ⟨579, true, (148327/1000000)⟩, ⟨147, true, (6737/40000)⟩, ⟨468, true, (130491/1000000)⟩, ⟨457, false, (33893/125000)⟩, ⟨56, false, (59251/125000)⟩, ⟨26, true, (297/1600)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨249, true, (697103/1000000)⟩, ⟨35, true, (352659/500000)⟩, ⟨579, true, (148327/1000000)⟩, ⟨147, true, (6737/40000)⟩, ⟨468, true, (130491/1000000)⟩, ⟨457, false, (33893/125000)⟩, ⟨56, false, (59251/125000)⟩, ⟨26, true, (297/1600)⟩, ⟨479, true, (104931/500000)⟩, ⟨378, true, (90533/500000)⟩, ⟨237, true, (38427/250000)⟩, ⟨357, false, (8662/15625)⟩, ⟨568, true, (57731/500000)⟩, ⟨156, true, (62733/250000)⟩, ⟨36, false, (246729/500000)⟩, ⟨469, true, (15133/100000)⟩, ⟨136, true, (72867/250000)⟩, ⟨126, true, (296141/1000000)⟩, ⟨18, true, (439211/1000000)⟩, ⟨56, true, (290037/1000000)⟩, ⟨45, true, (6639/20000)⟩, ⟨34, true, (469749/1000000)⟩, ⟨567, true, (104037/1000000)⟩, ⟨157, true, (212157/1000000)⟩, ⟨346, true, (118357/1000000)⟩, ⟨146, true, (167033/1000000)⟩, ⟨127, true, (10743/100000)⟩, ⟨17, true, (2039/15625)⟩, ⟨149, true, (116061/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 22, 24, 27, 29, 31, 32, 35, 38, 39, 40, 42, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 46, [22, 48], ⟨135, true, (703887/1000000)⟩⟩, ⟨.polynomial 83, [8, 68, 62], ⟨24, true, (2973/8000)⟩⟩, ⟨.polynomial 49, [68, 29, 5], ⟨14, true, (391921/1000000)⟩⟩, ⟨.polynomial 84, [13, 63, 56], ⟨239, true, (84927/250000)⟩⟩, ⟨.polynomial 55, [28, 58, 19], ⟨349, true, (362687/1000000)⟩⟩, ⟨.polynomial 57, [60, 14, 51], ⟨138, true, (183533/500000)⟩⟩, ⟨.polynomial 59, [31, 10, 53], ⟨148, true, (97631/250000)⟩⟩, ⟨.polynomial 60, [57, 11, 52], ⟨478, true, (316491/1000000)⟩⟩]
def state74 : List Endpoint := [⟨478, true, (316491/1000000)⟩, ⟨148, true, (97631/250000)⟩, ⟨138, true, (183533/500000)⟩, ⟨349, true, (362687/1000000)⟩, ⟨239, true, (84927/250000)⟩, ⟨14, true, (391921/1000000)⟩, ⟨24, true, (2973/8000)⟩, ⟨135, true, (703887/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 61, [21, 20, 55], ⟨158, true, (229697/500000)⟩⟩, ⟨.polynomial 62, [31, 21, 54], ⟨578, true, (312499/1000000)⟩⟩, ⟨.polynomial 9, [69, 4, 67, 9, 47], ⟨358, true, (15801/125000)⟩⟩, ⟨.polynomial 64, [30, 0, 75, 67, 55], ⟨568, true, (23093/200000)⟩⟩, ⟨.polynomial 67, [78, 35, 77, 15, 17], ⟨17, true, (16317/125000)⟩⟩, ⟨.polynomial 68, [79, 3, 78, 5, 18], ⟨78, true, (107869/500000)⟩⟩, ⟨.polynomial 69, [80, 16, 79, 22, 19], ⟨79, true, (24571/200000)⟩⟩, ⟨.polynomial 87, [32, 81, 63, 13, 41, 82, 58], ⟨267, true, (47871/500000)⟩⟩]
def state75 : List Endpoint := [⟨267, true, (47871/500000)⟩, ⟨79, true, (24571/200000)⟩, ⟨78, true, (107869/500000)⟩, ⟨17, true, (16317/125000)⟩, ⟨568, true, (23093/200000)⟩, ⟨358, true, (15801/125000)⟩, ⟨578, true, (312499/1000000)⟩, ⟨158, true, (229697/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 88, [46, 14, 76, 13, 47, 82, 58], ⟨127, true, (53727/500000)⟩⟩, ⟨.polynomial 70, [33, 83, 65, 38, 72, 84, 60], ⟨367, true, (52751/500000)⟩⟩, ⟨.polynomial 89, [66, 77, 68, 17, 21, 74, 29], ⟨146, true, (167057/1000000)⟩⟩, ⟨.polynomial 23, [20, 67, 75, 6, 38, 74, 33], ⟨157, true, (6631/31250)⟩⟩, ⟨.polynomial 72, [21, 67, 76, 38, 39, 14, 53], ⟨36, true, (258449/1000000)⟩⟩, ⟨.polynomial 24, [41, 67, 86, 14, 87, 12, 61], ⟨457, true, (14597/100000)⟩⟩, ⟨.polynomial 73, [41, 68, 85, 13, 87, 69, 62], ⟨567, true, (52023/500000)⟩⟩, ⟨.polynomial 26, [51, 7, 54, 73, 23, 71, 61], ⟨679, true, (97259/1000000)⟩⟩]
def state76 : List Endpoint := [⟨679, true, (97259/1000000)⟩, ⟨567, true, (52023/500000)⟩, ⟨457, true, (14597/100000)⟩, ⟨36, true, (258449/1000000)⟩, ⟨157, true, (6631/31250)⟩, ⟨146, true, (167057/1000000)⟩, ⟨367, true, (52751/500000)⟩, ⟨127, true, (53727/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨679, true, (97259/1000000)⟩, ⟨567, true, (52023/500000)⟩, ⟨457, true, (14597/100000)⟩, ⟨36, true, (258449/1000000)⟩, ⟨157, true, (6631/31250)⟩, ⟨146, true, (167057/1000000)⟩, ⟨367, true, (52751/500000)⟩, ⟨127, true, (53727/500000)⟩, ⟨267, true, (47871/500000)⟩, ⟨79, true, (24571/200000)⟩, ⟨78, true, (107869/500000)⟩, ⟨17, true, (16317/125000)⟩, ⟨568, true, (23093/200000)⟩, ⟨358, true, (15801/125000)⟩, ⟨478, true, (316491/1000000)⟩, ⟨138, true, (183533/500000)⟩, ⟨349, true, (362687/1000000)⟩, ⟨239, true, (84927/250000)⟩, ⟨135, true, (703887/1000000)⟩, ⟨147, true, (6737/40000)⟩, ⟨56, false, (59251/125000)⟩, ⟨378, true, (90533/500000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 23, 27, 30, 33, 52, 53, 56, 58, 59, 60, 61, 62, 63, 65, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 74, [22, 21, 23, 14, 16, 34, 28], ⟨789, true, (171173/1000000)⟩⟩, ⟨.polynomial 30, [53, 52, 3], ⟨45, true, (33197/100000)⟩⟩, ⟨.polynomial 33, [53, 51, 3], ⟨56, true, (145023/500000)⟩⟩, ⟨.polynomial 77, [14, 52, 38], ⟨16, true, (39567/125000)⟩⟩, ⟨.polynomial 91, [51, 12, 41], ⟨247, true, (140871/500000)⟩⟩, ⟨.polynomial 36, [47, 11, 6], ⟨357, true, (75637/250000)⟩⟩, ⟨.polynomial 80, [7, 18, 39], ⟨578, true, (312511/1000000)⟩⟩, ⟨.polynomial 40, [3, 27], ⟨15, true, (42467/250000)⟩⟩]
def state77 : List Endpoint := [⟨15, true, (42467/250000)⟩, ⟨578, true, (312511/1000000)⟩, ⟨357, true, (75637/250000)⟩, ⟨247, true, (140871/500000)⟩, ⟨16, true, (39567/125000)⟩, ⟨56, true, (145023/500000)⟩, ⟨45, true, (33197/100000)⟩, ⟨789, true, (171173/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 41, [0], ⟨13, true, (42467/250000)⟩⟩, ⟨.polynomial 43, [27], ⟨345, false, (296113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [42, 52, 7, 13, 1, 37], ⟨136, false, (19017/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [43, 53, 8, 14, 61, 24], ⟨568, true, (57733/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [43, 5, 22, 63, 44, 25], ⟨357, false, (69293/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [43, 12, 22, 23, 67, 61, 30], ⟨237, true, (38431/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [43, 33, 21, 9, 62, 57, 29], ⟨378, true, (22637/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [42, 19, 56, 9, 5, 39], ⟨457, false, (271139/1000000)⟩⟩]
def state78 : List Endpoint := [⟨457, false, (271139/1000000)⟩, ⟨378, true, (22637/125000)⟩, ⟨237, true, (38431/250000)⟩, ⟨357, false, (69293/125000)⟩, ⟨568, true, (57733/500000)⟩, ⟨136, false, (19017/40000)⟩, ⟨345, false, (296113/1000000)⟩, ⟨13, true, (42467/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨457, false, (271139/1000000)⟩, ⟨378, true, (22637/125000)⟩, ⟨237, true, (38431/250000)⟩, ⟨357, false, (69293/125000)⟩, ⟨568, true, (57733/500000)⟩, ⟨136, false, (19017/40000)⟩, ⟨345, false, (296113/1000000)⟩, ⟨56, true, (145023/500000)⟩, ⟨45, true, (33197/100000)⟩, ⟨679, true, (97259/1000000)⟩, ⟨567, true, (52023/500000)⟩, ⟨157, true, (6631/31250)⟩, ⟨146, true, (167057/1000000)⟩, ⟨367, true, (52751/500000)⟩, ⟨478, true, (316491/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 13, 14, 16, 17, 20, 21, 22, 30, 40, 41, 42, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 10, 13, 29, 30, 25, 14], ⟨468, true, (65247/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 23, 14, 29, 32, 13], ⟨147, true, (33687/200000)⟩⟩, ⟨.polynomial 44, [36, 15], ⟨35, true, (88169/125000)⟩⟩, ⟨.polynomial 45, [27, 12], ⟨249, true, (697109/1000000)⟩⟩, ⟨.polynomial 46, [14, 26], ⟨135, true, (87987/125000)⟩⟩, ⟨.polynomial 84, [7, 38, 32], ⟨239, true, (84931/250000)⟩⟩, ⟨.polynomial 57, [34, 7, 27], ⟨138, true, (45887/125000)⟩⟩, ⟨.polynomial 60, [31, 6, 27], ⟨478, true, (158247/500000)⟩⟩]
def state79 : List Endpoint := [⟨478, true, (158247/500000)⟩, ⟨138, true, (45887/125000)⟩, ⟨239, true, (84931/250000)⟩, ⟨135, true, (87987/125000)⟩, ⟨249, true, (697109/1000000)⟩, ⟨35, true, (88169/125000)⟩, ⟨147, true, (33687/200000)⟩, ⟨468, true, (65247/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 62, [18, 12, 28], ⟨578, true, (4883/15625)⟩⟩, ⟨.polynomial 9, [41, 2, 39, 4, 27], ⟨358, true, (126413/1000000)⟩⟩, ⟨.polynomial 96, [16, 26, 40, 36, 41], ⟨458, false, (76183/250000)⟩⟩, ⟨.polynomial 64, [18, 1, 46, 40, 30], ⟨568, true, (28867/250000)⟩⟩, ⟨.polynomial 97, [29, 27, 44, 35, 7], ⟨459, false, (19439/62500)⟩⟩, ⟨.polynomial 67, [50, 24, 49, 11, 13], ⟨17, true, (65277/500000)⟩⟩, ⟨.polynomial 68, [51, 5, 50, 6, 14], ⟨78, true, (215747/1000000)⟩⟩, ⟨.polynomial 90, [23, 35, 51, 14, 52, 3, 15], ⟨68, true, (198229/1000000)⟩⟩]
def state80 : List Endpoint := [⟨68, true, (198229/1000000)⟩, ⟨78, true, (215747/1000000)⟩, ⟨17, true, (65277/500000)⟩, ⟨459, false, (19439/62500)⟩, ⟨568, true, (28867/250000)⟩, ⟨458, false, (76183/250000)⟩, ⟨358, true, (126413/1000000)⟩, ⟨578, true, (4883/15625)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨68, true, (198229/1000000)⟩, ⟨78, true, (215747/1000000)⟩, ⟨17, true, (65277/500000)⟩, ⟨459, false, (19439/62500)⟩, ⟨458, false, (76183/250000)⟩, ⟨239, true, (84931/250000)⟩, ⟨135, true, (87987/125000)⟩, ⟨249, true, (697109/1000000)⟩, ⟨35, true, (88169/125000)⟩, ⟨145, false, (153/500)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 10, 11, 12, 13, 31, 37, 39, 46, 47, 51, 54] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 78, [2, 1, 10], ⟨18, true, (439301/1000000)⟩⟩, ⟨.polynomial 43, [7], ⟨345, false, (37013/125000)⟩⟩]
def state81 : List Endpoint := [⟨345, false, (37013/125000)⟩, ⟨18, true, (439301/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-439301/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-84931/250000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-697109/1000000),[])]
def factor3 : Polynomial := [((-87987/125000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-87987/125000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-198229/1000000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-215747/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
def factor11 : Polynomial := [(1,[10]), ((-197067/250000),[])]
def factor12 : Polynomial := [(1,[13]), ((-97747/125000),[])]
def factor13 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-88169/125000),[])]
def factor14 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor15 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (439301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((439301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (84931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((84931/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (697109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((697109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (37013/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((37013/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (87987/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((87987/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (198229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((198229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (215747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((215747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (76183/250000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((76183/250000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (19439/62500)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((19439/62500):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := hb (⟨35, true, (88169/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((88169/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(218597/500000)), ((31/251),(536771/1000000)), ((286203/500000),(220/251)), ((278837/500000),(220/251)), ((569819/1000000),(220/251)), ((281403/500000),(220/251)), ((115879/250000),(156699/200000)), ((160867/500000),(10756/15625)), ((43301/200000),(134121/250000)), ((84813/250000),(43113/62500)), ((197067/250000),1), ((31/251),(443773/1000000)), ((31/251),(445173/1000000)), ((97747/125000),1)]

def box0 : Box := [((31/251),(218597/500000)), ((31/251),(536771/1000000)), ((559593/1000000),(220/251)), ((556227/1000000),(220/251)), ((569819/1000000),(220/251)), ((281403/500000),(220/251)), ((115879/250000),(156699/200000)), ((160867/500000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((78631/100000),1), ((31/251),(224817/500000)), ((31/251),(112361/250000)), ((781173/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(218597/500000)⟩, ⟨0,5,true,(281403/500000)⟩, ⟨1,1,false,(536771/1000000)⟩, ⟨2,12,false,(112361/250000)⟩, ⟨3,4,true,(70361/125000)⟩, ⟨4,4,true,(569819/1000000)⟩, ⟨5,3,true,(556227/1000000)⟩, ⟨6,7,true,(160867/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpppmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(218597/500000)), ((31/251),(536771/1000000)), ((286203/500000),(220/251)), ((556227/1000000),(220/251)), ((569819/1000000),(220/251)), ((281403/500000),(220/251)), ((115879/250000),(156699/200000)), ((160867/500000),(10756/15625)), ((43301/200000),(134121/250000)), ((84813/250000),(691077/1000000)), ((197067/250000),1), ((31/251),(443773/1000000)), ((31/251),(112361/250000)), ((97747/125000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(84813/250000)⟩, ⟨8,7,false,(10756/15625)⟩, ⟨9,9,false,(691077/1000000)⟩, ⟨10,2,true,(569819/1000000)⟩, ⟨11,10,true,(197067/250000)⟩, ⟨12,13,true,(97747/125000)⟩, ⟨13,2,true,(286203/500000)⟩, ⟨14,11,false,(443773/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨2,12,false,(44601/100000)⟩, ⟨15,3,true,(278837/500000)⟩, ⟨9,9,false,(43113/62500)⟩, ⟨2,12,false,(445173/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpppmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpppmm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-23994483821/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((10946202267/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2133591669/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1656701136799/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((371702622021/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((78763405253747/125500000000000))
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

def seeds : List Endpoint := [⟨158, false, (25900903257/31500500000)⟩, ⟨138, false, (78914640143669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨126, false, (10450227451/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (78763405253747/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (78951652753747/125500000000000)⟩, ⟨39, false, (51863891113/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨25, false, (86004631397963/125500000000000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (86326045941163/251000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (25900903257/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25900903257/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (78914640143669/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((78914640143669/125500000000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (10450227451/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((10450227451/15750250000))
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
    cap_seed hs (2,4,5) true (78763405253747/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((78763405253747/125500000000000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,9) true (25920869303/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25920869303/31500500000))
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
    cap_seed hs (0,4,5) true (78951652753747/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((78951652753747/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51863891113/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51863891113/63001000000))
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
    cap_seed hs (0,3,4) true (25900903257/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25900903257/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (86004631397963/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((86004631397963/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (84461187897963/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((84461187897963/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (86326045941163/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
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
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 73, 46], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [3, 47, 45], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [85, 76, 82, 81, 23], ⟨13, true, (53401/500000)⟩⟩, ⟨.polynomial 3, [74, 69, 73, 70, 13], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [86, 57, 84, 62, 11], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [66, 56, 64, 58, 11], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [89, 51, 85, 68, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [86, 51, 4, 53, 9], ⟨36, true, (232241/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (232241/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨13, true, (53401/500000)⟩, ⟨156, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 52, 57, 54, 10], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [59, 51, 57, 56, 12], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [6, 56, 83, 57, 29], ⟨156, true, (231863/1000000)⟩⟩, ⟨.polynomial 11, [91, 44, 77, 72, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [61, 40, 53, 50, 14], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [62, 37, 56, 47, 14], ⟨147, true, (143907/1000000)⟩⟩, ⟨.polynomial 14, [58, 42, 55, 3, 16], ⟨169, true, (6463/62500)⟩⟩, ⟨.polynomial 15, [88, 55, 79, 61, 14], ⟨569, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (102863/1000000)⟩, ⟨169, true, (6463/62500)⟩, ⟨147, true, (143907/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (231863/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 60, 70, 62, 14], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [6, 100, 61, 98, 63, 97, 19], ⟨26, true, (61639/500000)⟩⟩, ⟨.polynomial 18, [65, 83, 62, 90, 64, 86, 16], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [96, 65, 88, 69, 95, 66, 38], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 20, [89, 10, 45, 99, 87, 66, 22], ⟨68, true, (139193/1000000)⟩⟩, ⟨.polynomial 21, [7, 83, 15, 69, 80, 63, 28], ⟨378, true, (14379/125000)⟩⟩, ⟨.polynomial 22, [81, 7, 73, 2, 80, 48, 27], ⟨479, true, (160739/1000000)⟩⟩, ⟨.polynomial 23, [102, 49, 69, 91, 96, 66, 22], ⟨157, true, (196509/1000000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (196509/1000000)⟩, ⟨479, true, (160739/1000000)⟩, ⟨378, true, (14379/125000)⟩, ⟨68, true, (139193/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨236, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [102, 48, 96, 58, 99, 53, 35], ⟨457, true, (22279/200000)⟩⟩, ⟨.polynomial 25, [104, 48, 15, 90, 18, 52, 37], ⟨367, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [13, 78, 14, 58, 84, 52, 33], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 27, [77, 53, 65, 1, 74, 59, 30], ⟨567, true, (100259/1000000)⟩⟩, ⟨.polynomial 28, [47, 20, 74], ⟨56, false, (275627/500000)⟩⟩, ⟨.polynomial 29, [48, 10, 101], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 30, [105, 102, 5], ⟨45, true, (59479/200000)⟩⟩, ⟨.polynomial 31, [107, 10, 62], ⟨48, true, (325193/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (325193/1000000)⟩, ⟨45, true, (59479/200000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (275627/500000)⟩, ⟨567, true, (100259/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47967/500000)⟩, ⟨457, true, (22279/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [107, 95, 9], ⟨49, true, (346739/1000000)⟩⟩, ⟨.polynomial 33, [105, 98, 5], ⟨56, true, (286259/1000000)⟩⟩, ⟨.polynomial 34, [17, 91, 80], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 35, [26, 9, 67], ⟨347, true, (75471/250000)⟩⟩, ⟨.polynomial 36, [82, 10, 8], ⟨357, true, (289193/1000000)⟩⟩, ⟨.polynomial 37, [83, 77, 21], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [81, 12, 64], ⟨136, true, (140967/500000)⟩⟩, ⟨.polynomial 39, [82, 17, 63], ⟨138, true, (37629/125000)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (37629/125000)⟩, ⟨136, true, (140967/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨357, true, (289193/1000000)⟩, ⟨347, true, (75471/250000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286259/1000000)⟩, ⟨49, true, (346739/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨138, true, (37629/125000)⟩, ⟨136, true, (140967/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨357, true, (289193/1000000)⟩, ⟨347, true, (75471/250000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286259/1000000)⟩, ⟨49, true, (346739/1000000)⟩, ⟨48, true, (325193/1000000)⟩, ⟨45, true, (59479/200000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (275627/500000)⟩, ⟨567, true, (100259/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47967/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (160739/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨147, true, (143907/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (232241/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨138, false, (78914640143669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (78763405253747/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (78951652753747/125500000000000)⟩, ⟨39, false, (51863891113/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 34, 35, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 70, 72, 75, 76, 77, 78, 79, 80, 81, 83, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 115, 116, 119, 120, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83, 11], ⟨15, true, (64329/500000)⟩⟩, ⟨.polynomial 41, [0], ⟨13, true, (64329/500000)⟩⟩, ⟨.polynomial 42, [69], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 43, [68], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [52, 80, 91, 23, 93, 39], ⟨126, false, (310701/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [53, 81, 92, 24, 33, 39], ⟨269, false, (619987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [54, 82, 93, 25, 13, 80], ⟨469, true, (143817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [53, 71, 13, 33, 53], ⟨36, false, (124309/250000)⟩⟩]
def state5 : List Endpoint := [⟨36, false, (124309/250000)⟩, ⟨469, true, (143817/1000000)⟩, ⟨269, false, (619987/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (64329/500000)⟩, ⟨15, true, (64329/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [54, 72, 14, 34, 53, 48], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [55, 73, 15, 35, 7, 40], ⟨136, false, (7556/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [56, 74, 16, 36, 9, 75], ⟨156, true, (60077/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [57, 75, 17, 37, 95, 35], ⟨568, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [58, 15, 97, 30, 59, 8], ⟨347, false, (123851/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 16, 98, 31, 94, 75, 66], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [58, 74, 93, 32, 23, 82, 70], ⟨457, true, (7471/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [58, 0, 100, 101, 23, 99], ⟨78, true, (37667/250000)⟩⟩]
def state6 : List Endpoint := [⟨78, true, (37667/250000)⟩, ⟨457, true, (7471/62500)⟩, ⟨179, true, (22547/200000)⟩, ⟨347, false, (123851/200000)⟩, ⟨568, true, (4421/40000)⟩, ⟨156, true, (60077/250000)⟩, ⟨136, false, (7556/15625)⟩, ⟨16, false, (294981/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [59, 1, 101, 102, 64, 52], ⟨247, false, (566797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [60, 2, 102, 103, 56, 74], ⟨578, false, (1509/2500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [29, 30, 98, 103, 108, 23, 38], ⟨237, true, (127707/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [10, 71, 99, 101, 28, 78, 77], ⟨457, true, (130029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 41, 47, 95, 98, 86, 20], ⟨378, true, (159219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 42, 48, 96, 92, 77, 74], ⟨579, true, (61769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [5, 77, 92, 98, 93, 78, 0], ⟨569, true, (128529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [57, 39, 92, 98, 100, 46], ⟨127, true, (1634/15625)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (1634/15625)⟩, ⟨569, true, (128529/1000000)⟩, ⟨579, true, (61769/500000)⟩, ⟨378, true, (159219/1000000)⟩, ⟨457, true, (130029/1000000)⟩, ⟨237, true, (127707/1000000)⟩, ⟨578, false, (1509/2500)⟩, ⟨247, false, (566797/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 76, 94, 0, 98, 46, 17], ⟨479, true, (41021/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 77, 95, 1, 96, 78, 2], ⟨579, true, (3963/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [20, 39, 95, 96, 115, 109, 107], ⟨17, true, (1209/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [59, 44, 28, 52, 23, 24], ⟨456, false, (51893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [60, 49, 91, 32, 24, 25], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [16, 84, 43, 54, 31, 85, 3], ⟨569, true, (64291/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 19, 31, 94, 118, 28], ⟨36, true, (236883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [62, 20, 32, 95, 77, 30], ⟨56, false, (487909/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, false, (487909/1000000)⟩, ⟨36, true, (236883/1000000)⟩, ⟨569, true, (64291/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51893/250000)⟩, ⟨17, true, (1209/10000)⟩, ⟨579, true, (3963/31250)⟩, ⟨479, true, (41021/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨56, false, (487909/1000000)⟩, ⟨36, true, (236883/1000000)⟩, ⟨569, true, (64291/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51893/250000)⟩, ⟨17, true, (1209/10000)⟩, ⟨479, true, (41021/200000)⟩, ⟨127, true, (1634/15625)⟩, ⟨378, true, (159219/1000000)⟩, ⟨457, true, (130029/1000000)⟩, ⟨237, true, (127707/1000000)⟩, ⟨578, false, (1509/2500)⟩, ⟨78, true, (37667/250000)⟩, ⟨179, true, (22547/200000)⟩, ⟨568, true, (4421/40000)⟩, ⟨156, true, (60077/250000)⟩, ⟨136, false, (7556/15625)⟩, ⟨36, false, (124309/250000)⟩, ⟨469, true, (143817/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨145, false, (153/500)⟩, ⟨136, true, (140967/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286259/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨567, true, (100259/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47967/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨138, false, (78914640143669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (78763405253747/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 25, 27, 29, 33, 34, 37, 38, 42, 44, 45, 46, 47, 49, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 112, 113, 116, 117, 118, 119, 121, 122] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [34, 15, 21, 60, 63, 62], ⟨346, true, (113363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [35, 16, 22, 61, 35], ⟨156, false, (501561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [27, 28, 30, 62, 63, 57, 54], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 53, 31, 62, 65, 33], ⟨147, true, (2011/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 54, 32, 63, 26, 55, 6], ⟨579, true, (13751/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [16, 52, 19, 31, 28, 15, 76], ⟨236, true, (32383/250000)⟩⟩, ⟨.polynomial 44, [78, 34], ⟨35, true, (86973/125000)⟩⟩, ⟨.polynomial 45, [60, 34], ⟨249, true, (86973/125000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (86973/125000)⟩, ⟨35, true, (86973/125000)⟩, ⟨236, true, (32383/250000)⟩, ⟨579, true, (13751/100000)⟩, ⟨147, true, (2011/12500)⟩, ⟨468, true, (122469/1000000)⟩, ⟨156, false, (501561/1000000)⟩, ⟨346, true, (113363/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [34, 58], ⟨135, true, (700109/1000000)⟩⟩, ⟨.polynomial 47, [10, 86, 8], ⟨34, true, (221623/500000)⟩⟩, ⟨.polynomial 48, [86, 85, 19], ⟨45, true, (316029/1000000)⟩⟩, ⟨.polynomial 49, [87, 16, 7], ⟨14, true, (18739/50000)⟩⟩, ⟨.polynomial 50, [17, 84, 62], ⟨16, true, (3069/10000)⟩⟩, ⟨.polynomial 51, [18, 25, 61], ⟨18, true, (45571/125000)⟩⟩, ⟨.polynomial 52, [8, 81, 74], ⟨235, true, (78883/250000)⟩⟩, ⟨.polynomial 53, [81, 79, 10], ⟨259, true, (32351/100000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (32351/100000)⟩, ⟨235, true, (78883/250000)⟩, ⟨18, true, (45571/125000)⟩, ⟨16, true, (3069/10000)⟩, ⟨14, true, (18739/50000)⟩, ⟨45, true, (316029/1000000)⟩, ⟨34, true, (221623/500000)⟩, ⟨135, true, (700109/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [15, 74, 34], ⟨349, true, (17509/50000)⟩⟩, ⟨.polynomial 55, [77, 75, 19], ⟨359, true, (157291/500000)⟩⟩, ⟨.polynomial 56, [77, 26, 66], ⟨138, true, (345219/1000000)⟩⟩, ⟨.polynomial 57, [78, 76, 32], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 58, [50, 17, 69], ⟨148, true, (179011/500000)⟩⟩, ⟨.polynomial 59, [74, 18, 68], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 60, [37, 36, 71], ⟨158, true, (443833/1000000)⟩⟩, ⟨.polynomial 61, [49, 37, 70], ⟨578, true, (37973/125000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (37973/125000)⟩, ⟨158, true, (443833/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨148, true, (179011/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (345219/1000000)⟩, ⟨359, true, (157291/500000)⟩, ⟨349, true, (17509/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [87, 5, 85, 15, 59], ⟨358, true, (122929/1000000)⟩⟩, ⟨.polynomial 62, [13, 94, 102, 95, 71], ⟨146, true, (36923/250000)⟩⟩, ⟨.polynomial 63, [50, 1, 100, 86, 71], ⟨568, true, (14223/125000)⟩⟩, ⟨.polynomial 11, [105, 58, 100, 97, 71], ⟨129, true, (6229/62500)⟩⟩, ⟨.polynomial 12, [90, 79, 8, 84, 62], ⟨149, true, (115731/1000000)⟩⟩, ⟨.polynomial 64, [91, 79, 88, 3, 45], ⟨147, true, (161869/1000000)⟩⟩, ⟨.polynomial 65, [107, 97, 54, 99, 34], ⟨26, true, (84961/500000)⟩⟩, ⟨.polynomial 66, [107, 60, 106, 1, 34], ⟨17, true, (60923/500000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (60923/500000)⟩, ⟨26, true, (84961/500000)⟩, ⟨147, true, (161869/1000000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨129, true, (6229/62500)⟩, ⟨568, true, (14223/125000)⟩, ⟨146, true, (36923/250000)⟩, ⟨358, true, (122929/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [108, 8, 107, 10, 35], ⟨78, true, (208163/1000000)⟩⟩, ⟨.polynomial 68, [109, 28, 108, 39, 36], ⟨79, true, (116487/1000000)⟩⟩, ⟨.polynomial 69, [55, 110, 84, 24, 93, 111, 78], ⟨367, true, (101051/1000000)⟩⟩, ⟨.polynomial 18, [26, 107, 56, 110, 95, 3, 33], ⟨37, true, (51171/250000)⟩⟩, ⟨.polynomial 70, [15, 46, 17, 104, 97, 43, 71], ⟨278, true, (43287/250000)⟩⟩, ⟨.polynomial 19, [25, 97, 24, 100, 114, 28, 82], ⟨146, true, (31459/200000)⟩⟩, ⟨.polynomial 23, [31, 88, 98, 6, 62, 97, 55], ⟨157, true, (3226/15625)⟩⟩, ⟨.polynomial 71, [32, 88, 99, 25, 63, 20, 71], ⟨36, true, (120059/500000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (120059/500000)⟩, ⟨157, true, (3226/15625)⟩, ⟨146, true, (31459/200000)⟩, ⟨278, true, (43287/250000)⟩, ⟨37, true, (51171/250000)⟩, ⟨367, true, (101051/1000000)⟩, ⟨79, true, (116487/1000000)⟩, ⟨78, true, (208163/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨36, true, (120059/500000)⟩, ⟨157, true, (3226/15625)⟩, ⟨146, true, (31459/200000)⟩, ⟨278, true, (43287/250000)⟩, ⟨37, true, (51171/250000)⟩, ⟨367, true, (101051/1000000)⟩, ⟨79, true, (116487/1000000)⟩, ⟨78, true, (208163/1000000)⟩, ⟨17, true, (60923/500000)⟩, ⟨26, true, (84961/500000)⟩, ⟨147, true, (161869/1000000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨129, true, (6229/62500)⟩, ⟨568, true, (14223/125000)⟩, ⟨358, true, (122929/1000000)⟩, ⟨158, true, (443833/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨148, true, (179011/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨138, true, (345219/1000000)⟩, ⟨359, true, (157291/500000)⟩, ⟨349, true, (17509/50000)⟩, ⟨259, true, (32351/100000)⟩, ⟨235, true, (78883/250000)⟩, ⟨45, true, (316029/1000000)⟩, ⟨135, true, (700109/1000000)⟩, ⟨249, true, (86973/125000)⟩, ⟨35, true, (86973/125000)⟩, ⟨579, true, (13751/100000)⟩, ⟨346, true, (113363/1000000)⟩, ⟨56, false, (487909/1000000)⟩, ⟨456, false, (51893/250000)⟩, ⟨479, true, (41021/200000)⟩, ⟨127, true, (1634/15625)⟩, ⟨378, true, (159219/1000000)⟩, ⟨126, false, (310701/500000)⟩, ⟨145, false, (153/500)⟩, ⟨56, true, (286259/1000000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨138, false, (78914640143669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (78763405253747/125500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 33, 35, 39, 40, 44, 46, 47, 48, 59, 60, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [24, 54, 78, 17, 79, 15, 47], ⟨457, true, (138067/1000000)⟩⟩, ⟨.polynomial 72, [38, 55, 76, 16, 79, 56, 48], ⟨567, true, (50829/500000)⟩⟩, ⟨.polynomial 26, [13, 72, 14, 60, 28, 58, 46], ⟨679, true, (2417/25000)⟩⟩, ⟨.polynomial 73, [14, 37, 21, 19, 24, 57, 44], ⟨789, true, (81657/500000)⟩⟩, ⟨.polynomial 74, [13, 84, 76], ⟨24, true, (177961/500000)⟩⟩, ⟨.polynomial 75, [85, 35, 36], ⟨45, false, (602481/1000000)⟩⟩, ⟨.polynomial 30, [85, 84, 5], ⟨45, true, (324067/1000000)⟩⟩, ⟨.polynomial 32, [86, 13, 39], ⟨49, true, (6478/15625)⟩⟩]
def state14 : List Endpoint := [⟨49, true, (6478/15625)⟩, ⟨45, true, (324067/1000000)⟩, ⟨45, false, (602481/1000000)⟩, ⟨24, true, (177961/500000)⟩, ⟨789, true, (81657/500000)⟩, ⟨679, true, (2417/25000)⟩, ⟨567, true, (50829/500000)⟩, ⟨457, true, (138067/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [86, 83, 6], ⟨56, true, (143829/500000)⟩⟩, ⟨.polynomial 76, [17, 84, 65], ⟨16, true, (153923/500000)⟩⟩, ⟨.polynomial 77, [18, 17, 64], ⟨18, true, (423009/1000000)⟩⟩, ⟨.polynomial 36, [76, 16, 9], ⟨357, true, (295709/1000000)⟩⟩, ⟨.polynomial 38, [76, 17, 68], ⟨136, true, (287051/1000000)⟩⟩, ⟨.polynomial 78, [11, 26, 66], ⟨578, true, (154221/500000)⟩⟩, ⟨.polynomial 79, [3, 53], ⟨13, true, (163/1000)⟩⟩, ⟨.polynomial 40, [5, 45], ⟨15, true, (80511/500000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (80511/500000)⟩, ⟨13, true, (163/1000)⟩, ⟨578, true, (154221/500000)⟩, ⟨136, true, (287051/1000000)⟩, ⟨357, true, (295709/1000000)⟩, ⟨18, true, (423009/1000000)⟩, ⟨16, true, (153923/500000)⟩, ⟨56, true, (143829/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [41], ⟨345, false, (299891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [69, 89, 97, 26, 9, 43], ⟨469, true, (959/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [69, 83, 9, 18, 69], ⟨36, false, (495837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [70, 84, 10, 19, 4, 59], ⟨136, false, (478541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [71, 85, 11, 20, 4, 45], ⟨156, true, (49371/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [72, 86, 12, 21, 98, 35], ⟨568, true, (5699/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 10, 100, 26, 98, 40, 79], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [17, 22, 101, 102, 75, 68], ⟨247, false, (112421/200000)⟩⟩]
def state16 : List Endpoint := [⟨247, false, (112421/200000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨568, true, (5699/50000)⟩, ⟨156, true, (49371/200000)⟩, ⟨136, false, (478541/1000000)⟩, ⟨36, false, (495837/1000000)⟩, ⟨469, true, (959/6250)⟩, ⟨345, false, (299891/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 10, 31, 102, 106, 47, 98], ⟨237, true, (2917/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [73, 11, 32, 103, 76, 39], ⟨357, false, (35143/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 36, 59, 97, 100, 92, 45], ⟨378, true, (43321/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [3, 85, 97, 99, 49, 86, 55], ⟨569, true, (138501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [71, 60, 97, 99, 101, 40], ⟨127, true, (1317/12500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [64, 85, 99, 0, 55, 40, 11], ⟨479, true, (26117/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [72, 26, 99, 33, 111, 19, 106], ⟨17, true, (25603/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [72, 33, 18, 60, 113, 26, 112], ⟨26, true, (89553/500000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (89553/500000)⟩, ⟨17, true, (25603/200000)⟩, ⟨479, true, (26117/125000)⟩, ⟨127, true, (1317/12500)⟩, ⟨569, true, (138501/1000000)⟩, ⟨378, true, (43321/250000)⟩, ⟨357, false, (35143/62500)⟩, ⟨237, true, (2917/20000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨26, true, (89553/500000)⟩, ⟨17, true, (25603/200000)⟩, ⟨479, true, (26117/125000)⟩, ⟨127, true, (1317/12500)⟩, ⟨569, true, (138501/1000000)⟩, ⟨378, true, (43321/250000)⟩, ⟨357, false, (35143/62500)⟩, ⟨237, true, (2917/20000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨568, true, (5699/50000)⟩, ⟨156, true, (49371/200000)⟩, ⟨136, false, (478541/1000000)⟩, ⟨36, false, (495837/1000000)⟩, ⟨469, true, (959/6250)⟩, ⟨345, false, (299891/1000000)⟩, ⟨15, true, (80511/500000)⟩, ⟨13, true, (163/1000)⟩, ⟨136, true, (287051/1000000)⟩, ⟨357, true, (295709/1000000)⟩, ⟨56, true, (143829/500000)⟩, ⟨45, true, (324067/1000000)⟩, ⟨679, true, (2417/25000)⟩, ⟨567, true, (50829/500000)⟩, ⟨157, true, (3226/15625)⟩, ⟨146, true, (31459/200000)⟩, ⟨367, true, (101051/1000000)⟩, ⟨78, true, (208163/1000000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨359, true, (157291/500000)⟩, ⟨35, true, (86973/125000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨138, false, (78914640143669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 25, 29, 30, 33, 34, 37, 39, 43, 48, 52, 59, 68, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [34, 10, 17, 56, 30, 16], ⟨36, true, (245163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [35, 11, 18, 57, 44, 16], ⟨56, false, (239679/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [36, 12, 19, 58, 61, 60], ⟨346, true, (28521/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [37, 13, 20, 59, 37], ⟨156, false, (124111/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [38, 27, 59, 22, 18, 35], ⟨457, false, (272093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 27, 30, 61, 62, 56, 33], ⟨468, true, (128637/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 54, 31, 61, 64, 30], ⟨147, true, (165441/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 55, 32, 62, 36, 56, 11], ⟨579, true, (28981/200000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (28981/200000)⟩, ⟨147, true, (165441/1000000)⟩, ⟨468, true, (128637/1000000)⟩, ⟨457, false, (272093/1000000)⟩, ⟨156, false, (124111/250000)⟩, ⟨346, true, (28521/250000)⟩, ⟨56, false, (239679/500000)⟩, ⟨36, true, (245163/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [74, 33], ⟨35, true, (700901/1000000)⟩⟩, ⟨.polynomial 45, [59, 30], ⟨249, true, (69653/100000)⟩⟩, ⟨.polynomial 46, [32, 58], ⟨135, true, (175377/250000)⟩⟩, ⟨.polynomial 80, [11, 82, 74], ⟨24, true, (182553/500000)⟩⟩, ⟨.polynomial 47, [11, 83, 9], ⟨34, true, (452247/1000000)⟩⟩, ⟨.polynomial 49, [83, 14, 6], ⟨14, true, (48307/125000)⟩⟩, ⟨.polynomial 50, [15, 80, 62], ⟨16, true, (62803/200000)⟩⟩, ⟨.polynomial 51, [16, 41, 61], ⟨18, true, (214589/500000)⟩⟩]
def state19 : List Endpoint := [⟨18, true, (214589/500000)⟩, ⟨16, true, (62803/200000)⟩, ⟨14, true, (48307/125000)⟩, ⟨34, true, (452247/1000000)⟩, ⟨24, true, (182553/500000)⟩, ⟨135, true, (175377/250000)⟩, ⟨249, true, (69653/100000)⟩, ⟨35, true, (700901/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 81, [23, 76, 69], ⟨239, true, (6637/20000)⟩⟩, ⟨.polynomial 82, [20, 78, 65], ⟨126, true, (1821/6250)⟩⟩, ⟨.polynomial 54, [15, 72, 31], ⟨349, true, (90131/250000)⟩⟩, ⟨.polynomial 56, [74, 24, 65], ⟨138, true, (89821/250000)⟩⟩, ⟨.polynomial 57, [75, 73, 28], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 58, [45, 15, 68], ⟨148, true, (94733/250000)⟩⟩, ⟨.polynomial 59, [72, 16, 67], ⟨478, true, (314637/1000000)⟩⟩, ⟨.polynomial 60, [33, 32, 70], ⟨158, true, (90767/200000)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (90767/200000)⟩, ⟨478, true, (314637/1000000)⟩, ⟨148, true, (94733/250000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (89821/250000)⟩, ⟨349, true, (90131/250000)⟩, ⟨126, true, (1821/6250)⟩, ⟨239, true, (6637/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [46, 33, 69], ⟨578, true, (154319/500000)⟩⟩, ⟨.polynomial 9, [84, 5, 82, 14, 60], ⟨358, true, (125059/1000000)⟩⟩, ⟨.polynomial 63, [45, 0, 94, 82, 69], ⟨568, true, (114679/1000000)⟩⟩, ⟨.polynomial 11, [99, 54, 94, 91, 69], ⟨129, true, (12501/125000)⟩⟩, ⟨.polynomial 12, [86, 77, 7, 80, 62], ⟨149, true, (58013/500000)⟩⟩, ⟨.polynomial 67, [99, 4, 98, 6, 24], ⟨78, true, (26629/125000)⟩⟩, ⟨.polynomial 68, [100, 22, 99, 32, 25], ⟨79, true, (120941/1000000)⟩⟩, ⟨.polynomial 83, [13, 101, 79, 19, 34, 102, 73], ⟨267, true, (94091/1000000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (94091/1000000)⟩, ⟨79, true, (120941/1000000)⟩, ⟨78, true, (26629/125000)⟩, ⟨149, true, (58013/500000)⟩, ⟨129, true, (12501/125000)⟩, ⟨568, true, (114679/1000000)⟩, ⟨358, true, (125059/1000000)⟩, ⟨578, true, (154319/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 84, [40, 20, 92, 18, 4, 102, 73], ⟨127, true, (13241/125000)⟩⟩, ⟨.polynomial 69, [50, 103, 81, 20, 88, 104, 75], ⟨367, true, (20559/200000)⟩⟩, ⟨.polynomial 18, [23, 100, 51, 103, 90, 35, 30], ⟨37, true, (20917/100000)⟩⟩, ⟨.polynomial 70, [13, 42, 15, 97, 92, 2, 70], ⟨278, true, (188659/1000000)⟩⟩, ⟨.polynomial 85, [84, 95, 86, 25, 29, 92, 42], ⟨146, true, (20477/125000)⟩⟩, ⟨.polynomial 23, [28, 85, 93, 38, 56, 92, 49], ⟨157, true, (104713/500000)⟩⟩, ⟨.polynomial 71, [29, 85, 94, 22, 57, 18, 70], ⟨36, true, (253513/1000000)⟩⟩, ⟨.polynomial 24, [59, 85, 108, 17, 109, 15, 78], ⟨457, true, (71439/500000)⟩⟩]
def state22 : List Endpoint := [⟨457, true, (71439/500000)⟩, ⟨36, true, (253513/1000000)⟩, ⟨157, true, (104713/500000)⟩, ⟨146, true, (20477/125000)⟩, ⟨278, true, (188659/1000000)⟩, ⟨37, true, (20917/100000)⟩, ⟨367, true, (20559/200000)⟩, ⟨127, true, (13241/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨457, true, (71439/500000)⟩, ⟨36, true, (253513/1000000)⟩, ⟨157, true, (104713/500000)⟩, ⟨146, true, (20477/125000)⟩, ⟨278, true, (188659/1000000)⟩, ⟨37, true, (20917/100000)⟩, ⟨367, true, (20559/200000)⟩, ⟨127, true, (13241/125000)⟩, ⟨267, true, (94091/1000000)⟩, ⟨79, true, (120941/1000000)⟩, ⟨78, true, (26629/125000)⟩, ⟨149, true, (58013/500000)⟩, ⟨129, true, (12501/125000)⟩, ⟨568, true, (114679/1000000)⟩, ⟨358, true, (125059/1000000)⟩, ⟨158, true, (90767/200000)⟩, ⟨478, true, (314637/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨138, true, (89821/250000)⟩, ⟨349, true, (90131/250000)⟩, ⟨239, true, (6637/20000)⟩, ⟨16, true, (62803/200000)⟩, ⟨24, true, (182553/500000)⟩, ⟨135, true, (175377/250000)⟩, ⟨249, true, (69653/100000)⟩, ⟨147, true, (165441/1000000)⟩, ⟨468, true, (128637/1000000)⟩, ⟨457, false, (272093/1000000)⟩, ⟨346, true, (28521/250000)⟩, ⟨56, false, (239679/500000)⟩, ⟨26, true, (89553/500000)⟩, ⟨17, true, (25603/200000)⟩, ⟨479, true, (26117/125000)⟩, ⟨378, true, (43321/250000)⟩, ⟨56, true, (143829/500000)⟩, ⟨45, true, (324067/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨138, false, (78914640143669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 25, 28, 29, 30, 33, 34, 35, 37, 38, 40, 41, 42, 45, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [34, 51, 69, 15, 72, 52, 44], ⟨567, true, (51533/500000)⟩⟩, ⟨.polynomial 26, [12, 9, 13, 56, 25, 54, 43], ⟨679, true, (96971/1000000)⟩⟩, ⟨.polynomial 86, [37, 52, 74, 28, 75, 15, 29], ⟨68, true, (24241/125000)⟩⟩, ⟨.polynomial 73, [14, 36, 20, 19, 22, 54, 43], ⟨789, true, (8459/50000)⟩⟩, ⟨.polynomial 30, [77, 76, 4], ⟨45, true, (164439/500000)⟩⟩, ⟨.polynomial 32, [78, 14, 37], ⟨49, true, (422877/1000000)⟩⟩, ⟨.polynomial 33, [78, 75, 5], ⟨56, true, (144533/500000)⟩⟩, ⟨.polynomial 77, [38, 17, 58], ⟨18, true, (434047/1000000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (434047/1000000)⟩, ⟨56, true, (144533/500000)⟩, ⟨49, true, (422877/1000000)⟩, ⟨45, true, (164439/500000)⟩, ⟨789, true, (8459/50000)⟩, ⟨68, true, (24241/125000)⟩, ⟨679, true, (96971/1000000)⟩, ⟨567, true, (51533/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 87, [74, 16, 63], ⟨247, true, (280091/1000000)⟩⟩, ⟨.polynomial 88, [16, 17, 62], ⟨126, true, (293019/1000000)⟩⟩, ⟨.polynomial 36, [71, 16, 9], ⟨357, true, (298861/1000000)⟩⟩, ⟨.polynomial 38, [71, 17, 64], ⟨136, true, (57759/200000)⟩⟩, ⟨.polynomial 78, [11, 25, 62], ⟨578, true, (62149/200000)⟩⟩, ⟨.polynomial 79, [5, 51], ⟨13, true, (167253/1000000)⟩⟩, ⟨.polynomial 40, [35, 43], ⟨15, true, (166873/1000000)⟩⟩, ⟨.polynomial 43, [38], ⟨345, false, (74623/250000)⟩⟩]
def state24 : List Endpoint := [⟨345, false, (74623/250000)⟩, ⟨15, true, (166873/1000000)⟩, ⟨13, true, (167253/1000000)⟩, ⟨578, true, (62149/200000)⟩, ⟨136, true, (57759/200000)⟩, ⟨357, true, (298861/1000000)⟩, ⟨126, true, (293019/1000000)⟩, ⟨247, true, (280091/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 82, 90, 46, 10, 40], ⟨469, true, (2417/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 78, 10, 18, 65], ⟨36, false, (494429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 79, 11, 19, 4, 57], ⟨136, false, (238341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [67, 80, 12, 20, 4, 42], ⟨156, true, (249061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [68, 81, 13, 21, 91, 34], ⟨568, true, (359/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 10, 93, 26, 91, 38, 75], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [67, 9, 32, 94, 70, 36], ⟨357, false, (557193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 19, 32, 33, 99, 91, 43], ⟨237, true, (37763/250000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (37763/250000)⟩, ⟨357, false, (557193/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨568, true, (359/3125)⟩, ⟨156, true, (249061/1000000)⟩, ⟨136, false, (238341/500000)⟩, ⟨36, false, (494429/1000000)⟩, ⟨469, true, (2417/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 27, 14, 90, 92, 86, 42], ⟨368, true, (121253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 50, 32, 16, 93, 87, 43], ⟨378, true, (178093/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [67, 22, 91, 30, 101, 18, 96], ⟨17, true, (64593/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [67, 30, 15, 55, 103, 49, 102], ⟨26, true, (36531/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [67, 8, 16, 89, 76, 13], ⟨56, false, (238497/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [68, 9, 17, 90, 93, 92], ⟨346, true, (11433/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [69, 10, 18, 91, 69], ⟨156, false, (4947/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [70, 33, 91, 20, 15, 67], ⟨457, false, (271739/1000000)⟩⟩]
def state26 : List Endpoint := [⟨457, false, (271739/1000000)⟩, ⟨156, false, (4947/10000)⟩, ⟨346, true, (11433/100000)⟩, ⟨56, false, (238497/500000)⟩, ⟨26, true, (36531/200000)⟩, ⟨17, true, (64593/500000)⟩, ⟨378, true, (178093/1000000)⟩, ⟨368, true, (121253/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨457, false, (271739/1000000)⟩, ⟨156, false, (4947/10000)⟩, ⟨346, true, (11433/100000)⟩, ⟨56, false, (238497/500000)⟩, ⟨26, true, (36531/200000)⟩, ⟨17, true, (64593/500000)⟩, ⟨378, true, (178093/1000000)⟩, ⟨368, true, (121253/1000000)⟩, ⟨237, true, (37763/250000)⟩, ⟨357, false, (557193/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨568, true, (359/3125)⟩, ⟨156, true, (249061/1000000)⟩, ⟨136, false, (238341/500000)⟩, ⟨36, false, (494429/1000000)⟩, ⟨469, true, (2417/15625)⟩, ⟨136, true, (57759/200000)⟩, ⟨126, true, (293019/1000000)⟩, ⟨247, true, (280091/1000000)⟩, ⟨56, true, (144533/500000)⟩, ⟨45, true, (164439/500000)⟩, ⟨68, true, (24241/125000)⟩, ⟨679, true, (96971/1000000)⟩, ⟨567, true, (51533/500000)⟩, ⟨36, true, (253513/1000000)⟩, ⟨146, true, (20477/125000)⟩, ⟨367, true, (20559/200000)⟩, ⟨127, true, (13241/125000)⟩, ⟨78, true, (26629/125000)⟩, ⟨149, true, (58013/500000)⟩, ⟨478, true, (314637/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 22, 23, 25, 27, 29, 30, 31, 33, 35, 38, 39, 42, 43, 48, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 23, 26, 53, 54, 48, 30], ⟨468, true, (129993/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 46, 27, 53, 56, 26], ⟨147, true, (83679/500000)⟩⟩, ⟨.polynomial 44, [63, 28], ⟨35, true, (140529/200000)⟩⟩, ⟨.polynomial 45, [50, 25], ⟨249, true, (696821/1000000)⟩⟩, ⟨.polynomial 46, [27, 49], ⟨135, true, (175729/250000)⟩⟩, ⟨.polynomial 80, [9, 71, 63], ⟨24, true, (73731/200000)⟩⟩, ⟨.polynomial 47, [30, 72, 8], ⟨34, true, (460843/1000000)⟩⟩, ⟨.polynomial 49, [72, 12, 5], ⟨14, true, (48693/125000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (48693/125000)⟩, ⟨34, true, (460843/1000000)⟩, ⟨24, true, (73731/200000)⟩, ⟨135, true, (175729/250000)⟩, ⟨249, true, (696821/1000000)⟩, ⟨35, true, (140529/200000)⟩, ⟨147, true, (83679/500000)⟩, ⟨468, true, (129993/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 89, [74, 29, 7], ⟨48, true, (416921/1000000)⟩⟩, ⟨.polynomial 50, [14, 70, 54], ⟨16, true, (157593/500000)⟩⟩, ⟨.polynomial 51, [15, 38, 53], ⟨18, true, (217609/500000)⟩⟩, ⟨.polynomial 54, [13, 62, 26], ⟨349, true, (181009/500000)⟩⟩, ⟨.polynomial 56, [64, 18, 55], ⟨138, true, (364093/1000000)⟩⟩, ⟨.polynomial 57, [65, 63, 23], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 58, [39, 13, 58], ⟨148, true, (386809/1000000)⟩⟩, ⟨.polynomial 59, [62, 14, 57], ⟨478, true, (315993/1000000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (315993/1000000)⟩, ⟨148, true, (386809/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (364093/1000000)⟩, ⟨349, true, (181009/500000)⟩, ⟨18, true, (217609/500000)⟩, ⟨16, true, (157593/500000)⟩, ⟨48, true, (416921/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [28, 27, 60], ⟨158, true, (456941/1000000)⟩⟩, ⟨.polynomial 61, [40, 28, 59], ⟨578, true, (155473/500000)⟩⟩, ⟨.polynomial 9, [74, 5, 72, 13, 52], ⟨358, true, (62943/500000)⟩⟩, ⟨.polynomial 63, [38, 0, 82, 72, 60], ⟨568, true, (115153/1000000)⟩⟩, ⟨.polynomial 11, [87, 49, 82, 79, 60], ⟨129, true, (25011/250000)⟩⟩, ⟨.polynomial 12, [76, 67, 7, 70, 54], ⟨149, true, (116057/1000000)⟩⟩, ⟨.polynomial 67, [87, 4, 86, 6, 22], ⟨78, true, (214563/1000000)⟩⟩, ⟨.polynomial 83, [40, 88, 68, 17, 50, 89, 63], ⟨267, true, (23701/250000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (23701/250000)⟩, ⟨78, true, (214563/1000000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨129, true, (25011/250000)⟩, ⟨568, true, (115153/1000000)⟩, ⟨358, true, (62943/500000)⟩, ⟨578, true, (155473/500000)⟩, ⟨158, true, (456941/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 84, [34, 18, 81, 16, 3, 89, 63], ⟨127, true, (26719/250000)⟩⟩, ⟨.polynomial 69, [41, 90, 70, 18, 77, 91, 65], ⟨367, true, (13009/125000)⟩⟩, ⟨.polynomial 18, [21, 87, 42, 90, 79, 31, 27], ⟨37, true, (1317/6250)⟩⟩, ⟨.polynomial 70, [12, 35, 14, 45, 81, 2, 61], ⟨278, true, (3887/20000)⟩⟩, ⟨.polynomial 85, [73, 84, 75, 23, 26, 81, 37], ⟨146, true, (165869/1000000)⟩⟩, ⟨.polynomial 90, [49, 36, 77, 53, 20, 82, 67], ⟨346, true, (14579/125000)⟩⟩, ⟨.polynomial 23, [27, 75, 83, 35, 49, 82, 44], ⟨157, true, (42167/200000)⟩⟩, ⟨.polynomial 71, [28, 75, 84, 20, 50, 18, 63], ⟨36, true, (256699/1000000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (256699/1000000)⟩, ⟨157, true, (42167/200000)⟩, ⟨346, true, (14579/125000)⟩, ⟨146, true, (165869/1000000)⟩, ⟨278, true, (3887/20000)⟩, ⟨37, true, (1317/6250)⟩, ⟨367, true, (13009/125000)⟩, ⟨127, true, (26719/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [52, 75, 96, 17, 97, 15, 69], ⟨457, true, (36207/250000)⟩⟩, ⟨.polynomial 72, [52, 76, 94, 16, 97, 77, 70], ⟨567, true, (12953/125000)⟩⟩, ⟨.polynomial 26, [12, 10, 13, 81, 30, 79, 70], ⟨679, true, (6069/62500)⟩⟩, ⟨.polynomial 86, [55, 77, 99, 34, 100, 15, 35], ⟨68, true, (98227/500000)⟩⟩, ⟨.polynomial 73, [14, 42, 22, 20, 24, 79, 70], ⟨789, true, (170527/1000000)⟩⟩, ⟨.polynomial 91, [5, 103, 7], ⟨34, true, (466331/1000000)⟩⟩, ⟨.polynomial 30, [103, 102, 5], ⟨45, true, (82707/250000)⟩⟩, ⟨.polynomial 33, [103, 100, 5], ⟨56, true, (36203/125000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (36203/125000)⟩, ⟨45, true, (82707/250000)⟩, ⟨34, true, (466331/1000000)⟩, ⟨789, true, (170527/1000000)⟩, ⟨68, true, (98227/500000)⟩, ⟨679, true, (6069/62500)⟩, ⟨567, true, (12953/125000)⟩, ⟨457, true, (36207/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨56, true, (36203/125000)⟩, ⟨45, true, (82707/250000)⟩, ⟨34, true, (466331/1000000)⟩, ⟨789, true, (170527/1000000)⟩, ⟨68, true, (98227/500000)⟩, ⟨679, true, (6069/62500)⟩, ⟨567, true, (12953/125000)⟩, ⟨36, true, (256699/1000000)⟩, ⟨157, true, (42167/200000)⟩, ⟨346, true, (14579/125000)⟩, ⟨146, true, (165869/1000000)⟩, ⟨278, true, (3887/20000)⟩, ⟨37, true, (1317/6250)⟩, ⟨367, true, (13009/125000)⟩, ⟨127, true, (26719/250000)⟩, ⟨267, true, (23701/250000)⟩, ⟨78, true, (214563/1000000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨568, true, (115153/1000000)⟩, ⟨358, true, (62943/500000)⟩, ⟨478, true, (315993/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨138, true, (364093/1000000)⟩, ⟨16, true, (157593/500000)⟩, ⟨24, true, (73731/200000)⟩, ⟨135, true, (175729/250000)⟩, ⟨147, true, (83679/500000)⟩, ⟨56, false, (238497/500000)⟩, ⟨17, true, (64593/500000)⟩, ⟨136, false, (238341/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 26, 27, 30, 34, 35, 38, 43, 45, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [28, 16, 42], ⟨18, true, (436749/1000000)⟩⟩, ⟨.polynomial 87, [57, 16, 47], ⟨247, true, (70201/250000)⟩⟩, ⟨.polynomial 88, [16, 17, 46], ⟨126, true, (7367/25000)⟩⟩, ⟨.polynomial 36, [54, 16, 9], ⟨357, true, (37587/125000)⟩⟩, ⟨.polynomial 38, [54, 17, 48], ⟨136, true, (36259/125000)⟩⟩, ⟨.polynomial 78, [11, 23, 46], ⟨578, true, (311777/1000000)⟩⟩, ⟨.polynomial 92, [29, 35], ⟨13, true, (526/3125)⟩⟩, ⟨.polynomial 40, [30, 34], ⟨15, true, (5257/31250)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (5257/31250)⟩, ⟨13, true, (526/3125)⟩, ⟨578, true, (311777/1000000)⟩, ⟨136, true, (36259/125000)⟩, ⟨357, true, (37587/125000)⟩, ⟨126, true, (7367/25000)⟩, ⟨247, true, (70201/250000)⟩, ⟨18, true, (436749/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [33], ⟨345, false, (74271/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [49, 60, 9, 16, 49], ⟨36, false, (493871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [50, 61, 10, 17, 3, 42], ⟨136, false, (476011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [51, 62, 11, 18, 3, 36], ⟨156, true, (250117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [52, 63, 12, 19, 73, 31], ⟨568, true, (115233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 9, 75, 25, 73, 34, 58], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [51, 8, 30, 76, 54, 33], ⟨357, false, (277787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 25, 12, 71, 73, 67, 37], ⟨368, true, (30441/250000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (30441/250000)⟩, ⟨357, false, (277787/500000)⟩, ⟨179, true, (4603/40000)⟩, ⟨568, true, (115233/1000000)⟩, ⟨156, true, (250117/1000000)⟩, ⟨136, false, (476011/1000000)⟩, ⟨36, false, (493871/1000000)⟩, ⟨345, false, (74271/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 42, 30, 14, 74, 68, 38], ⟨378, true, (3597/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [51, 20, 72, 28, 82, 16, 77], ⟨17, true, (129473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 28, 13, 27, 84, 42, 83], ⟨26, true, (92113/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [51, 7, 14, 70, 59, 11], ⟨56, false, (475573/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [52, 8, 15, 71, 52], ⟨156, false, (493423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [53, 29, 71, 17, 12, 51], ⟨457, false, (67847/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [7, 28, 35, 73, 74, 69, 42], ⟨468, true, (130327/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 67, 36, 73, 76, 33], ⟨147, true, (33599/200000)⟩⟩]
def state34 : List Endpoint := [⟨147, true, (33599/200000)⟩, ⟨468, true, (130327/1000000)⟩, ⟨457, false, (67847/250000)⟩, ⟨156, false, (493423/1000000)⟩, ⟨56, false, (475573/1000000)⟩, ⟨26, true, (92113/500000)⟩, ⟨17, true, (129473/1000000)⟩, ⟨378, true, (3597/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [83, 37], ⟨35, true, (351961/500000)⟩⟩, ⟨.polynomial 45, [71, 30], ⟨249, true, (348477/500000)⟩⟩, ⟨.polynomial 46, [32, 70], ⟨135, true, (351737/500000)⟩⟩, ⟨.polynomial 80, [8, 91, 83], ⟨24, true, (185113/500000)⟩⟩, ⟨.polynomial 49, [91, 10, 4], ⟨14, true, (97617/250000)⟩⟩, ⟨.polynomial 89, [93, 33, 6], ⟨48, true, (419781/1000000)⟩⟩, ⟨.polynomial 51, [12, 46, 72], ⟨18, true, (109259/250000)⟩⟩, ⟨.polynomial 56, [81, 14, 73], ⟨138, true, (7317/20000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (7317/20000)⟩, ⟨18, true, (109259/250000)⟩, ⟨48, true, (419781/1000000)⟩, ⟨14, true, (97617/250000)⟩, ⟨24, true, (185113/500000)⟩, ⟨135, true, (351737/500000)⟩, ⟨249, true, (348477/500000)⟩, ⟨35, true, (351961/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨138, true, (7317/20000)⟩, ⟨18, true, (109259/250000)⟩, ⟨48, true, (419781/1000000)⟩, ⟨14, true, (97617/250000)⟩, ⟨24, true, (185113/500000)⟩, ⟨135, true, (351737/500000)⟩, ⟨249, true, (348477/500000)⟩, ⟨35, true, (351961/500000)⟩, ⟨147, true, (33599/200000)⟩, ⟨468, true, (130327/1000000)⟩, ⟨457, false, (67847/250000)⟩, ⟨156, false, (493423/1000000)⟩, ⟨56, false, (475573/1000000)⟩, ⟨368, true, (30441/250000)⟩, ⟨357, false, (277787/500000)⟩, ⟨179, true, (4603/40000)⟩, ⟨568, true, (115233/1000000)⟩, ⟨156, true, (250117/1000000)⟩, ⟨36, false, (493871/1000000)⟩, ⟨136, true, (36259/125000)⟩, ⟨126, true, (7367/25000)⟩, ⟨56, true, (36203/125000)⟩, ⟨45, true, (82707/250000)⟩, ⟨34, true, (466331/1000000)⟩, ⟨567, true, (12953/125000)⟩, ⟨36, true, (256699/1000000)⟩, ⟨157, true, (42167/200000)⟩, ⟨146, true, (165869/1000000)⟩, ⟨127, true, (26719/250000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 27, 29, 32, 33, 34, 38, 39, 40, 42, 46, 49, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [49, 48, 15], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 58, [28, 10, 43], ⟨148, true, (97299/250000)⟩⟩, ⟨.polynomial 59, [47, 11, 42], ⟨478, true, (316327/1000000)⟩⟩, ⟨.polynomial 60, [20, 19, 45], ⟨158, true, (9167/20000)⟩⟩, ⟨.polynomial 61, [28, 20, 44], ⟨578, true, (311857/1000000)⟩⟩, ⟨.polynomial 9, [58, 5, 56, 10, 38], ⟨358, true, (126193/1000000)⟩⟩, ⟨.polynomial 63, [27, 0, 66, 56, 45], ⟨568, true, (23067/200000)⟩⟩, ⟨.polynomial 11, [71, 36, 66, 63, 45], ⟨129, true, (6253/62500)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (6253/62500)⟩, ⟨568, true, (23067/200000)⟩, ⟨358, true, (126193/1000000)⟩, ⟨578, true, (311857/1000000)⟩, ⟨158, true, (9167/20000)⟩, ⟨478, true, (316327/1000000)⟩, ⟨148, true, (97299/250000)⟩, ⟨139, true, (12043/40000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 12, [60, 52, 7, 55, 40], ⟨149, true, (5803/50000)⟩⟩, ⟨.polynomial 66, [71, 35, 70, 17, 19], ⟨17, true, (64909/500000)⟩⟩, ⟨.polynomial 67, [72, 5, 71, 7, 20], ⟨78, true, (215267/1000000)⟩⟩, ⟨.polynomial 83, [31, 73, 54, 15, 39, 74, 49], ⟨267, true, (95321/1000000)⟩⟩, ⟨.polynomial 84, [27, 16, 66, 15, 4, 74, 49], ⟨127, true, (26803/250000)⟩⟩, ⟨.polynomial 69, [32, 75, 56, 36, 62, 76, 51], ⟨367, true, (26227/250000)⟩⟩, ⟨.polynomial 18, [19, 72, 33, 75, 64, 4, 25], ⟨37, true, (21173/100000)⟩⟩, ⟨.polynomial 85, [58, 68, 60, 20, 23, 65, 29], ⟨146, true, (166553/1000000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (166553/1000000)⟩, ⟨37, true, (21173/100000)⟩, ⟨367, true, (26227/250000)⟩, ⟨127, true, (26803/250000)⟩, ⟨267, true, (95321/1000000)⟩, ⟨78, true, (215267/1000000)⟩, ⟨17, true, (64909/500000)⟩, ⟨149, true, (5803/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 90, [38, 29, 62, 41, 18, 66, 52], ⟨346, true, (14717/125000)⟩⟩, ⟨.polynomial 23, [24, 60, 67, 7, 38, 66, 35], ⟨157, true, (105769/500000)⟩⟩, ⟨.polynomial 71, [25, 60, 68, 19, 39, 18, 49], ⟨36, true, (51583/200000)⟩⟩, ⟨.polynomial 24, [41, 60, 80, 17, 81, 15, 54], ⟨457, true, (72769/500000)⟩⟩, ⟨.polynomial 72, [41, 61, 78, 16, 81, 62, 55], ⟨567, true, (51933/500000)⟩⟩, ⟨.polynomial 26, [12, 9, 13, 66, 27, 64, 55], ⟨679, true, (97187/1000000)⟩⟩, ⟨.polynomial 86, [44, 62, 83, 31, 84, 15, 32], ⟨68, true, (197553/1000000)⟩⟩, ⟨.polynomial 91, [4, 86, 6], ⟨34, true, (468651/1000000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (468651/1000000)⟩, ⟨68, true, (197553/1000000)⟩, ⟨679, true, (97187/1000000)⟩, ⟨567, true, (51933/500000)⟩, ⟨457, true, (72769/500000)⟩, ⟨36, true, (51583/200000)⟩, ⟨157, true, (105769/500000)⟩, ⟨346, true, (14717/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [86, 85, 4], ⟨45, true, (165769/500000)⟩⟩, ⟨.polynomial 33, [86, 83, 4], ⟨56, true, (144933/500000)⟩⟩, ⟨.polynomial 76, [16, 84, 69], ⟨16, true, (157909/500000)⟩⟩, ⟨.polynomial 77, [17, 16, 68], ⟨18, true, (87617/200000)⟩⟩, ⟨.polynomial 87, [83, 16, 73], ⟨247, true, (281321/1000000)⟩⟩, ⟨.polynomial 88, [16, 17, 72], ⟨126, true, (295533/1000000)⟩⟩, ⟨.polynomial 36, [80, 16, 9], ⟨357, true, (150887/500000)⟩⟩, ⟨.polynomial 38, [80, 17, 74], ⟨136, true, (72727/250000)⟩⟩]
def state39 : List Endpoint := [⟨136, true, (72727/250000)⟩, ⟨357, true, (150887/500000)⟩, ⟨126, true, (295533/1000000)⟩, ⟨247, true, (281321/1000000)⟩, ⟨18, true, (87617/200000)⟩, ⟨16, true, (157909/500000)⟩, ⟨56, true, (144933/500000)⟩, ⟨45, true, (165769/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨136, true, (72727/250000)⟩, ⟨357, true, (150887/500000)⟩, ⟨126, true, (295533/1000000)⟩, ⟨247, true, (281321/1000000)⟩, ⟨18, true, (87617/200000)⟩, ⟨16, true, (157909/500000)⟩, ⟨56, true, (144933/500000)⟩, ⟨45, true, (165769/500000)⟩, ⟨34, true, (468651/1000000)⟩, ⟨68, true, (197553/1000000)⟩, ⟨679, true, (97187/1000000)⟩, ⟨567, true, (51933/500000)⟩, ⟨36, true, (51583/200000)⟩, ⟨157, true, (105769/500000)⟩, ⟨346, true, (14717/125000)⟩, ⟨146, true, (166553/1000000)⟩, ⟨37, true, (21173/100000)⟩, ⟨367, true, (26227/250000)⟩, ⟨127, true, (26803/250000)⟩, ⟨78, true, (215267/1000000)⟩, ⟨17, true, (64909/500000)⟩, ⟨129, true, (6253/62500)⟩, ⟨568, true, (23067/200000)⟩, ⟨358, true, (126193/1000000)⟩, ⟨478, true, (316327/1000000)⟩, ⟨139, true, (12043/40000)⟩, ⟨138, true, (7317/20000)⟩, ⟨24, true, (185113/500000)⟩, ⟨135, true, (351737/500000)⟩, ⟨147, true, (33599/200000)⟩, ⟨56, false, (475573/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 29, 31, 32, 36, 37, 40, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 78, [11, 22, 41], ⟨578, true, (312201/1000000)⟩⟩, ⟨.polynomial 40, [6, 31], ⟨15, true, (169/1000)⟩⟩, ⟨.polynomial 41, [0], ⟨13, true, (169/1000)⟩⟩, ⟨.polynomial 43, [31], ⟨345, false, (148263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [44, 55, 10, 16, 44], ⟨36, false, (493629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [45, 56, 11, 17, 2, 38], ⟨136, false, (475697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [46, 57, 12, 18, 4, 34], ⟨156, true, (125289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [47, 58, 13, 19, 67, 30], ⟨568, true, (115369/1000000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (115369/1000000)⟩, ⟨156, true, (125289/500000)⟩, ⟨136, false, (475697/1000000)⟩, ⟨36, false, (493629/1000000)⟩, ⟨345, false, (148263/500000)⟩, ⟨13, true, (169/1000)⟩, ⟨15, true, (169/1000)⟩, ⟨578, true, (312201/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 9, 69, 24, 67, 33, 53], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [46, 8, 28, 70, 49, 32], ⟨357, false, (277419/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 25, 12, 66, 67, 62, 36], ⟨368, true, (2439/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [46, 40, 29, 14, 68, 63, 37], ⟨378, true, (90287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [46, 27, 12, 26, 77, 39, 76], ⟨26, true, (185011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [46, 6, 13, 64, 53, 11], ⟨56, false, (94931/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [47, 27, 64, 15, 10, 45], ⟨457, false, (135623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [5, 26, 32, 66, 67, 62, 39], ⟨468, true, (130433/1000000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (130433/1000000)⟩, ⟨457, false, (135623/500000)⟩, ⟨56, false, (94931/200000)⟩, ⟨26, true, (185011/1000000)⟩, ⟨378, true, (90287/500000)⟩, ⟨368, true, (2439/20000)⟩, ⟨357, false, (277419/500000)⟩, ⟨179, true, (115077/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 60, 33, 66, 69, 31], ⟨147, true, (2103/12500)⟩⟩, ⟨.polynomial 44, [75, 34], ⟨35, true, (352379/500000)⟩⟩, ⟨.polynomial 45, [64, 28], ⟨249, true, (697037/1000000)⟩⟩, ⟨.polynomial 46, [30, 63], ⟨135, true, (175929/250000)⟩⟩, ⟨.polynomial 80, [7, 83, 76], ⟨24, true, (371011/1000000)⟩⟩, ⟨.polynomial 49, [83, 41, 4], ⟨14, true, (195529/500000)⟩⟩, ⟨.polynomial 89, [85, 31, 6], ⟨48, true, (210493/500000)⟩⟩, ⟨.polynomial 56, [73, 11, 65], ⟨138, true, (183287/500000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (183287/500000)⟩, ⟨48, true, (210493/500000)⟩, ⟨14, true, (195529/500000)⟩, ⟨24, true, (371011/1000000)⟩, ⟨135, true, (175929/250000)⟩, ⟨249, true, (697037/1000000)⟩, ⟨35, true, (352379/500000)⟩, ⟨147, true, (2103/12500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [74, 73, 15], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 58, [40, 9, 68], ⟨148, true, (194993/500000)⟩⟩, ⟨.polynomial 59, [72, 10, 67], ⟨478, true, (316433/1000000)⟩⟩, ⟨.polynomial 60, [20, 19, 70], ⟨158, true, (458947/1000000)⟩⟩, ⟨.polynomial 61, [39, 20, 69], ⟨578, true, (62447/200000)⟩⟩, ⟨.polynomial 9, [83, 5, 81, 9, 63], ⟨358, true, (126321/1000000)⟩⟩, ⟨.polynomial 63, [36, 0, 90, 81, 70], ⟨568, true, (28853/250000)⟩⟩, ⟨.polynomial 12, [84, 76, 6, 79, 64], ⟨149, true, (116061/1000000)⟩⟩]
def state43 : List Endpoint := [⟨149, true, (116061/1000000)⟩, ⟨568, true, (28853/250000)⟩, ⟨358, true, (126321/1000000)⟩, ⟨578, true, (62447/200000)⟩, ⟨158, true, (458947/1000000)⟩, ⟨478, true, (316433/1000000)⟩, ⟨148, true, (194993/500000)⟩, ⟨139, true, (301077/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨149, true, (116061/1000000)⟩, ⟨568, true, (28853/250000)⟩, ⟨358, true, (126321/1000000)⟩, ⟨578, true, (62447/200000)⟩, ⟨158, true, (458947/1000000)⟩, ⟨478, true, (316433/1000000)⟩, ⟨148, true, (194993/500000)⟩, ⟨138, true, (183287/500000)⟩, ⟨48, true, (210493/500000)⟩, ⟨14, true, (195529/500000)⟩, ⟨24, true, (371011/1000000)⟩, ⟨135, true, (175929/250000)⟩, ⟨249, true, (697037/1000000)⟩, ⟨35, true, (352379/500000)⟩, ⟨147, true, (2103/12500)⟩, ⟨468, true, (130433/1000000)⟩, ⟨457, false, (135623/500000)⟩, ⟨56, false, (94931/200000)⟩, ⟨368, true, (2439/20000)⟩, ⟨357, false, (277419/500000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨36, false, (493629/1000000)⟩, ⟨136, true, (72727/250000)⟩, ⟨126, true, (295533/1000000)⟩, ⟨18, true, (87617/200000)⟩, ⟨56, true, (144933/500000)⟩, ⟨45, true, (165769/500000)⟩, ⟨34, true, (468651/1000000)⟩, ⟨36, true, (51583/200000)⟩, ⟨157, true, (105769/500000)⟩, ⟨127, true, (26803/250000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 27, 32, 34, 36, 38, 39, 40, 44, 45, 50, 53, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 66, [59, 29, 58, 14, 16], ⟨17, true, (130211/1000000)⟩⟩, ⟨.polynomial 67, [60, 4, 59, 6, 17], ⟨78, true, (107773/500000)⟩⟩, ⟨.polynomial 83, [25, 61, 47, 12, 32, 62, 42], ⟨267, true, (19113/200000)⟩⟩, ⟨.polynomial 84, [23, 13, 56, 12, 34, 62, 42], ⟨127, true, (107389/1000000)⟩⟩, ⟨.polynomial 69, [26, 63, 49, 31, 52, 64, 44], ⟨367, true, (105297/1000000)⟩⟩, ⟨.polynomial 85, [50, 57, 51, 16, 19, 54, 24], ⟨146, true, (33371/200000)⟩⟩, ⟨.polynomial 90, [32, 24, 53, 34, 14, 55, 44], ⟨346, true, (59081/500000)⟩⟩, ⟨.polynomial 23, [20, 52, 56, 6, 32, 55, 28], ⟨157, true, (211919/1000000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (211919/1000000)⟩, ⟨346, true, (59081/500000)⟩, ⟨146, true, (33371/200000)⟩, ⟨367, true, (105297/1000000)⟩, ⟨127, true, (107389/1000000)⟩, ⟨267, true, (19113/200000)⟩, ⟨78, true, (107773/500000)⟩, ⟨17, true, (130211/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 71, [21, 52, 57, 32, 33, 15, 41], ⟨36, true, (258491/1000000)⟩⟩, ⟨.polynomial 24, [35, 52, 67, 15, 68, 13, 46], ⟨457, true, (145797/1000000)⟩⟩, ⟨.polynomial 72, [35, 53, 66, 14, 68, 54, 47], ⟨567, true, (10397/100000)⟩⟩, ⟨.polynomial 26, [11, 8, 42, 57, 23, 56, 47], ⟨679, true, (24307/250000)⟩⟩, ⟨.polynomial 86, [38, 54, 70, 27, 71, 13, 28], ⟨68, true, (98981/500000)⟩⟩, ⟨.polynomial 91, [4, 73, 6], ⟨34, true, (469653/1000000)⟩⟩, ⟨.polynomial 30, [73, 72, 4], ⟨45, true, (331797/1000000)⟩⟩, ⟨.polynomial 33, [73, 71, 4], ⟨56, true, (28997/100000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (28997/100000)⟩, ⟨45, true, (331797/1000000)⟩, ⟨34, true, (469653/1000000)⟩, ⟨68, true, (98981/500000)⟩, ⟨679, true, (24307/250000)⟩, ⟨567, true, (10397/100000)⟩, ⟨457, true, (145797/1000000)⟩, ⟨36, true, (258491/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 76, [15, 72, 61], ⟨16, true, (316211/1000000)⟩⟩, ⟨.polynomial 77, [16, 15, 60], ⟨18, true, (438757/1000000)⟩⟩, ⟨.polynomial 87, [72, 15, 64], ⟨247, true, (56313/200000)⟩⟩, ⟨.polynomial 88, [15, 16, 64], ⟨126, true, (147977/500000)⟩⟩, ⟨.polynomial 36, [69, 15, 9], ⟨357, true, (302267/1000000)⟩⟩, ⟨.polynomial 38, [69, 16, 66], ⟨136, true, (291297/1000000)⟩⟩, ⟨.polynomial 78, [11, 23, 64], ⟨578, true, (156191/500000)⟩⟩, ⟨.polynomial 40, [6, 40], ⟨15, true, (84747/500000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (84747/500000)⟩, ⟨578, true, (156191/500000)⟩, ⟨136, true, (291297/1000000)⟩, ⟨357, true, (302267/1000000)⟩, ⟨126, true, (147977/500000)⟩, ⟨247, true, (56313/200000)⟩, ⟨18, true, (438757/1000000)⟩, ⟨16, true, (316211/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 41, [0], ⟨13, true, (84747/500000)⟩⟩, ⟨.polynomial 43, [36], ⟨345, false, (74071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [67, 75, 10, 17, 1, 60], ⟨136, false, (23777/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [68, 76, 11, 18, 3, 38], ⟨156, true, (125397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [69, 77, 12, 19, 85, 30], ⟨568, true, (115427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [67, 6, 27, 87, 70, 31], ⟨357, false, (110909/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 24, 10, 84, 85, 80, 37], ⟨368, true, (122027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 45, 27, 12, 86, 81, 38], ⟨378, true, (90441/500000)⟩⟩]
def state47 : List Endpoint := [⟨378, true, (90441/500000)⟩, ⟨368, true, (122027/1000000)⟩, ⟨357, false, (110909/200000)⟩, ⟨568, true, (115427/1000000)⟩, ⟨156, true, (125397/500000)⟩, ⟨136, false, (23777/50000)⟩, ⟨345, false, (74071/250000)⟩, ⟨13, true, (84747/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨378, true, (90441/500000)⟩, ⟨368, true, (122027/1000000)⟩, ⟨357, false, (110909/200000)⟩, ⟨568, true, (115427/1000000)⟩, ⟨156, true, (125397/500000)⟩, ⟨136, false, (23777/50000)⟩, ⟨345, false, (74071/250000)⟩, ⟨15, true, (84747/500000)⟩, ⟨136, true, (291297/1000000)⟩, ⟨357, true, (302267/1000000)⟩, ⟨126, true, (147977/500000)⟩, ⟨18, true, (438757/1000000)⟩, ⟨56, true, (28997/100000)⟩, ⟨45, true, (331797/1000000)⟩, ⟨34, true, (469653/1000000)⟩, ⟨68, true, (98981/500000)⟩, ⟨679, true, (24307/250000)⟩, ⟨567, true, (10397/100000)⟩, ⟨36, true, (258491/1000000)⟩, ⟨157, true, (211919/1000000)⟩, ⟨346, true, (59081/500000)⟩, ⟨146, true, (33371/200000)⟩, ⟨367, true, (105297/1000000)⟩, ⟨127, true, (107389/1000000)⟩, ⟨17, true, (130211/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨478, true, (316433/1000000)⟩, ⟨24, true, (371011/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 37, 42, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 21, 8, 20, 60, 27, 59], ⟨26, true, (37079/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [33, 5, 9, 48, 40, 8], ⟨56, false, (474213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [34, 21, 48, 11, 8, 32], ⟨457, false, (271183/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [5, 20, 25, 50, 51, 48, 29], ⟨468, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 47, 26, 50, 53, 25], ⟨147, true, (84177/500000)⟩⟩, ⟨.polynomial 44, [59, 27], ⟨35, true, (705147/1000000)⟩⟩, ⟨.polynomial 45, [50, 22], ⟨249, true, (348539/500000)⟩⟩, ⟨.polynomial 46, [24, 50], ⟨135, true, (35191/50000)⟩⟩]
def state48 : List Endpoint := [⟨135, true, (35191/50000)⟩, ⟨249, true, (348539/500000)⟩, ⟨35, true, (705147/1000000)⟩, ⟨147, true, (84177/500000)⟩, ⟨468, true, (13047/100000)⟩, ⟨457, false, (271183/1000000)⟩, ⟨56, false, (474213/1000000)⟩, ⟨26, true, (37079/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 80, [7, 66, 60], ⟨24, true, (74279/200000)⟩⟩, ⟨.polynomial 49, [66, 33, 4], ⟨14, true, (78313/200000)⟩⟩, ⟨.polynomial 89, [68, 25, 6], ⟨48, true, (52679/125000)⟩⟩, ⟨.polynomial 56, [57, 11, 52], ⟨138, true, (183441/500000)⟩⟩, ⟨.polynomial 58, [33, 8, 54], ⟨148, true, (15613/40000)⟩⟩, ⟨.polynomial 59, [57, 9, 53], ⟨478, true, (31647/100000)⟩⟩, ⟨.polynomial 60, [18, 17, 56], ⟨158, true, (459221/1000000)⟩⟩, ⟨.polynomial 61, [32, 18, 55], ⟨578, true, (312397/1000000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (312397/1000000)⟩, ⟨158, true, (459221/1000000)⟩, ⟨478, true, (31647/100000)⟩, ⟨148, true, (15613/40000)⟩, ⟨138, true, (183441/500000)⟩, ⟨48, true, (52679/125000)⟩, ⟨14, true, (78313/200000)⟩, ⟨24, true, (74279/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 9, [66, 4, 64, 8, 49], ⟨358, true, (1011/8000)⟩⟩, ⟨.polynomial 63, [29, 0, 72, 64, 56], ⟨568, true, (23089/200000)⟩⟩, ⟨.polynomial 66, [75, 37, 74, 13, 15], ⟨17, true, (130411/1000000)⟩⟩, ⟨.polynomial 67, [76, 3, 75, 5, 16], ⟨78, true, (13479/62500)⟩⟩, ⟨.polynomial 83, [30, 77, 63, 11, 43, 78, 58], ⟨267, true, (47843/500000)⟩⟩, ⟨.polynomial 84, [49, 12, 72, 11, 50, 78, 58], ⟨127, true, (43/400)⟩⟩, ⟨.polynomial 69, [30, 79, 65, 36, 68, 80, 60], ⟨367, true, (105469/1000000)⟩⟩, ⟨.polynomial 85, [66, 73, 67, 15, 18, 70, 25], ⟨146, true, (8349/50000)⟩⟩]
def state50 : List Endpoint := [⟨146, true, (8349/50000)⟩, ⟨367, true, (105469/1000000)⟩, ⟨127, true, (43/400)⟩, ⟨267, true, (47843/500000)⟩, ⟨78, true, (13479/62500)⟩, ⟨17, true, (130411/1000000)⟩, ⟨568, true, (23089/200000)⟩, ⟨358, true, (1011/8000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 90, [37, 25, 69, 42, 13, 71, 60], ⟨346, true, (1849/15625)⟩⟩, ⟨.polynomial 71, [19, 67, 72, 36, 37, 13, 56], ⟨36, true, (129383/500000)⟩⟩, ⟨.polynomial 24, [39, 67, 82, 13, 83, 11, 61], ⟨457, true, (29181/200000)⟩⟩, ⟨.polynomial 72, [39, 68, 81, 12, 83, 69, 62], ⟨567, true, (104017/1000000)⟩⟩, ⟨.polynomial 26, [53, 7, 57, 72, 21, 71, 62], ⟨679, true, (3039/31250)⟩⟩, ⟨.polynomial 86, [42, 69, 85, 25, 86, 11, 26], ⟨68, true, (198121/1000000)⟩⟩, ⟨.polynomial 91, [4, 88, 5], ⟨34, true, (235051/500000)⟩⟩, ⟨.polynomial 30, [88, 87, 4], ⟨45, true, (66381/200000)⟩⟩]
def state51 : List Endpoint := [⟨45, true, (66381/200000)⟩, ⟨34, true, (235051/500000)⟩, ⟨68, true, (198121/1000000)⟩, ⟨679, true, (3039/31250)⟩, ⟨567, true, (104017/1000000)⟩, ⟨457, true, (29181/200000)⟩, ⟨36, true, (129383/500000)⟩, ⟨346, true, (1849/15625)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨45, true, (66381/200000)⟩, ⟨34, true, (235051/500000)⟩, ⟨68, true, (198121/1000000)⟩, ⟨679, true, (3039/31250)⟩, ⟨567, true, (104017/1000000)⟩, ⟨36, true, (129383/500000)⟩, ⟨346, true, (1849/15625)⟩, ⟨146, true, (8349/50000)⟩, ⟨367, true, (105469/1000000)⟩, ⟨127, true, (43/400)⟩, ⟨267, true, (47843/500000)⟩, ⟨78, true, (13479/62500)⟩, ⟨17, true, (130411/1000000)⟩, ⟨568, true, (23089/200000)⟩, ⟨358, true, (1011/8000)⟩, ⟨478, true, (31647/100000)⟩, ⟨138, true, (183441/500000)⟩, ⟨24, true, (74279/200000)⟩, ⟨147, true, (84177/500000)⟩, ⟨56, false, (474213/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 23, 27, 30, 57, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 33, [46, 45, 4], ⟨56, true, (290017/1000000)⟩⟩, ⟨.polynomial 76, [13, 46, 35], ⟨16, true, (316411/1000000)⟩⟩, ⟨.polynomial 77, [14, 13, 34], ⟨18, true, (17563/40000)⟩⟩, ⟨.polynomial 87, [46, 13, 38], ⟨247, true, (140843/500000)⟩⟩, ⟨.polynomial 88, [13, 14, 38], ⟨126, true, (148093/500000)⟩⟩, ⟨.polynomial 38, [42, 13, 39], ⟨136, true, (291469/1000000)⟩⟩, ⟨.polynomial 78, [10, 19, 37], ⟨578, true, (156231/500000)⟩⟩, ⟨.polynomial 40, [5, 26], ⟨15, true, (84869/500000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (84869/500000)⟩, ⟨578, true, (156231/500000)⟩, ⟨136, true, (291469/1000000)⟩, ⟨126, true, (148093/500000)⟩, ⟨247, true, (140843/500000)⟩, ⟨18, true, (17563/40000)⟩, ⟨16, true, (316411/1000000)⟩, ⟨56, true, (290017/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 41, [0], ⟨13, true, (84869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [39, 47, 8, 14, 0, 33], ⟨136, false, (118867/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [37, 3, 21, 56, 40, 24], ⟨357, false, (277211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [37, 18, 6, 54, 55, 50, 27], ⟨368, true, (6103/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [38, 30, 21, 8, 56, 51, 28], ⟨378, true, (181019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 20, 7, 19, 63, 30, 62], ⟨26, true, (185577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 18, 22, 52, 53, 50, 29], ⟨468, true, (26097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 49, 23, 52, 55, 22], ⟨147, true, (42101/250000)⟩⟩]
def state53 : List Endpoint := [⟨147, true, (42101/250000)⟩, ⟨468, true, (26097/200000)⟩, ⟨26, true, (185577/1000000)⟩, ⟨378, true, (181019/1000000)⟩, ⟨368, true, (6103/50000)⟩, ⟨357, false, (277211/500000)⟩, ⟨136, false, (118867/250000)⟩, ⟨13, true, (84869/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [61, 24], ⟨35, true, (705319/1000000)⟩⟩, ⟨.polynomial 45, [52, 20], ⟨249, true, (348549/500000)⟩⟩, ⟨.polynomial 46, [22, 52], ⟨135, true, (703867/1000000)⟩⟩, ⟨.polynomial 80, [5, 67, 62], ⟨24, true, (371577/1000000)⟩⟩, ⟨.polynomial 49, [67, 32, 4], ⟨14, true, (78363/200000)⟩⟩, ⟨.polynomial 89, [69, 23, 6], ⟨48, true, (210803/500000)⟩⟩, ⟨.polynomial 56, [59, 9, 54], ⟨138, true, (367019/1000000)⟩⟩, ⟨.polynomial 83, [18, 70, 57, 3, 32, 71, 52], ⟨267, true, (95751/1000000)⟩⟩]
def state54 : List Endpoint := [⟨267, true, (95751/1000000)⟩, ⟨138, true, (367019/1000000)⟩, ⟨48, true, (210803/500000)⟩, ⟨14, true, (78363/200000)⟩, ⟨24, true, (371577/1000000)⟩, ⟨135, true, (703867/1000000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (705319/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨267, true, (95751/1000000)⟩, ⟨138, true, (367019/1000000)⟩, ⟨48, true, (210803/500000)⟩, ⟨14, true, (78363/200000)⟩, ⟨24, true, (371577/1000000)⟩, ⟨135, true, (703867/1000000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (705319/1000000)⟩, ⟨147, true, (42101/250000)⟩, ⟨368, true, (6103/50000)⟩, ⟨357, false, (277211/500000)⟩, ⟨136, true, (291469/1000000)⟩, ⟨18, true, (17563/40000)⟩, ⟨56, true, (290017/1000000)⟩, ⟨45, true, (66381/200000)⟩, ⟨34, true, (235051/500000)⟩, ⟨36, true, (129383/500000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25920869303/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 18, 21, 23, 24, 25, 29, 44, 45, 46, 47, 49, 50, 51, 52, 53, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 84, [18, 4, 34, 3, 19, 37, 24], ⟨127, true, (53777/500000)⟩⟩, ⟨.polynomial 69, [12, 38, 28, 16, 31, 39, 26], ⟨367, true, (52773/500000)⟩⟩, ⟨.polynomial 85, [29, 35, 30, 7, 10, 33, 12], ⟨146, true, (167033/1000000)⟩⟩, ⟨.polynomial 90, [17, 12, 32, 19, 5, 34, 26], ⟨346, true, (118411/1000000)⟩⟩, ⟨.polynomial 71, [11, 30, 35, 16, 17, 5, 24], ⟨36, true, (258891/1000000)⟩⟩, ⟨.polynomial 26, [22, 5, 24, 33, 11, 32, 27], ⟨679, true, (97259/1000000)⟩⟩, ⟨.polynomial 91, [1, 44, 2], ⟨34, true, (235151/500000)⟩⟩, ⟨.polynomial 88, [6, 7, 34], ⟨126, true, (59261/200000)⟩⟩]
def state55 : List Endpoint := [⟨126, true, (59261/200000)⟩, ⟨34, true, (235151/500000)⟩, ⟨679, true, (97259/1000000)⟩, ⟨36, true, (258891/1000000)⟩, ⟨346, true, (118411/1000000)⟩, ⟨146, true, (167033/1000000)⟩, ⟨367, true, (52773/500000)⟩, ⟨127, true, (53777/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 38, [38, 6, 35], ⟨136, true, (145773/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [30, 6, 0, 5, 49, 13, 48], ⟨26, true, (92831/500000)⟩⟩, ⟨.polynomial 45, [38, 4], ⟨249, true, (697109/1000000)⟩⟩, ⟨.polynomial 80, [1, 49, 46], ⟨24, true, (185831/500000)⟩⟩, ⟨.polynomial 83, [4, 49, 39, 0, 11, 50, 37], ⟨267, true, (47891/500000)⟩⟩, ⟨.polynomial 69, [4, 50, 40, 6, 43, 51, 38], ⟨367, true, (5279/50000)⟩⟩, ⟨.polynomial 26, [31, 1, 33, 42, 3, 41, 36], ⟨679, true, (6079/62500)⟩⟩, ⟨.polynomial 44, [51, 1], ⟨35, true, (70543/100000)⟩⟩]
def state56 : List Endpoint := [⟨35, true, (70543/100000)⟩, ⟨679, true, (6079/62500)⟩, ⟨367, true, (5279/50000)⟩, ⟨267, true, (47891/500000)⟩, ⟨24, true, (185831/500000)⟩, ⟨249, true, (697109/1000000)⟩, ⟨26, true, (92831/500000)⟩, ⟨136, true, (145773/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨35, true, (70543/100000)⟩, ⟨679, true, (6079/62500)⟩, ⟨467, true, (93/1000)⟩, ⟨134, true, (347/500)⟩]
theorem retainChecked57 : references state56 [0, 1, 44, 48] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [2, 1], ⟨249, true, (348557/500000)⟩⟩]
def state57 : List Endpoint := [⟨249, true, (348557/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-70543/100000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-348557/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (70543/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((70543/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (348557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((348557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(218597/500000)), ((31/251),(536771/1000000)), ((114509/200000),(220/251)), ((69719/125000),(220/251)), ((569819/1000000),(220/251)), ((281403/500000),(220/251)), ((115879/250000),(156699/200000)), ((160867/500000),(10756/15625)), ((43301/200000),(134121/250000)), ((84813/250000),(43113/62500)), ((197067/250000),1), ((31/251),(443773/1000000)), ((31/251),(445119/1000000)), ((97747/125000),1)]

def cutGroup0 : List Cut := [⟨0,2,true,(114509/200000)⟩, ⟨1,3,true,(69719/125000)⟩, ⟨2,12,false,(445119/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmpppmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpppmmp
