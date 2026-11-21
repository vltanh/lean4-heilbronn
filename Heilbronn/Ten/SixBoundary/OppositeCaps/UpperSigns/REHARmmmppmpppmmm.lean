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

/-! The scalar contradiction of the RE/HA route Rmmmppmpppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmm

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

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) false] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (1,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 1 8 9 true
          [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((80509147812567/125500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨189, false, (80509147812567/125500000000000)⟩, ⟨168, false, (12058710030167/25100000000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨489, false, (4324272189/6300100000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (80507055312567/125500000000000)⟩, ⟨136, false, (2941325179461/5020000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (83236923/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (167451573/252004000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨16, false, (29616111/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (89583921/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (6366795538943/31375000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpppmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (80509147812567/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((80509147812567/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,8) false (12058710030167/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 1 6 8 false
              [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((12058710030167/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25949301077/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25949301077/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (4324272189/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((4324272189/6300100000))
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
    cap_seed hs (3,1,9) false (80507055312567/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((80507055312567/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (2941325179461/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((2941325179461/5020000000000))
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
    cap_seed hs (3,4,8) false (83236923/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((83236923/251000000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((29616111/50200000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (89583921/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((89583921/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (6366795538943/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmm.Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-6366795538943/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,6,8⟩
def clause : Clause := [[(-1,[15, 568]), (-1,[56, 158]), (1,[58, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,6,8⟩
def clause : Clause := [[(-1,[124, 168]), (1,[126, 148]), (-1,[128, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,4,5,8,9⟩
def clause : Clause := [[(-1,[145, 189]), (-1,[148, 159]), (1,[149, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(-1,[146, 178]), (1,[147, 168]), (-1,[148, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,5,6,7,8⟩
def clause : Clause := [[(-1,[156, 178]), (1,[157, 168]), (-1,[158, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(-1,[156, 189]), (1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (-1,[136, 467]), (1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(1,[146, 678]), (-1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (1,[567, 14]), (-1,[157, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 7 5 1 6 8
def clause : Clause := [[(1,[156, 78]), (-1,[168, 57]), (-1,[568, 17]), (-1,[158, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 7 5 1 8 9
def clause : Clause := [[(1,[158, 79]), (-1,[189, 57]), (-1,[589, 17]), (-1,[159, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 3 5 1 6 8
def clause : Clause := [[(-1,[156, 238]), (-1,[168, 235]), (-1,[568, 123]), (1,[158, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 5 4 1 6 8
def clause : Clause := [[(-1,[146, 358]), (-1,[168, 345]), (1,[468, 135]), (-1,[148, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (-1,[46, 128]), (1,[26, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 8 3 4 5 6
def clause : Clause := [[(-1,[345, 168]), (-1,[456, 138]), (-1,[356, 148]), (1,[346, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 7 4 5 1 8
def clause : Clause := [[(-1,[145, 678]), (-1,[158, 467]), (1,[148, 567]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(1,[134, 789]), (-1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (1,0,2,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,1,6,7,8⟩
def clause : Clause := [[(1,[146, 478]), (-1,[147, 468]), (-1,[148, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(-1,[13, 168]), (-1,[16, 138]), (1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (-1,[16, 568]), (1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(1,[17, 678]), (-1,[67, 178]), (-1,[78, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 4 5 1 6 8
def clause : Clause := [[(1,[156, 48]), (-1,[168, 45]), (-1,[568, 14]), (-1,[158, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 4 7 5 1 6 8
def clause : Clause := [[(1,[156, 478]), (-1,[168, 457]), (-1,[568, 147]), (-1,[158, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(-1,[234, 168]), (-1,[348, 126]), (1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(1,[234, 789]), (-1,[348, 279]), (-1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(-1,[234]), (-1,[246]), (1,[236]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,1,6,8⟩
def clause : Clause := [[(1,[124, 468]), (-1,[246, 148]), (-1,[248, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (1,[16, 567]), (-1,[67, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(-1,[456, 167]), (1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (-1,[146, 568]), (1,[468, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(1,[37, 567]), (-1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (1,[17, 367]), (-1,[67, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (-1,[17, 467]), (1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(1,[347, 567]), (-1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (-1,[137, 467]), (1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(-1,[457, 678]), (-1,[467, 578]), (1,[478, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(1,[147, 678]), (-1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(1,[157, 678]), (-1,[567, 178]), (-1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,0,2,3,6⟩
def clause : Clause := [[(-1,[28, 368]), (1,[38, 268]), (-1,[68, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (1,[68, 378]), (-1,[78, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 0 3 5 6 7 8
def clause : Clause := [[(-1,[567, 38]), (-1,[678, 35]), (1,[578, 36]), (-1,[568, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (-1,[368, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(1,[567, 48]), (-1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 5 4 6 7 8
def clause : Clause := [[(-1,[467, 58]), (-1,[678, 45]), (1,[478, 56]), (-1,[468, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 5 6 0 3 4 8
def clause : Clause := [[(1,[34, 568]), (-1,[348, 56]), (-1,[48, 356]), (-1,[38, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 1 7 0 3 6 8
def clause : Clause := [[(-1,[36, 178]), (-1,[368, 17]), (1,[68, 137]), (-1,[38, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 1 7 0 5 6 8
def clause : Clause := [[(-1,[56, 178]), (-1,[568, 17]), (1,[68, 157]), (-1,[58, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 1 7 3 5 6 8
def clause : Clause := [[(-1,[356, 178]), (1,[568, 137]), (-1,[368, 157]), (1,[358, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 1 8 0 3 4 7
def clause : Clause := [[(1,[34, 178]), (1,[347, 18]), (-1,[47, 138]), (-1,[37, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 1 8 0 4 6 7
def clause : Clause := [[(-1,[46, 178]), (-1,[467, 18]), (1,[67, 148]), (-1,[47, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 1 8 4 5 6 7
def clause : Clause := [[(1,[456, 178]), (1,[567, 148]), (-1,[467, 158]), (-1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 8) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,8,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C78.terms (by simpa [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C79.terms (by simpa [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C80.terms (by
      have h := p.upper_area.1
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C81.terms (by
      have h := p.upper_area.2
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C82.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C83.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C83.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C84.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C84.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 32], ⟨567, false, (8957/40000)⟩⟩, ⟨.polynomial 1, [24, 71, 50], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [6, 40, 33], ⟨146, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [7, 40, 33], ⟨147, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [6, 38, 35], ⟨156, false, (18071/40000)⟩⟩, ⟨.polynomial 5, [86, 76, 83, 82, 29], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [87, 74, 85, 82, 29], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [68, 61, 66, 62, 18], ⟨127, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (18071/40000)⟩, ⟨147, false, (380989/1000000)⟩, ⟨146, false, (380989/1000000)⟩, ⟨36, false, (100899/200000)⟩, ⟨567, false, (8957/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 58, 2, 72, 31], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [90, 57, 86, 72, 24], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [1, 61, 73, 62, 26], ⟨138, true, (56463/500000)⟩⟩, ⟨.polynomial 11, [64, 58, 63, 60, 18], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [86, 72, 85, 73, 37], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [1, 54, 64, 0, 22], ⟨468, true, (103347/1000000)⟩⟩, ⟨.polynomial 14, [84, 62, 82, 63, 37], ⟨568, true, (103239/1000000)⟩⟩, ⟨.polynomial 15, [86, 0, 85, 51, 33], ⟨156, true, (231863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (231863/1000000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨468, true, (103347/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨138, true, (56463/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [94, 57, 90, 72, 29], ⟨18, true, (13823/100000)⟩⟩, ⟨.polynomial 17, [95, 57, 83, 78, 38], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 18, [79, 50, 10, 5, 28], ⟨147, true, (117507/1000000)⟩⟩, ⟨.polynomial 19, [80, 50, 75, 6, 23], ⟨126, true, (58497/200000)⟩⟩, ⟨.polynomial 20, [81, 50, 76, 1, 24], ⟨127, true, (117381/1000000)⟩⟩, ⟨.polynomial 21, [73, 53, 67, 8, 27], ⟨147, true, (13097/100000)⟩⟩, ⟨.polynomial 22, [74, 52, 11, 0, 26], ⟨137, true, (26339/250000)⟩⟩, ⟨.polynomial 23, [67, 51, 64, 58, 25], ⟨149, true, (60089/500000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (60089/500000)⟩, ⟨137, true, (26339/250000)⟩, ⟨147, true, (13097/100000)⟩, ⟨127, true, (117381/1000000)⟩, ⟨126, true, (58497/200000)⟩, ⟨147, true, (117507/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨18, true, (13823/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 54, 65, 56, 25], ⟨147, true, (159729/1000000)⟩⟩, ⟨.polynomial 25, [9, 55, 61, 57, 26], ⟨157, true, (89613/500000)⟩⟩, ⟨.polynomial 26, [10, 54, 61, 57, 28], ⟨169, true, (55013/500000)⟩⟩, ⟨.polynomial 27, [15, 59, 74, 66, 24], ⟨367, true, (3827/40000)⟩⟩, ⟨.polynomial 28, [67, 59, 14, 60, 25], ⟨678, true, (93331/1000000)⟩⟩, ⟨.polynomial 29, [98, 61, 94, 3, 28], ⟨17, true, (5653/50000)⟩⟩, ⟨.polynomial 30, [89, 62, 9, 69, 26], ⟨267, true, (96757/1000000)⟩⟩, ⟨.polynomial 31, [94, 72, 87, 82, 43], ⟨138, true, (63193/500000)⟩⟩]
def state3 : List Endpoint := [⟨138, true, (63193/500000)⟩, ⟨267, true, (96757/1000000)⟩, ⟨17, true, (5653/50000)⟩, ⟨678, true, (93331/1000000)⟩, ⟨367, true, (3827/40000)⟩, ⟨169, true, (55013/500000)⟩, ⟨157, true, (89613/500000)⟩, ⟨147, true, (159729/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [83, 68, 0, 74, 36], ⟨358, true, (25331/250000)⟩⟩, ⟨.polynomial 33, [17, 105, 65, 108, 7, 106, 32], ⟨14, true, (143303/500000)⟩⟩, ⟨.polynomial 34, [84, 99, 81, 103, 83, 4, 29], ⟨37, true, (22357/100000)⟩⟩, ⟨.polynomial 35, [66, 104, 20, 5, 71, 100, 30], ⟨78, true, (56533/250000)⟩⟩, ⟨.polynomial 36, [64, 105, 69, 6, 71, 0, 38], ⟨79, true, (47659/500000)⟩⟩, ⟨.polynomial 37, [21, 100, 68, 101, 22, 28, 39], ⟨236, true, (134129/1000000)⟩⟩, ⟨.polynomial 38, [79, 0, 6, 98, 89, 18, 47], ⟨268, true, (75323/500000)⟩⟩, ⟨.polynomial 39, [80, 101, 7, 97, 90, 21, 48], ⟨289, true, (165647/500000)⟩⟩]
def state4 : List Endpoint := [⟨289, true, (165647/500000)⟩, ⟨268, true, (75323/500000)⟩, ⟨236, true, (134129/1000000)⟩, ⟨79, true, (47659/500000)⟩, ⟨78, true, (56533/250000)⟩, ⟨37, true, (22357/100000)⟩, ⟨14, true, (143303/500000)⟩, ⟨358, true, (25331/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨289, true, (165647/500000)⟩, ⟨268, true, (75323/500000)⟩, ⟨236, true, (134129/1000000)⟩, ⟨79, true, (47659/500000)⟩, ⟨78, true, (56533/250000)⟩, ⟨37, true, (22357/100000)⟩, ⟨14, true, (143303/500000)⟩, ⟨358, true, (25331/250000)⟩, ⟨138, true, (63193/500000)⟩, ⟨267, true, (96757/1000000)⟩, ⟨17, true, (5653/50000)⟩, ⟨678, true, (93331/1000000)⟩, ⟨367, true, (3827/40000)⟩, ⟨169, true, (55013/500000)⟩, ⟨147, true, (159729/1000000)⟩, ⟨149, true, (60089/500000)⟩, ⟨137, true, (26339/250000)⟩, ⟨127, true, (117381/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨18, true, (13823/100000)⟩, ⟨156, true, (231863/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨36, false, (100899/200000)⟩, ⟨189, false, (80509147812567/125500000000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨489, false, (4324272189/6300100000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (80507055312567/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (83236923/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (167451573/252004000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨16, false, (29616111/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (89583921/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (6366795538943/31375000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 22, 23, 24, 30, 33, 38, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 65, 66, 67, 69, 70, 71, 72, 75, 76, 79, 81, 82, 83, 84, 85, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 110, 112, 113, 115, 117, 118, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 59, 74, 63, 78, 60, 43], ⟨146, true, (448/3125)⟩⟩, ⟨.polynomial 41, [75, 8, 50, 81, 20, 60, 30], ⟨68, true, (267829/1000000)⟩⟩, ⟨.polynomial 42, [1, 9, 51, 65, 56, 61, 31], ⟨468, true, (64761/500000)⟩⟩, ⟨.polynomial 43, [57, 62, 11, 59, 64, 23, 34], ⟨568, true, (3489/31250)⟩⟩, ⟨.polynomial 44, [83, 54, 79, 3, 81, 24, 42], ⟨457, true, (103129/1000000)⟩⟩, ⟨.polynomial 45, [73, 18, 69, 4, 72, 55, 37], ⟨479, true, (163393/1000000)⟩⟩, ⟨.polynomial 46, [86, 56, 65, 16, 82, 22, 29], ⟨157, true, (647/3125)⟩⟩, ⟨.polynomial 47, [87, 55, 14, 17, 28, 0, 46], ⟨137, true, (54833/500000)⟩⟩]
def state5 : List Endpoint := [⟨137, true, (54833/500000)⟩, ⟨157, true, (647/3125)⟩, ⟨479, true, (163393/1000000)⟩, ⟨457, true, (103129/1000000)⟩, ⟨568, true, (3489/31250)⟩, ⟨468, true, (64761/500000)⟩, ⟨68, true, (267829/1000000)⟩, ⟨146, true, (448/3125)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [90, 57, 77, 27, 86, 73, 35], ⟨26, true, (145511/1000000)⟩⟩, ⟨.polynomial 49, [89, 58, 68, 28, 85, 17, 34], ⟨36, true, (293457/1000000)⟩⟩, ⟨.polynomial 50, [73, 59, 66, 18, 69, 64, 35], ⟨346, true, (134447/1000000)⟩⟩, ⟨.polynomial 51, [26, 20, 29, 64, 78, 61, 46], ⟨679, true, (1519/15625)⟩⟩, ⟨.polynomial 52, [69, 23, 64, 65, 67, 62, 39], ⟨567, true, (112509/1000000)⟩⟩, ⟨.polynomial 53, [67, 71, 21, 7, 74, 60, 44], ⟨789, true, (13383/125000)⟩⟩, ⟨.polynomial 54, [83, 0, 67, 14, 82, 60, 40], ⟨267, true, (97197/1000000)⟩⟩, ⟨.polynomial 55, [58, 5, 74], ⟨56, false, (245019/500000)⟩⟩]
def state6 : List Endpoint := [⟨56, false, (245019/500000)⟩, ⟨267, true, (97197/1000000)⟩, ⟨789, true, (13383/125000)⟩, ⟨567, true, (112509/1000000)⟩, ⟨679, true, (1519/15625)⟩, ⟨346, true, (134447/1000000)⟩, ⟨36, true, (293457/1000000)⟩, ⟨26, true, (145511/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [93, 91, 11], ⟨45, true, (289129/1000000)⟩⟩, ⟨.polynomial 57, [94, 27, 31], ⟨14, true, (365789/1000000)⟩⟩, ⟨.polynomial 58, [96, 16, 15], ⟨48, true, (490351/1000000)⟩⟩, ⟨.polynomial 59, [96, 22, 13], ⟨49, true, (351711/1000000)⟩⟩, ⟨.polynomial 60, [95, 92, 7], ⟨56, true, (298509/1000000)⟩⟩, ⟨.polynomial 61, [31, 93, 71], ⟨16, true, (14953/50000)⟩⟩, ⟨.polynomial 62, [24, 88, 81], ⟨235, true, (320129/1000000)⟩⟩, ⟨.polynomial 63, [92, 8, 76], ⟨247, true, (283197/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (283197/1000000)⟩, ⟨235, true, (320129/1000000)⟩, ⟨16, true, (14953/50000)⟩, ⟨56, true, (298509/1000000)⟩, ⟨49, true, (351711/1000000)⟩, ⟨48, true, (490351/1000000)⟩, ⟨14, true, (365789/1000000)⟩, ⟨45, true, (289129/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [90, 25, 20], ⟨258, true, (177647/500000)⟩⟩, ⟨.polynomial 65, [42, 10, 75], ⟨126, true, (153789/500000)⟩⟩, ⟨.polynomial 66, [57, 56, 80], ⟨138, false, (128529/250000)⟩⟩, ⟨.polynomial 67, [16, 39, 80], ⟨347, true, (161561/500000)⟩⟩, ⟨.polynomial 68, [87, 40, 15], ⟨357, true, (4706/15625)⟩⟩, ⟨.polynomial 69, [21, 41, 79], ⟨136, true, (298341/1000000)⟩⟩, ⟨.polynomial 70, [22, 88, 77], ⟨139, true, (147833/500000)⟩⟩, ⟨.polynomial 71, [30, 58, 28], ⟨168, false, (480107/1000000)⟩⟩]
def state8 : List Endpoint := [⟨168, false, (480107/1000000)⟩, ⟨139, true, (147833/500000)⟩, ⟨136, true, (298341/1000000)⟩, ⟨357, true, (4706/15625)⟩, ⟨347, true, (161561/500000)⟩, ⟨138, false, (128529/250000)⟩, ⟨126, true, (153789/500000)⟩, ⟨258, true, (177647/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [85, 29, 43], ⟨478, true, (315853/1000000)⟩⟩, ⟨.polynomial 73, [20, 29, 44], ⟨578, true, (19843/62500)⟩⟩, ⟨.polynomial 74, [84, 82, 45], ⟨168, true, (279331/1000000)⟩⟩, ⟨.polynomial 75, [13, 3], ⟨18, true, (158707/1000000)⟩⟩, ⟨.polynomial 76, [14, 20], ⟨15, true, (38951/250000)⟩⟩, ⟨.polynomial 77, [14, 73], ⟨234, true, (15119/125000)⟩⟩, ⟨.polynomial 78, [0], ⟨123, true, (15119/125000)⟩⟩, ⟨.polynomial 79, [2], ⟨13, true, (38951/250000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (38951/250000)⟩, ⟨123, true, (15119/125000)⟩, ⟨234, true, (15119/125000)⟩, ⟨15, true, (38951/250000)⟩, ⟨18, true, (158707/1000000)⟩, ⟨168, true, (279331/1000000)⟩, ⟨578, true, (19843/62500)⟩, ⟨478, true, (315853/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨13, true, (38951/250000)⟩, ⟨123, true, (15119/125000)⟩, ⟨15, true, (38951/250000)⟩, ⟨18, true, (158707/1000000)⟩, ⟨168, true, (279331/1000000)⟩, ⟨578, true, (19843/62500)⟩, ⟨478, true, (315853/1000000)⟩, ⟨139, true, (147833/500000)⟩, ⟨136, true, (298341/1000000)⟩, ⟨357, true, (4706/15625)⟩, ⟨347, true, (161561/500000)⟩, ⟨138, false, (128529/250000)⟩, ⟨126, true, (153789/500000)⟩, ⟨258, true, (177647/500000)⟩, ⟨247, true, (283197/1000000)⟩, ⟨235, true, (320129/1000000)⟩, ⟨16, true, (14953/50000)⟩, ⟨56, true, (298509/1000000)⟩, ⟨49, true, (351711/1000000)⟩, ⟨48, true, (490351/1000000)⟩, ⟨14, true, (365789/1000000)⟩, ⟨45, true, (289129/1000000)⟩, ⟨56, false, (245019/500000)⟩, ⟨267, true, (97197/1000000)⟩, ⟨567, true, (112509/1000000)⟩, ⟨679, true, (1519/15625)⟩, ⟨346, true, (134447/1000000)⟩, ⟨36, true, (293457/1000000)⟩, ⟨26, true, (145511/1000000)⟩, ⟨137, true, (54833/500000)⟩, ⟨157, true, (647/3125)⟩, ⟨568, true, (3489/31250)⟩, ⟨68, true, (267829/1000000)⟩, ⟨268, true, (75323/500000)⟩, ⟨78, true, (56533/250000)⟩, ⟨37, true, (22357/100000)⟩, ⟨358, true, (25331/250000)⟩, ⟨138, true, (63193/500000)⟩, ⟨17, true, (5653/50000)⟩, ⟨367, true, (3827/40000)⟩, ⟨147, true, (159729/1000000)⟩, ⟨127, true, (117381/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (80509147812567/125500000000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨489, false, (4324272189/6300100000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (80507055312567/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (89583921/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 38, 41, 44, 45, 47, 48, 50, 52, 54, 57, 58, 61, 62, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113, 115, 117, 118, 121, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 80, [77], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 81, [76], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [63, 84, 91, 30, 20, 83], ⟨469, true, (140943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 77, 20, 30, 63], ⟨36, false, (242493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [64, 78, 21, 31, 63, 61], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [65, 79, 22, 32, 48, 61], ⟨68, false, (225941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, true⟩, [66, 80, 23, 33, 68, 61], ⟨236, false, (113629/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [67, 81, 24, 34, 7, 57], ⟨136, false, (234227/500000)⟩⟩]
def state10 : List Endpoint := [⟨136, false, (234227/500000)⟩, ⟨236, false, (113629/250000)⟩, ⟨68, false, (225941/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (242493/500000)⟩, ⟨469, true, (140943/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 82, 25, 35, 27, 84, 78], ⟨468, true, (3379/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [69, 83, 26, 36, 12, 46, 55], ⟨168, false, (395931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 84, 27, 37, 96, 17, 76], ⟨169, true, (81011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 20, 98, 46, 97, 18, 77], ⟨179, true, (114503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, false⟩, [70, 3, 44, 101, 32, 81], ⟨146, true, (37843/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,8, false⟩, [35, 37, 98, 100, 57, 26, 46], ⟨278, true, (160071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,1, false⟩, [70, 45, 46, 31, 16, 81], ⟨156, true, (256203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [71, 20, 49, 102, 71], ⟨78, false, (466007/1000000)⟩⟩]
def state11 : List Endpoint := [⟨78, false, (466007/1000000)⟩, ⟨156, true, (256203/1000000)⟩, ⟨278, true, (160071/1000000)⟩, ⟨146, true, (37843/250000)⟩, ⟨179, true, (114503/1000000)⟩, ⟨169, true, (81011/500000)⟩, ⟨168, false, (395931/1000000)⟩, ⟨468, true, (3379/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [11, 81, 101, 54, 37, 88, 87], ⟨457, true, (64363/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [71, 4, 29, 99, 69, 59], ⟨269, false, (621809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 5, 30, 100, 102, 94, 55], ⟨368, true, (48271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 59, 60, 33, 103, 95, 56], ⟨378, true, (103787/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 45, 99, 43, 110, 36, 106], ⟨17, true, (123819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [72, 8, 29, 47, 19, 20], ⟨456, false, (50461/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [73, 62, 51, 32, 20, 21], ⟨457, false, (133857/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [73, 8, 31, 97, 99, 93, 92], ⟨468, true, (4899/31250)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (4899/31250)⟩, ⟨457, false, (133857/500000)⟩, ⟨456, false, (50461/250000)⟩, ⟨17, true, (123819/1000000)⟩, ⟨378, true, (103787/1000000)⟩, ⟨368, true, (48271/500000)⟩, ⟨269, false, (621809/1000000)⟩, ⟨457, true, (64363/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (4899/31250)⟩, ⟨457, false, (133857/500000)⟩, ⟨456, false, (50461/250000)⟩, ⟨17, true, (123819/1000000)⟩, ⟨378, true, (103787/1000000)⟩, ⟨368, true, (48271/500000)⟩, ⟨457, true, (64363/500000)⟩, ⟨78, false, (466007/1000000)⟩, ⟨278, true, (160071/1000000)⟩, ⟨146, true, (37843/250000)⟩, ⟨179, true, (114503/1000000)⟩, ⟨169, true, (81011/500000)⟩, ⟨168, false, (395931/1000000)⟩, ⟨136, false, (234227/500000)⟩, ⟨236, false, (113629/250000)⟩, ⟨68, false, (225941/500000)⟩, ⟨36, false, (242493/500000)⟩, ⟨469, true, (140943/1000000)⟩, ⟨13, true, (38951/250000)⟩, ⟨123, true, (15119/125000)⟩, ⟨15, true, (38951/250000)⟩, ⟨168, true, (279331/1000000)⟩, ⟨478, true, (315853/1000000)⟩, ⟨347, true, (161561/500000)⟩, ⟨138, false, (128529/250000)⟩, ⟨247, true, (283197/1000000)⟩, ⟨235, true, (320129/1000000)⟩, ⟨56, true, (298509/1000000)⟩, ⟨567, true, (112509/1000000)⟩, ⟨679, true, (1519/15625)⟩, ⟨346, true, (134447/1000000)⟩, ⟨137, true, (54833/500000)⟩, ⟨157, true, (647/3125)⟩, ⟨568, true, (3489/31250)⟩, ⟨358, true, (25331/250000)⟩, ⟨138, true, (63193/500000)⟩, ⟨367, true, (3827/40000)⟩, ⟨189, false, (80509147812567/125500000000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨489, false, (4324272189/6300100000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (80507055312567/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 24, 25, 26, 28, 30, 34, 35, 38, 39, 41, 48, 49, 50, 53, 54, 55, 60, 61, 63, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 84, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 52, 36, 31, 62, 9], ⟨147, true, (173213/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [42, 11, 60, 32, 6, 22, 51], ⟨678, true, (24129/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,1, true⟩, [42, 23, 2, 11, 42], ⟨146, false, (31689/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [43, 54, 25, 2, 65, 38], ⟨137, true, (114787/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [44, 55, 26, 3, 44], ⟨478, false, (60847/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [0, 3, 5, 59, 30, 13], ⟨267, true, (100771/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 4,1, false⟩, [1, 4, 6, 60, 5, 61], ⟨146, true, (94187/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,1, false⟩, [2, 5, 7, 61, 65, 39, 60], ⟨156, true, (129701/500000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (129701/500000)⟩, ⟨146, true, (94187/500000)⟩, ⟨267, true, (100771/1000000)⟩, ⟨478, false, (60847/125000)⟩, ⟨137, true, (114787/1000000)⟩, ⟨146, false, (31689/100000)⟩, ⟨678, true, (24129/200000)⟩, ⟨147, true, (173213/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [47, 58, 25, 8, 31, 12, 67], ⟨367, true, (63197/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [47, 30, 42, 1, 29, 56], ⟨56, false, (439377/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [48, 31, 43, 2, 36, 29, 78], ⟨236, true, (43451/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [49, 32, 44, 3, 49], ⟨156, false, (108199/250000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 4,1, false⟩, [24, 10, 63, 64, 5, 67], ⟨147, true, (10363/50000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 8,9, true⟩, [25, 11, 64, 65, 50, 63], ⟨789, false, (39787/125000)⟩⟩, ⟨.polynomial 82, [83, 5], ⟨35, true, (181561/250000)⟩⟩, ⟨.polynomial 83, [69, 44], ⟨249, true, (348533/500000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (348533/500000)⟩, ⟨35, true, (181561/250000)⟩, ⟨789, false, (39787/125000)⟩, ⟨147, true, (10363/50000)⟩, ⟨156, false, (108199/250000)⟩, ⟨236, true, (43451/250000)⟩, ⟨56, false, (439377/1000000)⟩, ⟨367, true, (63197/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [44, 68], ⟨135, true, (712359/1000000)⟩⟩, ⟨.polynomial 0, [45, 69], ⟨158, true, (712359/1000000)⟩⟩, ⟨.polynomial 85, [89, 88, 24], ⟨45, true, (157363/500000)⟩⟩, ⟨.polynomial 86, [90, 22, 6], ⟨14, true, (424079/1000000)⟩⟩, ⟨.polynomial 87, [23, 89, 72], ⟨16, true, (309819/1000000)⟩⟩, ⟨.polynomial 88, [10, 86, 81], ⟨235, true, (89951/250000)⟩⟩, ⟨.polynomial 89, [67, 88, 15], ⟨126, false, (595121/1000000)⟩⟩, ⟨.polynomial 90, [89, 17, 77], ⟨247, true, (286771/1000000)⟩⟩]
def state15 : List Endpoint := [⟨247, true, (286771/1000000)⟩, ⟨126, false, (595121/1000000)⟩, ⟨235, true, (89951/250000)⟩, ⟨16, true, (309819/1000000)⟩, ⟨14, true, (424079/1000000)⟩, ⟨45, true, (157363/500000)⟩, ⟨158, true, (712359/1000000)⟩, ⟨135, true, (712359/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 91, [54, 15, 78], ⟨347, true, (353841/1000000)⟩⟩, ⟨.polynomial 92, [21, 16, 77], ⟨136, true, (334181/1000000)⟩⟩, ⟨.polynomial 3, [66, 13, 77], ⟨478, false, (452729/1000000)⟩⟩, ⟨.polynomial 93, [81, 27, 25], ⟨478, true, (370413/1000000)⟩⟩, ⟨.polynomial 93, [1, 82, 26], ⟨468, false, (59771/250000)⟩⟩, ⟨.polynomial 93, [2, 83, 29], ⟨678, false, (202961/1000000)⟩⟩, ⟨.polynomial 94, [58, 63, 28], ⟨578, true, (172401/500000)⟩⟩, ⟨.polynomial 95, [83, 82, 29], ⟨168, true, (61329/200000)⟩⟩]
def state16 : List Endpoint := [⟨168, true, (61329/200000)⟩, ⟨578, true, (172401/500000)⟩, ⟨678, false, (202961/1000000)⟩, ⟨468, false, (59771/250000)⟩, ⟨478, true, (370413/1000000)⟩, ⟨478, false, (452729/1000000)⟩, ⟨136, true, (334181/1000000)⟩, ⟨347, true, (353841/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [105, 15, 50, 10, 81], ⟨123, true, (69771/500000)⟩⟩, ⟨.polynomial 9, [106, 67, 18, 101, 79], ⟨38, true, (102211/1000000)⟩⟩, ⟨.polynomial 10, [1, 95, 102, 96, 58], ⟨234, true, (150781/1000000)⟩⟩, ⟨.polynomial 13, [78, 6, 96, 28, 90], ⟨346, false, (276711/1000000)⟩⟩, ⟨.polynomial 96, [23, 36, 91, 90, 9], ⟨146, true, (21433/100000)⟩⟩, ⟨.polynomial 97, [55, 5, 16, 72, 50], ⟨18, true, (92787/500000)⟩⟩, ⟨.polynomial 98, [5, 93, 105, 73, 81], ⟨128, true, (210559/1000000)⟩⟩, ⟨.polynomial 19, [106, 7, 0, 2, 79], ⟨126, true, (85639/250000)⟩⟩]
def state17 : List Endpoint := [⟨126, true, (85639/250000)⟩, ⟨128, true, (210559/1000000)⟩, ⟨18, true, (92787/500000)⟩, ⟨146, true, (21433/100000)⟩, ⟨346, false, (276711/1000000)⟩, ⟨234, true, (150781/1000000)⟩, ⟨38, true, (102211/1000000)⟩, ⟨123, true, (69771/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨126, true, (85639/250000)⟩, ⟨128, true, (210559/1000000)⟩, ⟨18, true, (92787/500000)⟩, ⟨146, true, (21433/100000)⟩, ⟨346, false, (276711/1000000)⟩, ⟨234, true, (150781/1000000)⟩, ⟨38, true, (102211/1000000)⟩, ⟨123, true, (69771/500000)⟩, ⟨168, true, (61329/200000)⟩, ⟨578, true, (172401/500000)⟩, ⟨678, false, (202961/1000000)⟩, ⟨478, true, (370413/1000000)⟩, ⟨478, false, (452729/1000000)⟩, ⟨136, true, (334181/1000000)⟩, ⟨347, true, (353841/1000000)⟩, ⟨247, true, (286771/1000000)⟩, ⟨126, false, (595121/1000000)⟩, ⟨235, true, (89951/250000)⟩, ⟨16, true, (309819/1000000)⟩, ⟨14, true, (424079/1000000)⟩, ⟨45, true, (157363/500000)⟩, ⟨158, true, (712359/1000000)⟩, ⟨249, true, (348533/500000)⟩, ⟨35, true, (181561/250000)⟩, ⟨789, false, (39787/125000)⟩, ⟨147, true, (10363/50000)⟩, ⟨156, false, (108199/250000)⟩, ⟨56, false, (439377/1000000)⟩, ⟨146, false, (31689/100000)⟩, ⟨468, true, (4899/31250)⟩, ⟨457, false, (133857/500000)⟩, ⟨456, false, (50461/250000)⟩, ⟨378, true, (103787/1000000)⟩, ⟨368, true, (48271/500000)⟩, ⟨78, false, (466007/1000000)⟩, ⟨169, true, (81011/500000)⟩, ⟨168, false, (395931/1000000)⟩, ⟨136, false, (234227/500000)⟩, ⟨236, false, (113629/250000)⟩, ⟨68, false, (225941/500000)⟩, ⟨36, false, (242493/500000)⟩, ⟨56, true, (298509/1000000)⟩, ⟨346, true, (134447/1000000)⟩, ⟨568, true, (3489/31250)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 37, 40, 41, 42, 44, 45, 47, 51, 52, 53, 54, 55, 56, 67, 70, 73, 78, 80, 82, 83, 84, 85, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [67, 53, 1, 25, 45], ⟨127, true, (14367/100000)⟩⟩, ⟨.polynomial 24, [4, 54, 57, 55, 37], ⟨147, true, (213357/1000000)⟩⟩, ⟨.polynomial 99, [43, 10, 20, 45, 41], ⟨156, true, (139557/500000)⟩⟩, ⟨.polynomial 100, [69, 57, 3, 58, 31], ⟨267, true, (5113/40000)⟩⟩, ⟨.polynomial 27, [46, 58, 17, 59, 32], ⟨367, true, (137531/1000000)⟩⟩, ⟨.polynomial 101, [66, 13, 38, 2, 42], ⟨568, true, (59199/500000)⟩⟩, ⟨.polynomial 28, [61, 14, 35, 60, 34], ⟨678, true, (136001/1000000)⟩⟩, ⟨.polynomial 102, [78, 16, 77, 18, 37], ⟨78, true, (49691/200000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (49691/200000)⟩, ⟨678, true, (136001/1000000)⟩, ⟨568, true, (59199/500000)⟩, ⟨367, true, (137531/1000000)⟩, ⟨267, true, (5113/40000)⟩, ⟨156, true, (139557/500000)⟩, ⟨147, true, (213357/1000000)⟩, ⟨127, true, (14367/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [79, 17, 78, 19, 42], ⟨457, true, (142733/1000000)⟩⟩, ⟨.polynomial 103, [78, 62, 1, 63, 19], ⟨17, true, (7823/50000)⟩⟩, ⟨.polynomial 104, [24, 63, 42, 8, 22], ⟨137, true, (121597/1000000)⟩⟩, ⟨.polynomial 31, [79, 67, 12, 73, 59], ⟨138, true, (63731/500000)⟩⟩, ⟨.polynomial 32, [74, 33, 0, 69, 57], ⟨358, true, (25931/250000)⟩⟩, ⟨.polynomial 105, [21, 33, 7, 32, 34, 85, 64], ⟨156, true, (282831/1000000)⟩⟩, ⟨.polynomial 35, [22, 84, 8, 4, 35, 83, 40], ⟨78, true, (261767/1000000)⟩⟩, ⟨.polynomial 37, [1, 83, 23, 32, 9, 22, 59], ⟨236, true, (581/3125)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (581/3125)⟩, ⟨78, true, (261767/1000000)⟩, ⟨156, true, (282831/1000000)⟩, ⟨358, true, (25931/250000)⟩, ⟨138, true, (63731/500000)⟩, ⟨137, true, (121597/1000000)⟩, ⟨17, true, (7823/50000)⟩, ⟨457, true, (142733/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 41, [34, 3, 24, 39, 18, 77, 62], ⟨68, true, (310433/1000000)⟩⟩, ⟨.polynomial 106, [90, 46, 85, 89, 23, 83, 21], ⟨28, true, (14787/125000)⟩⟩, ⟨.polynomial 107, [26, 9, 12, 16, 39, 73, 30], ⟨156, true, (298807/1000000)⟩⟩, ⟨.polynomial 43, [75, 80, 7, 77, 81, 0, 66], ⟨568, true, (23773/200000)⟩⟩, ⟨.polynomial 108, [25, 28, 82, 20, 88, 23, 57], ⟨248, true, (41851/200000)⟩⟩, ⟨.polynomial 45, [36, 56, 85, 24, 43, 75, 37], ⟨479, true, (110249/500000)⟩⟩, ⟨.polynomial 46, [45, 76, 83, 12, 63, 11, 62], ⟨157, true, (61027/250000)⟩⟩, ⟨.polynomial 47, [46, 76, 10, 13, 29, 0, 73], ⟨137, true, (124039/1000000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (124039/1000000)⟩, ⟨157, true, (61027/250000)⟩, ⟨479, true, (110249/500000)⟩, ⟨248, true, (41851/200000)⟩, ⟨568, true, (23773/200000)⟩, ⟨156, true, (298807/1000000)⟩, ⟨28, true, (14787/125000)⟩, ⟨68, true, (310433/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨137, true, (124039/1000000)⟩, ⟨479, true, (110249/500000)⟩, ⟨248, true, (41851/200000)⟩, ⟨568, true, (23773/200000)⟩, ⟨156, true, (298807/1000000)⟩, ⟨28, true, (14787/125000)⟩, ⟨68, true, (310433/1000000)⟩, ⟨236, true, (581/3125)⟩, ⟨78, true, (261767/1000000)⟩, ⟨138, true, (63731/500000)⟩, ⟨17, true, (7823/50000)⟩, ⟨678, true, (136001/1000000)⟩, ⟨367, true, (137531/1000000)⟩, ⟨267, true, (5113/40000)⟩, ⟨147, true, (213357/1000000)⟩, ⟨127, true, (14367/100000)⟩, ⟨18, true, (92787/500000)⟩, ⟨146, true, (21433/100000)⟩, ⟨346, false, (276711/1000000)⟩, ⟨38, true, (102211/1000000)⟩, ⟨168, true, (61329/200000)⟩, ⟨45, true, (157363/500000)⟩, ⟨158, true, (712359/1000000)⟩, ⟨35, true, (181561/250000)⟩, ⟨789, false, (39787/125000)⟩, ⟨56, false, (439377/1000000)⟩, ⟨468, true, (4899/31250)⟩, ⟨456, false, (50461/250000)⟩, ⟨168, false, (395931/1000000)⟩, ⟨236, false, (113629/250000)⟩, ⟨68, false, (225941/500000)⟩, ⟨56, true, (298509/1000000)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 17, 19, 20, 22, 23, 26, 27, 28, 30, 32, 44, 45, 47, 48, 51, 53, 55, 60, 62, 63, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [23, 20, 48, 16, 31, 9, 32], ⟨36, true, (168739/500000)⟩⟩, ⟨.polynomial 50, [51, 21, 46, 10, 49, 44, 33], ⟨346, true, (138713/1000000)⟩⟩, ⟨.polynomial 52, [48, 13, 24, 44, 46, 43, 35], ⟨567, true, (4871/40000)⟩⟩, ⟨.polynomial 109, [24, 14, 60, 29, 61, 6, 33], ⟨457, true, (18931/125000)⟩⟩, ⟨.polynomial 110, [53, 55, 6, 51, 59, 5, 28], ⟨234, true, (76369/500000)⟩⟩, ⟨.polynomial 55, [4, 36, 53], ⟨35, true, (728987/1000000)⟩⟩, ⟨.polynomial 111, [65, 31, 33], ⟨45, false, (548221/1000000)⟩⟩, ⟨.polynomial 56, [65, 64, 3], ⟨45, true, (42181/125000)⟩⟩]
def state21 : List Endpoint := [⟨45, true, (42181/125000)⟩, ⟨45, false, (548221/1000000)⟩, ⟨35, true, (728987/1000000)⟩, ⟨234, true, (76369/500000)⟩, ⟨457, true, (18931/125000)⟩, ⟨567, true, (4871/40000)⟩, ⟨346, true, (138713/1000000)⟩, ⟨36, true, (168739/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [66, 18, 22], ⟨14, true, (462817/1000000)⟩⟩, ⟨.polynomial 60, [66, 65, 6], ⟨56, true, (12311/40000)⟩⟩, ⟨.polynomial 112, [0, 16, 13], ⟨58, true, (737073/1000000)⟩⟩, ⟨.polynomial 61, [21, 67, 52], ⟨16, true, (17123/50000)⟩⟩, ⟨.polynomial 113, [0, 18, 40], ⟨18, true, (128481/500000)⟩⟩, ⟨.polynomial 114, [42, 66, 31], ⟨234, false, (638227/1000000)⟩⟩, ⟨.polynomial 62, [21, 66, 62], ⟨235, true, (4649/12500)⟩⟩, ⟨.polynomial 63, [68, 28, 57], ⟨247, true, (12553/40000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (12553/40000)⟩, ⟨235, true, (4649/12500)⟩, ⟨234, false, (638227/1000000)⟩, ⟨18, true, (128481/500000)⟩, ⟨16, true, (17123/50000)⟩, ⟨58, true, (737073/1000000)⟩, ⟨56, true, (12311/40000)⟩, ⟨14, true, (462817/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [31, 29, 57], ⟨126, true, (72899/200000)⟩⟩, ⟨.polynomial 67, [15, 29, 59], ⟨347, true, (92311/250000)⟩⟩, ⟨.polynomial 69, [18, 30, 59], ⟨136, true, (35457/100000)⟩⟩, ⟨.polynomial 115, [33, 52, 59], ⟨478, false, (55829/125000)⟩⟩, ⟨.polynomial 72, [62, 46, 31], ⟨478, true, (385769/1000000)⟩⟩, ⟨.polynomial 73, [18, 24, 32], ⟨578, true, (376641/1000000)⟩⟩, ⟨.polynomial 74, [63, 62, 33], ⟨168, true, (322001/1000000)⟩⟩, ⟨.polynomial 116, [14, 16], ⟨15, true, (42959/200000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (42959/200000)⟩, ⟨168, true, (322001/1000000)⟩, ⟨578, true, (376641/1000000)⟩, ⟨478, true, (385769/1000000)⟩, ⟨478, false, (55829/125000)⟩, ⟨136, true, (35457/100000)⟩, ⟨347, true, (92311/250000)⟩, ⟨126, true, (72899/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [19], ⟨123, true, (76369/500000)⟩⟩, ⟨.polynomial 79, [1], ⟨13, true, (42959/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 74, 16, 25, 65], ⟨36, false, (11893/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [66, 75, 17, 26, 46, 64], ⟨68, false, (439829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [67, 76, 18, 27, 2, 62], ⟨136, false, (452929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [68, 77, 19, 28, 16, 38, 61], ⟨168, false, (375083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [67, 8, 38, 87, 67], ⟨78, false, (203427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [68, 9, 39, 88, 23, 75], ⟨457, true, (154873/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (154873/1000000)⟩, ⟨78, false, (203427/500000)⟩, ⟨168, false, (375083/1000000)⟩, ⟨136, false, (452929/1000000)⟩, ⟨68, false, (439829/1000000)⟩, ⟨36, false, (11893/25000)⟩, ⟨13, true, (42959/200000)⟩, ⟨123, true, (76369/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨457, true, (154873/1000000)⟩, ⟨78, false, (203427/500000)⟩, ⟨168, false, (375083/1000000)⟩, ⟨136, false, (452929/1000000)⟩, ⟨68, false, (439829/1000000)⟩, ⟨36, false, (11893/25000)⟩, ⟨13, true, (42959/200000)⟩, ⟨123, true, (76369/500000)⟩, ⟨15, true, (42959/200000)⟩, ⟨168, true, (322001/1000000)⟩, ⟨578, true, (376641/1000000)⟩, ⟨478, true, (385769/1000000)⟩, ⟨478, false, (55829/125000)⟩, ⟨136, true, (35457/100000)⟩, ⟨347, true, (92311/250000)⟩, ⟨126, true, (72899/200000)⟩, ⟨247, true, (12553/40000)⟩, ⟨235, true, (4649/12500)⟩, ⟨234, false, (638227/1000000)⟩, ⟨18, true, (128481/500000)⟩, ⟨16, true, (17123/50000)⟩, ⟨58, true, (737073/1000000)⟩, ⟨56, true, (12311/40000)⟩, ⟨35, true, (728987/1000000)⟩, ⟨137, true, (124039/1000000)⟩, ⟨568, true, (23773/200000)⟩, ⟨156, true, (298807/1000000)⟩, ⟨28, true, (14787/125000)⟩, ⟨138, true, (63731/500000)⟩, ⟨678, true, (136001/1000000)⟩, ⟨367, true, (137531/1000000)⟩, ⟨147, true, (213357/1000000)⟩, ⟨127, true, (14367/100000)⟩, ⟨146, true, (21433/100000)⟩, ⟨38, true, (102211/1000000)⟩, ⟨468, true, (4899/31250)⟩, ⟨158, false, (25949301077/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 32, 35, 36, 37, 41, 43, 44, 46, 47, 49, 51, 58, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 33, 15, 52, 54, 50, 28], ⟨368, true, (6041/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [40, 32, 33, 17, 55, 51, 29], ⟨378, true, (52669/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,1, true⟩, [39, 11, 37, 35, 39], ⟨146, false, (13711/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,8, false⟩, [40, 12, 38, 36, 40], ⟨468, false, (108329/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [41, 47, 15, 35, 42, 54], ⟨347, false, (493537/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,1, true⟩, [42, 48, 16, 36, 42], ⟨147, false, (13711/50000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,4, true⟩, [18, 35, 41, 51, 1, 56], ⟨346, false, (110561/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 4,1, false⟩, [19, 36, 42, 52, 38, 53], ⟨146, true, (54849/250000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (54849/250000)⟩, ⟨346, false, (110561/500000)⟩, ⟨147, false, (13711/50000)⟩, ⟨347, false, (493537/1000000)⟩, ⟨468, false, (108329/500000)⟩, ⟨146, false, (13711/50000)⟩, ⟨378, true, (52669/500000)⟩, ⟨368, true, (6041/62500)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 5,7, false⟩, [20, 37, 43, 53, 8, 18], ⟨567, true, (25117/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [45, 18, 34, 35, 32, 15, 43], ⟨36, true, (363453/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,8, false⟩, [46, 19, 35, 36, 31, 29], ⟨68, true, (81297/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [47, 20, 36, 37, 28, 18, 65], ⟨236, true, (42129/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [48, 21, 37, 38, 48], ⟨156, false, (382909/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 3,4, true⟩, [15, 42, 56, 57, 51, 6, 63], ⟨347, false, (473617/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 3,6, true⟩, [16, 43, 57, 58, 17, 13], ⟨367, false, (204361/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 4,1, false⟩, [17, 44, 58, 59, 7, 61], ⟨147, true, (28309/125000)⟩⟩]
def state26 : List Endpoint := [⟨147, true, (28309/125000)⟩, ⟨367, false, (204361/1000000)⟩, ⟨347, false, (473617/1000000)⟩, ⟨156, false, (382909/1000000)⟩, ⟨236, true, (42129/200000)⟩, ⟨68, true, (81297/250000)⟩, ⟨36, true, (363453/1000000)⟩, ⟨567, true, (25117/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(1,8,6), 7, 4,8, false⟩, [18, 45, 59, 60, 53, 12], ⟨478, false, (108327/250000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 5,6, false⟩, [19, 46, 60, 61, 4, 42], ⟨567, false, (163557/1000000)⟩⟩, ⟨.polynomial 1, [8, 40, 67], ⟨35, true, (191057/250000)⟩⟩, ⟨.polynomial 85, [76, 75, 19], ⟨45, true, (340873/1000000)⟩⟩, ⟨.polynomial 117, [76, 75, 11], ⟨56, true, (62317/200000)⟩⟩, ⟨.polynomial 118, [0, 10, 46], ⟨58, true, (377819/500000)⟩⟩, ⟨.polynomial 88, [10, 73, 71], ⟨235, true, (79329/200000)⟩⟩, ⟨.polynomial 89, [62, 75, 15], ⟨126, false, (564099/1000000)⟩⟩]
def state27 : List Endpoint := [⟨126, false, (564099/1000000)⟩, ⟨235, true, (79329/200000)⟩, ⟨58, true, (377819/500000)⟩, ⟨56, true, (62317/200000)⟩, ⟨45, true, (340873/1000000)⟩, ⟨35, true, (191057/250000)⟩, ⟨567, false, (163557/1000000)⟩, ⟨478, false, (108327/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 119, [38, 48, 8], ⟨134, true, (143951/200000)⟩⟩, ⟨.polynomial 120, [74, 38, 51], ⟨135, true, (746377/1000000)⟩⟩, ⟨.polynomial 121, [75, 56, 17], ⟨357, true, (89029/250000)⟩⟩, ⟨.polynomial 3, [11, 38, 70], ⟨148, true, (705241/1000000)⟩⟩, ⟨.polynomial 93, [11, 73, 57], ⟨468, false, (204307/1000000)⟩⟩, ⟨.polynomial 93, [12, 74, 64], ⟨678, false, (9177/50000)⟩⟩, ⟨.polynomial 4, [56, 55, 39], ⟨158, true, (739673/1000000)⟩⟩, ⟨.polynomial 94, [22, 56, 60], ⟨578, true, (380451/1000000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (380451/1000000)⟩, ⟨158, true, (739673/1000000)⟩, ⟨678, false, (9177/50000)⟩, ⟨468, false, (204307/1000000)⟩, ⟨148, true, (705241/1000000)⟩, ⟨357, true, (89029/250000)⟩, ⟨135, true, (746377/1000000)⟩, ⟨134, true, (143951/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [91, 6, 38, 9, 74], ⟨123, true, (44099/250000)⟩⟩, ⟨.polynomial 10, [0, 83, 87, 8, 51], ⟨138, true, (130583/1000000)⟩⟩, ⟨.polynomial 122, [73, 5, 86, 6, 26], ⟨248, false, (129317/250000)⟩⟩, ⟨.polynomial 96, [19, 70, 7, 80, 18], ⟨146, true, (2333/10000)⟩⟩, ⟨.polynomial 98, [3, 8, 89, 2, 74], ⟨128, true, (9813/40000)⟩⟩, ⟨.polynomial 22, [12, 80, 3, 21, 74], ⟨137, true, (12817/100000)⟩⟩, ⟨.polynomial 123, [17, 51, 58, 87, 43], ⟨156, true, (299183/1000000)⟩⟩, ⟨.polynomial 124, [18, 38, 28, 88, 44], ⟨568, true, (126879/1000000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (126879/1000000)⟩, ⟨156, true, (299183/1000000)⟩, ⟨137, true, (12817/100000)⟩, ⟨128, true, (9813/40000)⟩, ⟨146, true, (2333/10000)⟩, ⟨248, false, (129317/250000)⟩, ⟨138, true, (130583/1000000)⟩, ⟨123, true, (44099/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨568, true, (126879/1000000)⟩, ⟨156, true, (299183/1000000)⟩, ⟨137, true, (12817/100000)⟩, ⟨128, true, (9813/40000)⟩, ⟨146, true, (2333/10000)⟩, ⟨248, false, (129317/250000)⟩, ⟨578, true, (380451/1000000)⟩, ⟨158, true, (739673/1000000)⟩, ⟨678, false, (9177/50000)⟩, ⟨468, false, (204307/1000000)⟩, ⟨148, true, (705241/1000000)⟩, ⟨357, true, (89029/250000)⟩, ⟨135, true, (746377/1000000)⟩, ⟨126, false, (564099/1000000)⟩, ⟨58, true, (377819/500000)⟩, ⟨56, true, (62317/200000)⟩, ⟨45, true, (340873/1000000)⟩, ⟨35, true, (191057/250000)⟩, ⟨567, false, (163557/1000000)⟩, ⟨478, false, (108327/250000)⟩, ⟨367, false, (204361/1000000)⟩, ⟨347, false, (473617/1000000)⟩, ⟨156, false, (382909/1000000)⟩, ⟨236, true, (42129/200000)⟩, ⟨147, false, (13711/50000)⟩, ⟨146, false, (13711/50000)⟩, ⟨378, true, (52669/500000)⟩, ⟨368, true, (6041/62500)⟩, ⟨78, false, (203427/500000)⟩, ⟨136, false, (452929/1000000)⟩, ⟨68, false, (439829/1000000)⟩, ⟨36, false, (11893/25000)⟩, ⟨15, true, (42959/200000)⟩, ⟨168, true, (322001/1000000)⟩, ⟨478, true, (385769/1000000)⟩, ⟨136, true, (35457/100000)⟩, ⟨28, true, (14787/125000)⟩, ⟨148, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 34, 37, 38, 39, 41, 43, 44, 45, 48, 49, 51, 53, 67, 77, 80, 81, 83, 84, 85, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 125, [15, 41, 49, 1, 18], ⟨16, true, (43411/125000)⟩⟩, ⟨.polynomial 99, [16, 34, 0, 1, 23], ⟨68, true, (188549/500000)⟩⟩, ⟨.polynomial 99, [17, 35, 1, 2, 32], ⟨156, true, (41037/125000)⟩⟩, ⟨.polynomial 126, [26, 7, 50, 38, 16], ⟨346, true, (72787/500000)⟩⟩, ⟨.polynomial 127, [17, 13, 51, 37, 8], ⟨268, false, (182819/500000)⟩⟩, ⟨.polynomial 27, [1, 46, 40, 47, 30], ⟨367, true, (8481/50000)⟩⟩, ⟨.polynomial 101, [51, 39, 33, 3, 35], ⟨568, true, (5447/40000)⟩⟩, ⟨.polynomial 128, [51, 48, 49, 4, 25], ⟨146, true, (3743/15625)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (3743/15625)⟩, ⟨568, true, (5447/40000)⟩, ⟨367, true, (8481/50000)⟩, ⟨268, false, (182819/500000)⟩, ⟨346, true, (72787/500000)⟩, ⟨156, true, (41037/125000)⟩, ⟨68, true, (188549/500000)⟩, ⟨16, true, (43411/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 128, [52, 49, 50, 5, 33], ⟨567, true, (142879/1000000)⟩⟩, ⟨.polynomial 129, [53, 42, 1, 2, 31], ⟨468, true, (163399/1000000)⟩⟩, ⟨.polynomial 129, [19, 32, 2, 3, 43], ⟨456, false, (70823/500000)⟩⟩, ⟨.polynomial 28, [53, 44, 1, 52, 36], ⟨678, true, (8231/50000)⟩⟩, ⟨.polynomial 130, [62, 6, 61, 23, 30], ⟨37, true, (149469/500000)⟩⟩, ⟨.polynomial 131, [0, 54, 62, 15, 33], ⟨17, true, (194367/1000000)⟩⟩, ⟨.polynomial 102, [65, 20, 64, 48, 42], ⟨457, true, (35029/200000)⟩⟩, ⟨.polynomial 132, [66, 56, 1, 57, 39], ⟨67, true, (48729/500000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (48729/500000)⟩, ⟨457, true, (35029/200000)⟩, ⟨17, true, (194367/1000000)⟩, ⟨37, true, (149469/500000)⟩, ⟨678, true, (8231/50000)⟩, ⟨456, false, (70823/500000)⟩, ⟨468, true, (163399/1000000)⟩, ⟨567, true, (142879/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 133, [66, 4, 0, 22, 34], ⟨78, true, (160151/500000)⟩⟩, ⟨.polynomial 103, [1, 57, 0, 58, 25], ⟨17, true, (211679/1000000)⟩⟩, ⟨.polynomial 134, [29, 60, 12, 3, 36], ⟨347, true, (6002/15625)⟩⟩, ⟨.polynomial 135, [0, 60, 21, 61, 39], ⟨147, true, (46627/200000)⟩⟩, ⟨.polynomial 104, [1, 60, 46, 0, 39], ⟨137, true, (1739/12500)⟩⟩, ⟨.polynomial 136, [32, 62, 0, 12, 41], ⟨157, true, (10373/40000)⟩⟩, ⟨.polynomial 137, [7, 63, 64, 0, 40], ⟨147, true, (247043/1000000)⟩⟩, ⟨.polynomial 137, [47, 41, 8, 64, 65], ⟨157, false, (3839/12500)⟩⟩]
def state32 : List Endpoint := [⟨157, false, (3839/12500)⟩, ⟨147, true, (247043/1000000)⟩, ⟨157, true, (10373/40000)⟩, ⟨137, true, (1739/12500)⟩, ⟨147, true, (46627/200000)⟩, ⟨347, true, (6002/15625)⟩, ⟨17, true, (211679/1000000)⟩, ⟨78, true, (160151/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 138, [9, 12, 66, 30, 42], ⟨478, true, (392611/1000000)⟩⟩, ⟨.polynomial 138, [10, 13, 67, 31, 44], ⟨567, true, (29639/200000)⟩⟩, ⟨.polynomial 139, [68, 66, 1, 67, 50], ⟨678, true, (164691/1000000)⟩⟩, ⟨.polynomial 140, [1, 67, 33, 68, 35], ⟨157, true, (53573/200000)⟩⟩, ⟨.polynomial 141, [64, 55, 26, 76, 23], ⟨38, true, (63593/500000)⟩⟩, ⟨.polynomial 142, [0, 2, 12, 56, 59], ⟨378, true, (29503/250000)⟩⟩, ⟨.polynomial 31, [78, 40, 33, 76, 35], ⟨138, true, (85451/500000)⟩⟩, ⟨.polynomial 32, [77, 38, 0, 74, 68], ⟨358, true, (112463/1000000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (112463/1000000)⟩, ⟨138, true, (85451/500000)⟩, ⟨378, true, (29503/250000)⟩, ⟨38, true, (63593/500000)⟩, ⟨157, true, (53573/200000)⟩, ⟨678, true, (164691/1000000)⟩, ⟨567, true, (29639/200000)⟩, ⟨478, true, (392611/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨358, true, (112463/1000000)⟩, ⟨138, true, (85451/500000)⟩, ⟨378, true, (29503/250000)⟩, ⟨38, true, (63593/500000)⟩, ⟨157, true, (53573/200000)⟩, ⟨678, true, (164691/1000000)⟩, ⟨567, true, (29639/200000)⟩, ⟨157, false, (3839/12500)⟩, ⟨147, true, (247043/1000000)⟩, ⟨17, true, (211679/1000000)⟩, ⟨67, true, (48729/500000)⟩, ⟨457, true, (35029/200000)⟩, ⟨37, true, (149469/500000)⟩, ⟨456, false, (70823/500000)⟩, ⟨468, true, (163399/1000000)⟩, ⟨568, true, (5447/40000)⟩, ⟨156, true, (41037/125000)⟩, ⟨158, true, (739673/1000000)⟩, ⟨148, true, (705241/1000000)⟩, ⟨135, true, (746377/1000000)⟩, ⟨58, true, (377819/500000)⟩, ⟨56, true, (62317/200000)⟩, ⟨45, true, (340873/1000000)⟩, ⟨35, true, (191057/250000)⟩, ⟨567, false, (163557/1000000)⟩, ⟨478, false, (108327/250000)⟩, ⟨367, false, (204361/1000000)⟩, ⟨347, false, (473617/1000000)⟩, ⟨156, false, (382909/1000000)⟩, ⟨368, true, (6041/62500)⟩, ⟨68, false, (439829/1000000)⟩, ⟨36, false, (11893/25000)⟩, ⟨15, true, (42959/200000)⟩, ⟨168, true, (322001/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 16, 17, 19, 21, 22, 25, 29, 39, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 59, 62, 63, 64, 65, 69, 70, 71, 72, 73, 74, 76, 77, 78, 82, 83, 84] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 143, [6, 3, 5, 23, 15, 12, 31], ⟨578, true, (194881/500000)⟩⟩, ⟨.polynomial 144, [27, 37, 3, 46, 30, 45, 6], ⟨34, false, (813143/1000000)⟩⟩, ⟨.polynomial 33, [18, 46, 40, 24, 6, 47, 26], ⟨14, true, (266403/500000)⟩⟩, ⟨.polynomial 105, [36, 25, 18, 0, 20, 48, 31], ⟨48, true, (81973/125000)⟩⟩, ⟨.polynomial 145, [28, 40, 3, 49, 19, 48, 9], ⟨45, false, (45081/100000)⟩⟩, ⟨.polynomial 146, [38, 28, 34, 37, 6, 26, 40], ⟨136, true, (182599/500000)⟩⟩, ⟨.polynomial 147, [45, 26, 11, 28, 20, 49, 31], ⟨56, true, (326809/1000000)⟩⟩, ⟨.polynomial 34, [26, 17, 1, 50, 48, 16, 35], ⟨37, true, (165039/500000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (165039/500000)⟩, ⟨56, true, (326809/1000000)⟩, ⟨136, true, (182599/500000)⟩, ⟨45, false, (45081/100000)⟩, ⟨48, true, (81973/125000)⟩, ⟨14, true, (266403/500000)⟩, ⟨34, false, (813143/1000000)⟩, ⟨578, true, (194881/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 107, [36, 33, 23, 16, 25, 47, 41], ⟨457, false, (49291/250000)⟩⟩, ⟨.polynomial 107, [37, 34, 42, 20, 26, 48, 17], ⟨568, false, (1319/8000)⟩⟩, ⟨.polynomial 148, [52, 3, 6, 51, 13, 50, 0], ⟨34, true, (312993/500000)⟩⟩, ⟨.polynomial 149, [0, 48, 53, 20, 14, 19, 47], ⟨137, true, (29037/200000)⟩⟩, ⟨.polynomial 46, [43, 19, 35, 50, 53, 21, 5], ⟨137, false, (84673/500000)⟩⟩, ⟨.polynomial 46, [36, 51, 54, 22, 6, 1, 20], ⟨36, true, (45001/100000)⟩⟩, ⟨.polynomial 46, [37, 52, 55, 23, 7, 2, 45], ⟨157, true, (290521/1000000)⟩⟩, ⟨.polynomial 47, [38, 52, 15, 24, 18, 0, 2], ⟨58, true, (389231/500000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (389231/500000)⟩, ⟨157, true, (290521/1000000)⟩, ⟨36, true, (45001/100000)⟩, ⟨137, false, (84673/500000)⟩, ⟨137, true, (29037/200000)⟩, ⟨34, true, (312993/500000)⟩, ⟨568, false, (1319/8000)⟩, ⟨457, false, (49291/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 150, [46, 3, 45, 25, 19, 54, 53], ⟨36, false, (45371/100000)⟩⟩, ⟨.polynomial 150, [47, 4, 46, 26, 20, 55, 3], ⟨178, false, (18753/200000)⟩⟩, ⟨.polynomial 150, [48, 5, 4, 55, 47, 27, 21], ⟨167, false, (19141/200000)⟩⟩, ⟨.polynomial 151, [49, 26, 12, 56, 3, 57, 28], ⟨568, false, (152543/1000000)⟩⟩, ⟨.polynomial 151, [13, 57, 35, 29, 4, 58, 50], ⟨157, true, (149621/500000)⟩⟩, ⟨.polynomial 151, [51, 28, 14, 58, 36, 30, 59], ⟨58, false, (815717/1000000)⟩⟩, ⟨.polynomial 152, [63, 59, 51, 1, 2, 9, 3], ⟨358, true, (30667/250000)⟩⟩, ⟨.polynomial 153, [67, 24, 15, 41, 21, 5, 50], ⟨18, true, (364079/1000000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (364079/1000000)⟩, ⟨358, true, (30667/250000)⟩, ⟨58, false, (815717/1000000)⟩, ⟨157, true, (149621/500000)⟩, ⟨568, false, (152543/1000000)⟩, ⟨167, false, (19141/200000)⟩, ⟨178, false, (18753/200000)⟩, ⟨36, false, (45371/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨18, true, (364079/1000000)⟩, ⟨358, true, (30667/250000)⟩, ⟨58, false, (815717/1000000)⟩, ⟨178, false, (18753/200000)⟩, ⟨36, false, (45371/100000)⟩, ⟨36, true, (45001/100000)⟩, ⟨457, false, (49291/250000)⟩, ⟨56, true, (326809/1000000)⟩, ⟨45, false, (45081/100000)⟩, ⟨138, true, (85451/500000)⟩, ⟨38, true, (63593/500000)⟩, ⟨678, true, (164691/1000000)⟩, ⟨457, true, (35029/200000)⟩, ⟨456, false, (70823/500000)⟩, ⟨148, true, (705241/1000000)⟩, ⟨35, true, (191057/250000)⟩, ⟨367, false, (204361/1000000)⟩, ⟨168, true, (322001/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨178, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 6, 7, 10, 15, 17, 19, 25, 27, 29, 35, 37, 42, 47, 50, 57, 58, 61, 63, 65, 67, 68, 69] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [15, 17, 21, 0, 7, 9, 4], ⟨158, true, (370053/500000)⟩⟩, ⟨.polynomial 154, [23, 15, 24, 0, 9, 4, 7], ⟨18, true, (233681/500000)⟩⟩, ⟨.polynomial 155, [26, 21, 22, 0, 25, 19, 20], ⟨67, true, (54489/500000)⟩⟩, ⟨.polynomial 156, [23, 2, 15, 20, 16, 6, 21], ⟨567, true, (37167/250000)⟩⟩, ⟨.polynomial 157, [6, 20, 5, 1, 14, 0, 15], ⟨35, false, (816221/1000000)⟩⟩, ⟨.polynomial 55, [10, 12, 26], ⟨35, true, (869819/1000000)⟩⟩]
def state37 : List Endpoint := [⟨35, true, (869819/1000000)⟩, ⟨35, false, (816221/1000000)⟩, ⟨567, true, (37167/250000)⟩, ⟨67, true, (54489/500000)⟩, ⟨18, true, (233681/500000)⟩, ⟨158, true, (370053/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 0) (u := 1) (low := (869819/1000000)) (high := (816221/1000000))
    hstate37 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmmmppmpppmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmm
