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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmppp

/-! The scalar contradiction of the HA/RE route BoundsRmpppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmpppm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1514214142781/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((56342363/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((168235376463/5020000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-35089766239/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((66954283/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13663598118553/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-116699283429/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((5239134641/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2252575369/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1761332798231/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((500155035869/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-733945341571/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((657952638961707/7875125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41539233973757/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((171549558358821/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨568, false, (10474395237/15750250000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (157155475683987/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨39, false, (51646334353/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (41539233973757/62750000000000)⟩, ⟨24, false, (41237789973757/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6624829177/63001000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨349, true, (83005130429151/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (42098503811137/125500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (10474395237/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((10474395237/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51939195631/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51939195631/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (157155475683987/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((157155475683987/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25931513711/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25931513711/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (13086717634101/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((13086717634101/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (171549558358821/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((171549558358821/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51646334353/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51646334353/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41539233973757/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41539233973757/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (41237789973757/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((41237789973757/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6624829177/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6624829177/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (64198069/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-64198069/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (83005130429151/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-83005130429151/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (128092679/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-128092679/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (42098503811137/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-42098503811137/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 74, 43], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [79, 76, 38], ⟨45, true, (145577/500000)⟩⟩, ⟨.polynomial 2, [89, 75, 87, 81, 26], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [85, 78, 84, 81, 24], ⟨36, true, (70039/500000)⟩⟩, ⟨.polynomial 4, [82, 77, 80, 79, 25], ⟨68, true, (132397/1000000)⟩⟩, ⟨.polynomial 5, [67, 57, 66, 59, 14], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [93, 48, 87, 69, 20], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [71, 54, 70, 57, 22], ⟨138, true, (4449/40000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (4449/40000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨68, true, (132397/1000000)⟩, ⟨36, true, (70039/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨45, true, (145577/500000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 42, 77, 70, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [89, 39, 78, 54, 13], ⟨15, true, (58711/500000)⟩⟩, ⟨.polynomial 9, [90, 40, 79, 55, 28], ⟨139, true, (22279/200000)⟩⟩, ⟨.polynomial 10, [85, 49, 77, 54, 10], ⟨579, true, (102863/1000000)⟩⟩, ⟨.polynomial 11, [5, 48, 85, 59, 31], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [72, 43, 4, 48, 21], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [78, 92, 55, 100, 8, 96, 34], ⟨236, true, (114909/1000000)⟩⟩, ⟨.polynomial 14, [43, 96, 54, 5, 7, 89, 32], ⟨137, true, (121499/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (121499/1000000)⟩, ⟨236, true, (114909/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨139, true, (22279/200000)⟩, ⟨15, true, (58711/500000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [66, 68, 57, 75, 65, 7, 28], ⟨146, true, (184759/1000000)⟩⟩, ⟨.polynomial 16, [62, 69, 58, 73, 61, 8, 29], ⟨156, true, (33413/250000)⟩⟩, ⟨.polynomial 17, [89, 5, 46, 99, 88, 61, 23], ⟨78, true, (26869/200000)⟩⟩, ⟨.polynomial 18, [17, 60, 94, 69, 97, 64, 42], ⟨456, true, (185019/1000000)⟩⟩, ⟨.polynomial 19, [95, 4, 88, 65, 94, 61, 43], ⟨567, true, (32129/250000)⟩⟩, ⟨.polynomial 20, [79, 10, 73, 66, 77, 62, 34], ⟨569, true, (31773/250000)⟩⟩, ⟨.polynomial 21, [9, 94, 95, 63, 15, 4, 46], ⟨168, true, (49413/500000)⟩⟩, ⟨.polynomial 22, [109, 51, 83, 93, 100, 78, 26], ⟨27, true, (6461/62500)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (6461/62500)⟩, ⟨168, true, (49413/500000)⟩, ⟨569, true, (31773/250000)⟩, ⟨567, true, (32129/250000)⟩, ⟨456, true, (185019/1000000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (33413/250000)⟩, ⟨146, true, (184759/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [105, 51, 11, 92, 17, 3, 41], ⟨367, true, (6141/62500)⟩⟩, ⟨.polynomial 24, [11, 78, 16, 58, 84, 54, 36], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 25, [107, 53, 69, 21, 100, 66, 26], ⟨37, true, (77291/500000)⟩⟩, ⟨.polynomial 26, [3, 104, 87], ⟨24, true, (9043/31250)⟩⟩, ⟨.polynomial 27, [1, 105, 76], ⟨34, true, (170291/500000)⟩⟩, ⟨.polynomial 28, [107, 104, 9], ⟨45, true, (371019/1000000)⟩⟩, ⟨.polynomial 29, [108, 102, 13], ⟨14, true, (370759/1000000)⟩⟩, ⟨.polynomial 30, [108, 12, 62], ⟨48, true, (64069/200000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (64069/200000)⟩, ⟨14, true, (370759/1000000)⟩, ⟨45, true, (371019/1000000)⟩, ⟨34, true, (170291/500000)⟩, ⟨24, true, (9043/31250)⟩, ⟨37, true, (77291/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (6141/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (64069/200000)⟩, ⟨14, true, (370759/1000000)⟩, ⟨45, true, (371019/1000000)⟩, ⟨34, true, (170291/500000)⟩, ⟨24, true, (9043/31250)⟩, ⟨37, true, (77291/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (6141/62500)⟩, ⟨27, true, (6461/62500)⟩, ⟨168, true, (49413/500000)⟩, ⟨569, true, (31773/250000)⟩, ⟨567, true, (32129/250000)⟩, ⟨456, true, (185019/1000000)⟩, ⟨78, true, (26869/200000)⟩, ⟨146, true, (184759/1000000)⟩, ⟨236, true, (114909/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨139, true, (22279/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (4449/40000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (70039/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨39, false, (51646334353/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (41539233973757/62750000000000)⟩, ⟨24, false, (41237789973757/62750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨349, true, (83005130429151/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 67, 68, 70, 73, 75, 77, 78, 79, 80, 82, 83, 84, 85, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 104, 105, 107, 109, 110, 113, 115, 116, 119] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [81, 77, 11], ⟨57, true, (78629/250000)⟩⟩, ⟨.polynomial 32, [78, 77, 7], ⟨79, true, (140159/500000)⟩⟩, ⟨.polynomial 33, [17, 25, 60], ⟨123, true, (77787/250000)⟩⟩, ⟨.polynomial 34, [72, 69, 13], ⟨259, true, (78273/250000)⟩⟩, ⟨.polynomial 35, [27, 71, 55], ⟨127, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [64, 12, 16], ⟨356, true, (79943/250000)⟩⟩, ⟨.polynomial 37, [65, 63, 24], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [3, 55], ⟨59, true, (110491/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (110491/1000000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨356, true, (79943/250000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (78273/250000)⟩, ⟨123, true, (77787/250000)⟩, ⟨79, true, (140159/500000)⟩, ⟨57, true, (78629/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [9, 52], ⟨15, true, (24611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [58, 80, 91, 17, 31, 83, 71], ⟨378, true, (46797/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [59, 81, 92, 18, 11, 83], ⟨147, true, (75339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 5, 92, 35, 89, 30, 63], ⟨169, true, (94951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, false⟩, [59, 71, 11, 17, 58, 53], ⟨17, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 72, 12, 18, 4, 73], ⟨157, true, (98307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [61, 73, 13, 19, 94, 31], ⟨578, true, (108701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 74, 14, 20, 93, 34, 67], ⟨179, true, (249/2500)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (249/2500)⟩, ⟨578, true, (108701/1000000)⟩, ⟨157, true, (98307/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (94951/1000000)⟩, ⟨147, true, (75339/500000)⟩, ⟨378, true, (46797/500000)⟩, ⟨15, true, (24611/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 74, 95, 40, 29, 6, 66], ⟨678, true, (98909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 75, 96, 41, 15, 74, 1], ⟨679, true, (30199/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 30, 99, 101, 21, 102], ⟨36, true, (140777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 31, 100, 102, 19, 99], ⟨68, true, (138023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [64, 32, 101, 103, 67, 85], ⟨356, false, (621157/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [65, 33, 102, 104, 61, 77], ⟨568, false, (156327/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 31, 2, 101, 109, 19, 96], ⟨236, true, (66493/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 81, 46, 0, 93, 84, 39], ⟨469, true, (43637/200000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (43637/200000)⟩, ⟨236, true, (66493/500000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨68, true, (138023/1000000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨679, true, (30199/250000)⟩, ⟨678, true, (98909/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 82, 47, 1, 20, 17, 76], ⟨569, true, (154651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 39, 48, 97, 99, 87, 46], ⟨368, true, (98801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 15, 21, 97, 100, 88, 47], ⟨378, true, (94933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [60, 81, 94, 98, 97, 3], ⟨479, true, (162707/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [61, 82, 95, 99, 24, 83, 3], ⟨579, true, (71627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 5, 95, 101, 115, 30, 107], ⟨16, true, (122471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [62, 6, 96, 102, 103, 50], ⟨126, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [63, 7, 97, 103, 66, 92], ⟨369, false, (199159/500000)⟩⟩]
def state7 : List Endpoint := [⟨369, false, (199159/500000)⟩, ⟨126, true, (1634/15625)⟩, ⟨16, true, (122471/1000000)⟩, ⟨579, true, (71627/500000)⟩, ⟨479, true, (162707/1000000)⟩, ⟨378, true, (94933/1000000)⟩, ⟨368, true, (98801/1000000)⟩, ⟨569, true, (154651/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨369, false, (199159/500000)⟩, ⟨126, true, (1634/15625)⟩, ⟨16, true, (122471/1000000)⟩, ⟨579, true, (71627/500000)⟩, ⟨479, true, (162707/1000000)⟩, ⟨378, true, (94933/1000000)⟩, ⟨368, true, (98801/1000000)⟩, ⟨569, true, (154651/1000000)⟩, ⟨469, true, (43637/200000)⟩, ⟨236, true, (66493/500000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨36, true, (140777/1000000)⟩, ⟨679, true, (30199/250000)⟩, ⟨678, true, (98909/1000000)⟩, ⟨578, true, (108701/1000000)⟩, ⟨157, true, (98307/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (94951/1000000)⟩, ⟨59, true, (110491/1000000)⟩, ⟨356, true, (79943/250000)⟩, ⟨123, true, (77787/250000)⟩, ⟨57, true, (78629/250000)⟩, ⟨45, true, (371019/1000000)⟩, ⟨24, true, (9043/31250)⟩, ⟨367, true, (6141/62500)⟩, ⟨567, true, (32129/250000)⟩, ⟨78, true, (26869/200000)⟩, ⟨146, true, (184759/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨39, false, (51646334353/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (41237789973757/62750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 24, 26, 29, 31, 34, 36, 39, 43, 45, 46, 48, 49, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 103, 104, 106, 107, 109, 110, 113, 114, 115, 116, 117, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 4, 62, 67, 63, 28, 18], ⟨167, true, (51793/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 27, 26, 65, 67, 62, 59], ⟨478, true, (7553/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [37, 16, 0, 61, 26, 85, 35], ⟨27, true, (127537/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [37, 59, 18, 19, 79, 24, 78], ⟨237, true, (28549/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 60, 19, 20, 24, 67, 10], ⟨367, true, (29991/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [15, 19, 20, 31, 87, 17, 37], ⟨37, true, (99587/500000)⟩⟩, ⟨.polynomial 40, [83, 1], ⟨35, true, (359907/500000)⟩⟩, ⟨.polynomial 41, [84, 21], ⟨58, true, (698759/1000000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (698759/1000000)⟩, ⟨35, true, (359907/500000)⟩, ⟨37, true, (99587/500000)⟩, ⟨367, true, (29991/250000)⟩, ⟨237, true, (28549/200000)⟩, ⟨27, true, (127537/1000000)⟩, ⟨478, true, (7553/62500)⟩, ⟨167, true, (51793/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [67, 7], ⟨124, true, (175859/250000)⟩⟩, ⟨.polynomial 43, [68, 22], ⟨249, true, (360323/500000)⟩⟩, ⟨.polynomial 44, [7, 90, 83], ⟨24, true, (313537/1000000)⟩⟩, ⟨.polynomial 45, [5, 91, 78], ⟨34, true, (192587/500000)⟩⟩, ⟨.polynomial 46, [24, 14, 75], ⟨13, true, (44531/125000)⟩⟩, ⟨.polynomial 47, [94, 15, 41], ⟨14, true, (40023/100000)⟩⟩, ⟨.polynomial 48, [94, 41, 12], ⟨48, true, (348193/1000000)⟩⟩, ⟨.polynomial 49, [17, 92, 14], ⟨17, true, (319057/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (319057/1000000)⟩, ⟨48, true, (348193/1000000)⟩, ⟨14, true, (40023/100000)⟩, ⟨13, true, (44531/125000)⟩, ⟨34, true, (192587/500000)⟩, ⟨24, true, (313537/1000000)⟩, ⟨249, true, (360323/500000)⟩, ⟨124, true, (175859/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [12, 87, 80], ⟨235, true, (65749/200000)⟩⟩, ⟨.polynomial 51, [26, 18, 80], ⟨123, true, (165281/500000)⟩⟩, ⟨.polynomial 52, [90, 87, 25], ⟨259, true, (340651/1000000)⟩⟩, ⟨.polynomial 53, [20, 89, 18], ⟨127, true, (150581/500000)⟩⟩, ⟨.polynomial 54, [87, 15, 79], ⟨346, true, (76491/250000)⟩⟩, ⟨.polynomial 55, [85, 16, 47], ⟨356, true, (8537/25000)⟩⟩, ⟨.polynomial 56, [86, 84, 25], ⟨359, true, (164627/500000)⟩⟩, ⟨.polynomial 57, [82, 21, 37], ⟨468, true, (312757/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (312757/1000000)⟩, ⟨359, true, (164627/500000)⟩, ⟨356, true, (8537/25000)⟩, ⟨346, true, (76491/250000)⟩, ⟨127, true, (150581/500000)⟩, ⟨259, true, (340651/1000000)⟩, ⟨123, true, (165281/500000)⟩, ⟨235, true, (65749/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [12, 103, 17, 105, 75], ⟨36, true, (150357/1000000)⟩⟩, ⟨.polynomial 58, [18, 103, 12, 44, 77], ⟨15, true, (32419/250000)⟩⟩, ⟨.polynomial 4, [107, 18, 11, 105, 77], ⟨68, true, (7123/50000)⟩⟩, ⟨.polynomial 59, [16, 58, 111, 17, 69], ⟨29, true, (111233/1000000)⟩⟩, ⟨.polynomial 5, [19, 97, 102, 59, 68], ⟨126, true, (105577/1000000)⟩⟩, ⟨.polynomial 6, [114, 59, 22, 104, 74], ⟨38, true, (100971/1000000)⟩⟩, ⟨.polynomial 7, [12, 96, 105, 98, 76], ⟨138, true, (118491/1000000)⟩⟩, ⟨.polynomial 60, [22, 90, 104, 59, 72], ⟨147, true, (39607/250000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (39607/250000)⟩, ⟨138, true, (118491/1000000)⟩, ⟨38, true, (100971/1000000)⟩, ⟨126, true, (105577/1000000)⟩, ⟨29, true, (111233/1000000)⟩, ⟨68, true, (7123/50000)⟩, ⟨15, true, (32419/250000)⟩, ⟨36, true, (150357/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [105, 40, 22, 91, 73], ⟨479, true, (8373/50000)⟩⟩, ⟨.polynomial 62, [26, 90, 7, 10, 69], ⟨59, true, (3909/31250)⟩⟩, ⟨.polynomial 8, [118, 63, 112, 25, 84], ⟨129, true, (98949/1000000)⟩⟩, ⟨.polynomial 9, [22, 92, 113, 100, 83], ⟨139, true, (3057/25000)⟩⟩, ⟨.polynomial 11, [6, 97, 28, 102, 85], ⟨358, true, (98773/1000000)⟩⟩, ⟨.polynomial 12, [27, 94, 2, 97, 76], ⟨149, true, (50613/500000)⟩⟩, ⟨.polynomial 13, [20, 119, 101, 27, 9, 26, 88], ⟨236, true, (33389/250000)⟩⟩, ⟨.polynomial 63, [10, 119, 38, 28, 19, 120, 89], ⟨267, true, (93367/1000000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (93367/1000000)⟩, ⟨236, true, (33389/250000)⟩, ⟨149, true, (50613/500000)⟩, ⟨358, true, (98773/1000000)⟩, ⟨139, true, (3057/25000)⟩, ⟨129, true, (98949/1000000)⟩, ⟨59, true, (3909/31250)⟩, ⟨479, true, (8373/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨267, true, (93367/1000000)⟩, ⟨236, true, (33389/250000)⟩, ⟨149, true, (50613/500000)⟩, ⟨358, true, (98773/1000000)⟩, ⟨139, true, (3057/25000)⟩, ⟨129, true, (98949/1000000)⟩, ⟨59, true, (3909/31250)⟩, ⟨479, true, (8373/50000)⟩, ⟨147, true, (39607/250000)⟩, ⟨138, true, (118491/1000000)⟩, ⟨38, true, (100971/1000000)⟩, ⟨126, true, (105577/1000000)⟩, ⟨29, true, (111233/1000000)⟩, ⟨68, true, (7123/50000)⟩, ⟨15, true, (32419/250000)⟩, ⟨36, true, (150357/1000000)⟩, ⟨468, true, (312757/1000000)⟩, ⟨359, true, (164627/500000)⟩, ⟨356, true, (8537/25000)⟩, ⟨346, true, (76491/250000)⟩, ⟨259, true, (340651/1000000)⟩, ⟨235, true, (65749/200000)⟩, ⟨17, true, (319057/1000000)⟩, ⟨48, true, (348193/1000000)⟩, ⟨14, true, (40023/100000)⟩, ⟨24, true, (313537/1000000)⟩, ⟨249, true, (360323/500000)⟩, ⟨124, true, (175859/250000)⟩, ⟨58, true, (698759/1000000)⟩, ⟨35, true, (359907/500000)⟩, ⟨37, true, (99587/500000)⟩, ⟨367, true, (29991/250000)⟩, ⟨237, true, (28549/200000)⟩, ⟨27, true, (127537/1000000)⟩, ⟨167, true, (51793/500000)⟩, ⟨369, false, (199159/500000)⟩, ⟨16, true, (122471/1000000)⟩, ⟨378, true, (94933/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨679, true, (30199/250000)⟩, ⟨678, true, (98909/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (94951/1000000)⟩, ⟨57, true, (78629/250000)⟩, ⟨45, true, (371019/1000000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (41237789973757/62750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 45, 50, 51, 53, 54, 57, 58, 62, 63, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [66, 29, 37, 14, 9, 44, 58], ⟨137, true, (132939/1000000)⟩⟩, ⟨.polynomial 15, [77, 78, 73, 27, 20, 6, 55], ⟨146, true, (192241/1000000)⟩⟩, ⟨.polynomial 64, [85, 5, 43, 31, 15, 75, 41], ⟨78, true, (9421/62500)⟩⟩, ⟨.polynomial 18, [48, 75, 88, 79, 90, 77, 66], ⟨456, true, (196273/1000000)⟩⟩, ⟨.polynomial 19, [89, 3, 87, 78, 48, 76, 67], ⟨567, true, (135133/1000000)⟩⟩, ⟨.polynomial 65, [86, 9, 82, 81, 31, 77, 60], ⟨469, true, (4503/20000)⟩⟩, ⟨.polynomial 66, [73, 21, 90, 24, 12, 78, 41], ⟨15, true, (3601/25000)⟩⟩, ⟨.polynomial 67, [52, 44, 77, 37, 30, 80, 65], ⟨347, true, (98263/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (98263/1000000)⟩, ⟨15, true, (3601/25000)⟩, ⟨469, true, (4503/20000)⟩, ⟨567, true, (135133/1000000)⟩, ⟨456, true, (196273/1000000)⟩, ⟨78, true, (9421/62500)⟩, ⟨146, true, (192241/1000000)⟩, ⟨137, true, (132939/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [33, 51, 32, 85, 97, 2, 61], ⟨69, true, (100321/1000000)⟩⟩, ⟨.polynomial 27, [39, 95, 1], ⟨34, true, (390437/1000000)⟩⟩, ⟨.polynomial 28, [97, 95, 6], ⟨45, true, (382273/1000000)⟩⟩, ⟨.polynomial 31, [96, 94, 6], ⟨57, true, (321133/1000000)⟩⟩, ⟨.polynomial 32, [95, 3, 52], ⟨79, true, (314117/1000000)⟩⟩, ⟨.polynomial 33, [14, 24, 85], ⟨123, true, (332133/1000000)⟩⟩, ⟨.polynomial 69, [94, 14, 82], ⟨246, true, (279367/1000000)⟩⟩, ⟨.polynomial 35, [26, 15, 49], ⟨127, true, (30253/100000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (30253/100000)⟩, ⟨246, true, (279367/1000000)⟩, ⟨123, true, (332133/1000000)⟩, ⟨79, true, (314117/1000000)⟩, ⟨57, true, (321133/1000000)⟩, ⟨45, true, (382273/1000000)⟩, ⟨34, true, (390437/1000000)⟩, ⟨69, true, (100321/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [8, 87, 23], ⟨349, true, (358723/1000000)⟩⟩, ⟨.polynomial 36, [90, 48, 12], ⟨356, true, (348097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [83, 98, 104, 51, 30, 69], ⟨279, false, (15317/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 1, 104, 34, 103, 23, 86], ⟨169, true, (48053/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 93, 8, 50, 13, 94], ⟨157, true, (101351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [85, 94, 9, 51, 49, 24], ⟨578, true, (11033/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 95, 10, 52, 106, 26, 89], ⟨179, true, (103727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 95, 59, 38, 20, 60, 89], ⟨678, true, (50747/500000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (50747/500000)⟩, ⟨179, true, (103727/1000000)⟩, ⟨578, true, (11033/100000)⟩, ⟨157, true, (101351/500000)⟩, ⟨169, true, (48053/500000)⟩, ⟨279, false, (15317/25000)⟩, ⟨356, true, (348097/1000000)⟩, ⟨349, true, (358723/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 96, 60, 39, 11, 95, 1], ⟨679, true, (126601/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [87, 21, 110, 112, 15, 54], ⟨36, true, (151073/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [68, 60, 109, 62, 116, 12, 58], ⟨236, true, (70511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 99, 38, 0, 53, 10, 29], ⟨469, true, (2297/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [83, 100, 39, 1, 48, 45, 95], ⟨569, true, (165689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 27, 40, 14, 111, 104, 38], ⟨368, true, (25281/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [83, 38, 14, 110, 112, 105, 39], ⟨378, true, (11963/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [83, 99, 31, 111, 57, 3], ⟨479, true, (84757/500000)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (84757/500000)⟩, ⟨378, true, (11963/125000)⟩, ⟨368, true, (25281/250000)⟩, ⟨569, true, (165689/1000000)⟩, ⟨469, true, (2297/10000)⟩, ⟨236, true, (70511/500000)⟩, ⟨36, true, (151073/1000000)⟩, ⟨679, true, (126601/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨479, true, (84757/500000)⟩, ⟨378, true, (11963/125000)⟩, ⟨368, true, (25281/250000)⟩, ⟨569, true, (165689/1000000)⟩, ⟨469, true, (2297/10000)⟩, ⟨236, true, (70511/500000)⟩, ⟨36, true, (151073/1000000)⟩, ⟨679, true, (126601/1000000)⟩, ⟨678, true, (50747/500000)⟩, ⟨578, true, (11033/100000)⟩, ⟨157, true, (101351/500000)⟩, ⟨169, true, (48053/500000)⟩, ⟨279, false, (15317/25000)⟩, ⟨356, true, (348097/1000000)⟩, ⟨349, true, (358723/1000000)⟩, ⟨246, true, (279367/1000000)⟩, ⟨123, true, (332133/1000000)⟩, ⟨57, true, (321133/1000000)⟩, ⟨45, true, (382273/1000000)⟩, ⟨347, true, (98263/1000000)⟩, ⟨15, true, (3601/25000)⟩, ⟨567, true, (135133/1000000)⟩, ⟨78, true, (9421/62500)⟩, ⟨146, true, (192241/1000000)⟩, ⟨267, true, (93367/1000000)⟩, ⟨149, true, (50613/500000)⟩, ⟨358, true, (98773/1000000)⟩, ⟨129, true, (98949/1000000)⟩, ⟨38, true, (100971/1000000)⟩, ⟨468, true, (312757/1000000)⟩, ⟨259, true, (340651/1000000)⟩, ⟨235, true, (65749/200000)⟩, ⟨17, true, (319057/1000000)⟩, ⟨24, true, (313537/1000000)⟩, ⟨124, true, (175859/250000)⟩, ⟨35, true, (359907/500000)⟩, ⟨367, true, (29991/250000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (41237789973757/62750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 24, 25, 27, 29, 30, 32, 34, 35, 37, 42, 48, 52, 53, 54, 57, 59, 61, 63, 70, 71, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [46, 62, 24, 74, 30, 63, 3], ⟨579, true, (150139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [46, 5, 72, 16, 35, 28], ⟨126, true, (1659/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [47, 6, 73, 17, 50, 16], ⟨369, false, (395029/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 10, 74, 27, 85, 35, 80], ⟨16, true, (127313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [47, 66, 40, 23, 87, 37, 85], ⟨27, true, (66949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 5, 70, 24, 71, 28, 16], ⟨167, true, (52291/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [44, 27, 42, 73, 75, 70, 35], ⟨478, true, (62951/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [47, 67, 16, 17, 38, 23, 82], ⟨237, true, (37899/250000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (37899/250000)⟩, ⟨478, true, (62951/500000)⟩, ⟨167, true, (52291/500000)⟩, ⟨27, true, (66949/500000)⟩, ⟨16, true, (127313/1000000)⟩, ⟨369, false, (395029/1000000)⟩, ⟨126, true, (1659/15625)⟩, ⟨579, true, (150139/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 68, 17, 18, 21, 74, 10], ⟨367, true, (61887/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 17, 18, 30, 44, 15, 37], ⟨37, true, (42051/200000)⟩⟩, ⟨.polynomial 40, [86, 1], ⟨35, true, (90453/125000)⟩⟩, ⟨.polynomial 41, [87, 19], ⟨58, true, (21917/31250)⟩⟩, ⟨.polynomial 42, [74, 6], ⟨124, true, (44027/62500)⟩⟩, ⟨.polynomial 43, [75, 20], ⟨249, true, (726451/1000000)⟩⟩, ⟨.polynomial 44, [9, 93, 88], ⟨24, true, (159949/500000)⟩⟩, ⟨.polynomial 45, [5, 94, 34], ⟨34, true, (200759/500000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (200759/500000)⟩, ⟨24, true, (159949/500000)⟩, ⟨249, true, (726451/1000000)⟩, ⟨124, true, (44027/62500)⟩, ⟨58, true, (21917/31250)⟩, ⟨35, true, (90453/125000)⟩, ⟨37, true, (42051/200000)⟩, ⟨367, true, (61887/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [22, 12, 82], ⟨13, true, (185693/500000)⟩⟩, ⟨.polynomial 47, [97, 13, 40], ⟨14, true, (206277/500000)⟩⟩, ⟨.polynomial 48, [97, 40, 11], ⟨48, true, (184819/500000)⟩⟩, ⟨.polynomial 49, [15, 95, 13], ⟨17, true, (64979/200000)⟩⟩, ⟨.polynomial 50, [12, 92, 87], ⟨235, true, (84399/250000)⟩⟩, ⟨.polynomial 51, [26, 19, 87], ⟨123, true, (170099/500000)⟩⟩, ⟨.polynomial 52, [95, 93, 25], ⟨259, true, (351689/1000000)⟩⟩, ⟨.polynomial 53, [21, 47, 17], ⟨127, true, (2433/8000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (2433/8000)⟩, ⟨259, true, (351689/1000000)⟩, ⟨123, true, (170099/500000)⟩, ⟨235, true, (84399/250000)⟩, ⟨17, true, (64979/200000)⟩, ⟨48, true, (184819/500000)⟩, ⟨14, true, (206277/500000)⟩, ⟨13, true, (185693/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [43, 15, 86], ⟨346, true, (315037/1000000)⟩⟩, ⟨.polynomial 55, [92, 16, 46], ⟨356, true, (351907/1000000)⟩⟩, ⟨.polynomial 56, [93, 91, 25], ⟨359, true, (336139/1000000)⟩⟩, ⟨.polynomial 57, [89, 20, 35], ⟨468, true, (80099/250000)⟩⟩, ⟨.polynomial 3, [12, 106, 17, 108, 84], ⟨36, true, (153099/1000000)⟩⟩, ⟨.polynomial 4, [109, 17, 10, 107, 85], ⟨68, true, (14573/100000)⟩⟩, ⟨.polynomial 59, [15, 57, 112, 16, 77], ⟨29, true, (113193/1000000)⟩⟩, ⟨.polynomial 5, [18, 102, 46, 58, 76], ⟨126, true, (106281/1000000)⟩⟩]
def state20 : List Endpoint := [⟨126, true, (106281/1000000)⟩, ⟨29, true, (113193/1000000)⟩, ⟨68, true, (14573/100000)⟩, ⟨36, true, (153099/1000000)⟩, ⟨468, true, (80099/250000)⟩, ⟨359, true, (336139/1000000)⟩, ⟨356, true, (351907/1000000)⟩, ⟨346, true, (315037/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [115, 58, 21, 107, 82], ⟨38, true, (25393/250000)⟩⟩, ⟨.polynomial 7, [11, 102, 108, 103, 84], ⟨138, true, (14981/125000)⟩⟩, ⟨.polynomial 60, [21, 96, 108, 57, 80], ⟨147, true, (159941/1000000)⟩⟩, ⟨.polynomial 61, [109, 39, 21, 97, 81], ⟨479, true, (3411/20000)⟩⟩, ⟨.polynomial 62, [25, 97, 56, 9, 77], ⟨59, true, (132019/1000000)⟩⟩, ⟨.polynomial 8, [119, 62, 114, 24, 92], ⟨129, true, (19901/200000)⟩⟩, ⟨.polynomial 9, [21, 99, 115, 106, 91], ⟨139, true, (62207/500000)⟩⟩, ⟨.polynomial 11, [6, 103, 27, 108, 93], ⟨358, true, (49583/500000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (49583/500000)⟩, ⟨139, true, (62207/500000)⟩, ⟨129, true, (19901/200000)⟩, ⟨59, true, (132019/1000000)⟩, ⟨479, true, (3411/20000)⟩, ⟨147, true, (159941/1000000)⟩, ⟨138, true, (14981/125000)⟩, ⟨38, true, (25393/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨358, true, (49583/500000)⟩, ⟨139, true, (62207/500000)⟩, ⟨129, true, (19901/200000)⟩, ⟨59, true, (132019/1000000)⟩, ⟨479, true, (3411/20000)⟩, ⟨147, true, (159941/1000000)⟩, ⟨138, true, (14981/125000)⟩, ⟨38, true, (25393/250000)⟩, ⟨126, true, (106281/1000000)⟩, ⟨29, true, (113193/1000000)⟩, ⟨68, true, (14573/100000)⟩, ⟨36, true, (153099/1000000)⟩, ⟨468, true, (80099/250000)⟩, ⟨359, true, (336139/1000000)⟩, ⟨356, true, (351907/1000000)⟩, ⟨346, true, (315037/1000000)⟩, ⟨127, true, (2433/8000)⟩, ⟨259, true, (351689/1000000)⟩, ⟨235, true, (84399/250000)⟩, ⟨17, true, (64979/200000)⟩, ⟨48, true, (184819/500000)⟩, ⟨14, true, (206277/500000)⟩, ⟨24, true, (159949/500000)⟩, ⟨249, true, (726451/1000000)⟩, ⟨124, true, (44027/62500)⟩, ⟨58, true, (21917/31250)⟩, ⟨35, true, (90453/125000)⟩, ⟨37, true, (42051/200000)⟩, ⟨367, true, (61887/500000)⟩, ⟨237, true, (37899/250000)⟩, ⟨167, true, (52291/500000)⟩, ⟨27, true, (66949/500000)⟩, ⟨16, true, (127313/1000000)⟩, ⟨369, false, (395029/1000000)⟩, ⟨378, true, (11963/125000)⟩, ⟨469, true, (2297/10000)⟩, ⟨236, true, (70511/500000)⟩, ⟨679, true, (126601/1000000)⟩, ⟨678, true, (50747/500000)⟩, ⟨169, true, (48053/500000)⟩, ⟨57, true, (321133/1000000)⟩, ⟨45, true, (382273/1000000)⟩, ⟨15, true, (3601/25000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (41237789973757/62750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 41, 44, 45, 47, 48, 51, 57, 58, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [23, 67, 2, 69, 50], ⟨149, true, (25503/250000)⟩⟩, ⟨.polynomial 63, [9, 86, 31, 23, 17, 87, 62], ⟨267, true, (47559/500000)⟩⟩, ⟨.polynomial 14, [68, 28, 36, 44, 8, 42, 60], ⟨137, true, (136417/1000000)⟩⟩, ⟨.polynomial 15, [79, 80, 75, 26, 18, 5, 57], ⟨146, true, (194383/1000000)⟩⟩, ⟨.polynomial 64, [86, 4, 42, 30, 14, 77, 48], ⟨78, true, (77451/500000)⟩⟩, ⟨.polynomial 18, [46, 77, 89, 81, 91, 79, 68], ⟨456, true, (197859/1000000)⟩⟩, ⟨.polynomial 19, [90, 3, 88, 80, 46, 78, 69], ⟨567, true, (27311/200000)⟩⟩, ⟨.polynomial 66, [74, 18, 90, 21, 10, 79, 40], ⟨15, true, (37493/250000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (37493/250000)⟩, ⟨567, true, (27311/200000)⟩, ⟨456, true, (197859/1000000)⟩, ⟨78, true, (77451/500000)⟩, ⟨146, true, (194383/1000000)⟩, ⟨137, true, (136417/1000000)⟩, ⟨267, true, (47559/500000)⟩, ⟨149, true, (25503/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [49, 42, 78, 35, 28, 81, 66], ⟨347, true, (103269/1000000)⟩⟩, ⟨.polynomial 68, [31, 48, 30, 86, 97, 44, 62], ⟨69, true, (51611/500000)⟩⟩, ⟨.polynomial 27, [37, 95, 1], ⟨34, true, (101631/250000)⟩⟩, ⟨.polynomial 28, [97, 95, 5], ⟨45, true, (383859/1000000)⟩⟩, ⟨.polynomial 31, [96, 94, 5], ⟨57, true, (64511/200000)⟩⟩, ⟨.polynomial 32, [95, 3, 50], ⟨79, true, (322823/1000000)⟩⟩, ⟨.polynomial 33, [50, 22, 86], ⟨123, true, (340303/1000000)⟩⟩, ⟨.polynomial 69, [95, 13, 83], ⟨246, true, (140559/500000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (140559/500000)⟩, ⟨123, true, (340303/1000000)⟩, ⟨79, true, (322823/1000000)⟩, ⟨57, true, (64511/200000)⟩, ⟨45, true, (383859/1000000)⟩, ⟨34, true, (101631/250000)⟩, ⟨69, true, (51611/500000)⟩, ⟨347, true, (103269/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [24, 14, 46], ⟨127, true, (305981/1000000)⟩⟩, ⟨.polynomial 70, [8, 88, 21], ⟨349, true, (366819/1000000)⟩⟩, ⟨.polynomial 36, [91, 46, 11], ⟨356, true, (353329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [84, 99, 104, 50, 28, 70], ⟨279, false, (612403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 1, 104, 31, 103, 21, 87], ⟨169, true, (96333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [85, 94, 8, 48, 13, 95], ⟨157, true, (204161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [86, 95, 9, 49, 47, 22], ⟨578, true, (110909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 96, 10, 50, 106, 24, 90], ⟨179, true, (1307/12500)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (1307/12500)⟩, ⟨578, true, (110909/1000000)⟩, ⟨157, true, (204161/1000000)⟩, ⟨169, true, (96333/1000000)⟩, ⟨279, false, (612403/1000000)⟩, ⟨356, true, (353329/1000000)⟩, ⟨349, true, (366819/1000000)⟩, ⟨127, true, (305981/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 96, 56, 35, 19, 58, 90], ⟨678, true, (25561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 97, 57, 36, 11, 96, 1], ⟨679, true, (64033/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [88, 20, 110, 112, 15, 52], ⟨36, true, (7689/50000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [72, 57, 109, 59, 116, 12, 56], ⟨236, true, (144629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 100, 36, 0, 51, 10, 27], ⟨469, true, (46529/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [84, 101, 37, 1, 46, 42, 96], ⟨569, true, (33721/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 26, 38, 14, 111, 105, 36], ⟨368, true, (10161/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [84, 36, 14, 111, 112, 106, 37], ⟨378, true, (11981/125000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (11981/125000)⟩, ⟨368, true, (10161/100000)⟩, ⟨569, true, (33721/200000)⟩, ⟨469, true, (46529/200000)⟩, ⟨236, true, (144629/1000000)⟩, ⟨36, true, (7689/50000)⟩, ⟨679, true, (64033/500000)⟩, ⟨678, true, (25561/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨378, true, (11981/125000)⟩, ⟨368, true, (10161/100000)⟩, ⟨569, true, (33721/200000)⟩, ⟨469, true, (46529/200000)⟩, ⟨236, true, (144629/1000000)⟩, ⟨36, true, (7689/50000)⟩, ⟨679, true, (64033/500000)⟩, ⟨678, true, (25561/250000)⟩, ⟨578, true, (110909/1000000)⟩, ⟨157, true, (204161/1000000)⟩, ⟨169, true, (96333/1000000)⟩, ⟨279, false, (612403/1000000)⟩, ⟨356, true, (353329/1000000)⟩, ⟨349, true, (366819/1000000)⟩, ⟨246, true, (140559/500000)⟩, ⟨123, true, (340303/1000000)⟩, ⟨57, true, (64511/200000)⟩, ⟨45, true, (383859/1000000)⟩, ⟨347, true, (103269/1000000)⟩, ⟨15, true, (37493/250000)⟩, ⟨567, true, (27311/200000)⟩, ⟨78, true, (77451/500000)⟩, ⟨146, true, (194383/1000000)⟩, ⟨267, true, (47559/500000)⟩, ⟨149, true, (25503/250000)⟩, ⟨358, true, (49583/500000)⟩, ⟨129, true, (19901/200000)⟩, ⟨38, true, (25393/250000)⟩, ⟨468, true, (80099/250000)⟩, ⟨259, true, (351689/1000000)⟩, ⟨235, true, (84399/250000)⟩, ⟨17, true, (64979/200000)⟩, ⟨24, true, (159949/500000)⟩, ⟨249, true, (726451/1000000)⟩, ⟨124, true, (44027/62500)⟩, ⟨35, true, (90453/125000)⟩, ⟨367, true, (61887/500000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 24, 25, 27, 28, 30, 31, 32, 34, 39, 44, 49, 50, 51, 54, 55, 56, 58, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [46, 61, 23, 73, 33, 3], ⟨479, true, (6843/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [47, 62, 24, 74, 30, 63, 3], ⟨579, true, (38157/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [47, 5, 72, 16, 36, 28], ⟨126, true, (106657/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [48, 6, 73, 17, 51, 16], ⟨369, false, (196333/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 10, 74, 27, 85, 35, 80], ⟨16, true, (25643/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [48, 66, 41, 23, 87, 37, 85], ⟨27, true, (68207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 5, 70, 24, 71, 28, 16], ⟨167, true, (104871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [45, 27, 43, 73, 75, 70, 35], ⟨478, true, (25409/200000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (25409/200000)⟩, ⟨167, true, (104871/1000000)⟩, ⟨27, true, (68207/500000)⟩, ⟨16, true, (25643/200000)⟩, ⟨369, false, (196333/500000)⟩, ⟨126, true, (106657/1000000)⟩, ⟨579, true, (38157/250000)⟩, ⟨479, true, (6843/40000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [48, 67, 16, 17, 38, 23, 82], ⟨237, true, (153861/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 68, 17, 18, 21, 74, 10], ⟨367, true, (124499/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [47, 17, 18, 30, 45, 15, 37], ⟨37, true, (212543/1000000)⟩⟩, ⟨.polynomial 40, [86, 1], ⟨35, true, (724349/1000000)⟩⟩, ⟨.polynomial 41, [87, 19], ⟨58, true, (351047/500000)⟩⟩, ⟨.polynomial 42, [74, 6], ⟨124, true, (704721/1000000)⟩⟩, ⟨.polynomial 43, [75, 20], ⟨249, true, (181979/250000)⟩⟩, ⟨.polynomial 44, [9, 93, 88], ⟨24, true, (161207/500000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (161207/500000)⟩, ⟨249, true, (181979/250000)⟩, ⟨124, true, (704721/1000000)⟩, ⟨58, true, (351047/500000)⟩, ⟨35, true, (724349/1000000)⟩, ⟨37, true, (212543/1000000)⟩, ⟨367, true, (124499/1000000)⟩, ⟨237, true, (153861/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [5, 94, 34], ⟨34, true, (102203/250000)⟩⟩, ⟨.polynomial 46, [22, 12, 82], ⟨13, true, (74999/200000)⟩⟩, ⟨.polynomial 47, [97, 13, 40], ⟨14, true, (207799/500000)⟩⟩, ⟨.polynomial 48, [97, 40, 11], ⟨48, true, (374947/1000000)⟩⟩, ⟨.polynomial 49, [15, 95, 13], ⟨17, true, (163043/500000)⟩⟩, ⟨.polynomial 50, [12, 92, 87], ⟨235, true, (339861/1000000)⟩⟩, ⟨.polynomial 51, [26, 19, 87], ⟨123, true, (172143/500000)⟩⟩, ⟨.polynomial 52, [95, 93, 25], ⟨259, true, (70921/200000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (70921/200000)⟩, ⟨123, true, (172143/500000)⟩, ⟨235, true, (339861/1000000)⟩, ⟨17, true, (163043/500000)⟩, ⟨48, true, (374947/1000000)⟩, ⟨14, true, (207799/500000)⟩, ⟨13, true, (74999/200000)⟩, ⟨34, true, (102203/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [21, 47, 17], ⟨127, true, (153323/500000)⟩⟩, ⟨.polynomial 54, [43, 15, 86], ⟨346, true, (5012/15625)⟩⟩, ⟨.polynomial 55, [92, 16, 46], ⟨356, true, (177027/500000)⟩⟩, ⟨.polynomial 56, [93, 91, 25], ⟨359, true, (84657/250000)⟩⟩, ⟨.polynomial 57, [89, 20, 35], ⟨468, true, (322289/1000000)⟩⟩, ⟨.polynomial 3, [12, 106, 17, 108, 85], ⟨36, true, (15419/100000)⟩⟩, ⟨.polynomial 4, [109, 17, 10, 107, 86], ⟨68, true, (73277/500000)⟩⟩, ⟨.polynomial 5, [17, 101, 45, 57, 76], ⟨126, true, (1667/15625)⟩⟩]
def state29 : List Endpoint := [⟨126, true, (1667/15625)⟩, ⟨68, true, (73277/500000)⟩, ⟨36, true, (15419/100000)⟩, ⟨468, true, (322289/1000000)⟩, ⟨359, true, (84657/250000)⟩, ⟨356, true, (177027/500000)⟩, ⟨346, true, (5012/15625)⟩, ⟨127, true, (153323/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 6, [114, 57, 20, 106, 82], ⟨38, true, (10171/100000)⟩⟩, ⟨.polynomial 7, [10, 101, 107, 102, 84], ⟨138, true, (15053/125000)⟩⟩, ⟨.polynomial 60, [20, 95, 107, 56, 80], ⟨147, true, (80187/500000)⟩⟩, ⟨.polynomial 61, [108, 38, 20, 96, 81], ⟨479, true, (21417/125000)⟩⟩, ⟨.polynomial 62, [24, 96, 55, 8, 77], ⟨59, true, (134797/1000000)⟩⟩, ⟨.polynomial 8, [118, 61, 113, 23, 92], ⟨129, true, (99637/1000000)⟩⟩, ⟨.polynomial 9, [20, 98, 114, 105, 91], ⟨139, true, (62461/500000)⟩⟩, ⟨.polynomial 11, [6, 102, 26, 107, 93], ⟨358, true, (24819/250000)⟩⟩]
def state30 : List Endpoint := [⟨358, true, (24819/250000)⟩, ⟨139, true, (62461/500000)⟩, ⟨129, true, (99637/1000000)⟩, ⟨59, true, (134797/1000000)⟩, ⟨479, true, (21417/125000)⟩, ⟨147, true, (80187/500000)⟩, ⟨138, true, (15053/125000)⟩, ⟨38, true, (10171/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨358, true, (24819/250000)⟩, ⟨139, true, (62461/500000)⟩, ⟨129, true, (99637/1000000)⟩, ⟨59, true, (134797/1000000)⟩, ⟨479, true, (21417/125000)⟩, ⟨147, true, (80187/500000)⟩, ⟨138, true, (15053/125000)⟩, ⟨38, true, (10171/100000)⟩, ⟨126, true, (1667/15625)⟩, ⟨68, true, (73277/500000)⟩, ⟨36, true, (15419/100000)⟩, ⟨468, true, (322289/1000000)⟩, ⟨359, true, (84657/250000)⟩, ⟨356, true, (177027/500000)⟩, ⟨346, true, (5012/15625)⟩, ⟨127, true, (153323/500000)⟩, ⟨259, true, (70921/200000)⟩, ⟨235, true, (339861/1000000)⟩, ⟨17, true, (163043/500000)⟩, ⟨48, true, (374947/1000000)⟩, ⟨14, true, (207799/500000)⟩, ⟨24, true, (161207/500000)⟩, ⟨249, true, (181979/250000)⟩, ⟨124, true, (704721/1000000)⟩, ⟨58, true, (351047/500000)⟩, ⟨35, true, (724349/1000000)⟩, ⟨37, true, (212543/1000000)⟩, ⟨367, true, (124499/1000000)⟩, ⟨237, true, (153861/1000000)⟩, ⟨167, true, (104871/1000000)⟩, ⟨16, true, (25643/200000)⟩, ⟨369, false, (196333/500000)⟩, ⟨378, true, (11981/125000)⟩, ⟨469, true, (46529/200000)⟩, ⟨236, true, (144629/1000000)⟩, ⟨679, true, (64033/500000)⟩, ⟨678, true, (25561/250000)⟩, ⟨169, true, (96333/1000000)⟩, ⟨57, true, (64511/200000)⟩, ⟨45, true, (383859/1000000)⟩, ⟨15, true, (37493/250000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 40, 43, 44, 46, 47, 50, 56, 57, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [22, 63, 2, 65, 48], ⟨149, true, (102209/1000000)⟩⟩, ⟨.polynomial 63, [9, 82, 30, 22, 16, 83, 59], ⟨267, true, (95953/1000000)⟩⟩, ⟨.polynomial 14, [64, 27, 34, 42, 8, 40, 58], ⟨137, true, (137573/1000000)⟩⟩, ⟨.polynomial 15, [75, 76, 71, 25, 17, 5, 55], ⟨146, true, (195377/1000000)⟩⟩, ⟨.polynomial 64, [82, 4, 40, 29, 13, 73, 46], ⟨78, true, (31207/200000)⟩⟩, ⟨.polynomial 18, [44, 73, 85, 77, 87, 75, 65], ⟨456, true, (99041/500000)⟩⟩, ⟨.polynomial 19, [86, 3, 84, 76, 44, 74, 66], ⟨567, true, (68459/500000)⟩⟩, ⟨.polynomial 66, [70, 17, 86, 20, 10, 75, 38], ⟨15, true, (152299/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (152299/1000000)⟩, ⟨567, true, (68459/500000)⟩, ⟨456, true, (99041/500000)⟩, ⟨78, true, (31207/200000)⟩, ⟨146, true, (195377/1000000)⟩, ⟨137, true, (137573/1000000)⟩, ⟨267, true, (95953/1000000)⟩, ⟨149, true, (102209/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [47, 40, 74, 34, 27, 77, 64], ⟨347, true, (104311/1000000)⟩⟩, ⟨.polynomial 68, [30, 46, 29, 82, 93, 42, 60], ⟨69, true, (104217/1000000)⟩⟩, ⟨.polynomial 27, [36, 91, 1], ⟨34, true, (204927/500000)⟩⟩, ⟨.polynomial 28, [93, 91, 5], ⟨45, true, (192041/500000)⟩⟩, ⟨.polynomial 31, [92, 90, 5], ⟨57, true, (161459/500000)⟩⟩, ⟨.polynomial 32, [91, 3, 48], ⟨79, true, (325283/1000000)⟩⟩, ⟨.polynomial 33, [48, 22, 82], ⟨123, true, (344317/1000000)⟩⟩, ⟨.polynomial 69, [91, 13, 79], ⟨246, true, (281953/1000000)⟩⟩]
def state32 : List Endpoint := [⟨246, true, (281953/1000000)⟩, ⟨123, true, (344317/1000000)⟩, ⟨79, true, (325283/1000000)⟩, ⟨57, true, (161459/500000)⟩, ⟨45, true, (192041/500000)⟩, ⟨34, true, (204927/500000)⟩, ⟨69, true, (104217/1000000)⟩, ⟨347, true, (104311/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 35, [24, 14, 45], ⟨127, true, (38439/125000)⟩⟩, ⟨.polynomial 71, [15, 90, 52], ⟨279, true, (317019/1000000)⟩⟩, ⟨.polynomial 70, [9, 85, 22], ⟨349, true, (368647/1000000)⟩⟩, ⟨.polynomial 36, [88, 46, 12], ⟨356, true, (354417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 0, 100, 30, 99, 21, 83], ⟨169, true, (96387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 90, 8, 47, 13, 91], ⟨157, true, (10231/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 91, 9, 48, 46, 22], ⟨578, true, (11107/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 92, 10, 49, 102, 24, 86], ⟨179, true, (2619/25000)⟩⟩]
def state33 : List Endpoint := [⟨179, true, (2619/25000)⟩, ⟨578, true, (11107/100000)⟩, ⟨157, true, (10231/50000)⟩, ⟨169, true, (96387/1000000)⟩, ⟨356, true, (354417/1000000)⟩, ⟨349, true, (368647/1000000)⟩, ⟨279, true, (317019/1000000)⟩, ⟨127, true, (38439/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 92, 54, 34, 19, 56, 86], ⟨678, true, (20487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 93, 55, 35, 11, 92, 1], ⟨679, true, (64239/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [85, 20, 106, 108, 15, 51], ⟨36, true, (38583/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [70, 56, 105, 57, 112, 12, 55], ⟨236, true, (145843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 96, 36, 0, 50, 9, 27], ⟨469, true, (29181/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 97, 37, 1, 45, 41, 92], ⟨569, true, (169569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 26, 38, 14, 107, 101, 36], ⟨368, true, (101821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [82, 36, 14, 107, 108, 102, 37], ⟨378, true, (95909/1000000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (95909/1000000)⟩, ⟨368, true, (101821/1000000)⟩, ⟨569, true, (169569/1000000)⟩, ⟨469, true, (29181/125000)⟩, ⟨236, true, (145843/1000000)⟩, ⟨36, true, (38583/250000)⟩, ⟨679, true, (64239/500000)⟩, ⟨678, true, (20487/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨378, true, (95909/1000000)⟩, ⟨368, true, (101821/1000000)⟩, ⟨569, true, (169569/1000000)⟩, ⟨469, true, (29181/125000)⟩, ⟨236, true, (145843/1000000)⟩, ⟨36, true, (38583/250000)⟩, ⟨679, true, (64239/500000)⟩, ⟨678, true, (20487/200000)⟩, ⟨578, true, (11107/100000)⟩, ⟨157, true, (10231/50000)⟩, ⟨169, true, (96387/1000000)⟩, ⟨356, true, (354417/1000000)⟩, ⟨349, true, (368647/1000000)⟩, ⟨279, true, (317019/1000000)⟩, ⟨246, true, (281953/1000000)⟩, ⟨123, true, (344317/1000000)⟩, ⟨57, true, (161459/500000)⟩, ⟨45, true, (192041/500000)⟩, ⟨347, true, (104311/1000000)⟩, ⟨15, true, (152299/1000000)⟩, ⟨567, true, (68459/500000)⟩, ⟨78, true, (31207/200000)⟩, ⟨146, true, (195377/1000000)⟩, ⟨267, true, (95953/1000000)⟩, ⟨149, true, (102209/1000000)⟩, ⟨358, true, (24819/250000)⟩, ⟨129, true, (99637/1000000)⟩, ⟨38, true, (10171/100000)⟩, ⟨468, true, (322289/1000000)⟩, ⟨259, true, (70921/200000)⟩, ⟨235, true, (339861/1000000)⟩, ⟨17, true, (163043/500000)⟩, ⟨24, true, (161207/500000)⟩, ⟨249, true, (181979/250000)⟩, ⟨124, true, (704721/1000000)⟩, ⟨35, true, (724349/1000000)⟩, ⟨367, true, (124499/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 24, 25, 27, 28, 30, 31, 32, 34, 39, 43, 48, 49, 50, 53, 54, 55, 57, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [46, 60, 23, 72, 33, 3], ⟨479, true, (4287/25000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [47, 61, 24, 73, 30, 62, 3], ⟨579, true, (3833/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [47, 5, 71, 16, 36, 28], ⟨126, true, (4273/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [48, 6, 72, 17, 51, 15], ⟨369, false, (78351/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [49, 7, 73, 18, 51, 28], ⟨146, false, (468663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [50, 4, 18, 77, 50], ⟨279, false, (122403/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 12, 75, 29, 86, 37, 81], ⟨16, true, (128419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [50, 67, 43, 25, 88, 39, 86], ⟨27, true, (2143/15625)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (2143/15625)⟩, ⟨16, true, (128419/1000000)⟩, ⟨279, false, (122403/200000)⟩, ⟨146, false, (468663/1000000)⟩, ⟨369, false, (78351/200000)⟩, ⟨126, true, (4273/40000)⟩, ⟨579, true, (3833/25000)⟩, ⟨479, true, (4287/25000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 7, 71, 26, 72, 30, 18], ⟨167, true, (52497/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 29, 45, 74, 76, 71, 37], ⟨478, true, (127329/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 68, 18, 19, 40, 25, 83], ⟨237, true, (77353/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 69, 19, 20, 22, 75, 12], ⟨367, true, (62339/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [49, 19, 20, 32, 47, 17, 39], ⟨37, true, (106527/500000)⟩⟩, ⟨.polynomial 40, [87, 1], ⟨35, true, (45283/62500)⟩⟩, ⟨.polynomial 41, [88, 21], ⟨58, true, (140457/200000)⟩⟩, ⟨.polynomial 42, [75, 6], ⟨124, true, (176211/250000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (176211/250000)⟩, ⟨58, true, (140457/200000)⟩, ⟨35, true, (45283/62500)⟩, ⟨37, true, (106527/500000)⟩, ⟨367, true, (62339/500000)⟩, ⟨237, true, (77353/500000)⟩, ⟨478, true, (127329/1000000)⟩, ⟨167, true, (52497/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [76, 22], ⟨249, true, (91041/125000)⟩⟩, ⟨.polynomial 44, [9, 94, 89], ⟨24, true, (20197/62500)⟩⟩, ⟨.polynomial 45, [5, 95, 36], ⟨34, true, (82073/200000)⟩⟩, ⟨.polynomial 47, [97, 12, 41], ⟨14, true, (104199/250000)⟩⟩, ⟨.polynomial 48, [97, 41, 10], ⟨48, true, (94091/250000)⟩⟩, ⟨.polynomial 49, [14, 95, 12], ⟨17, true, (326413/1000000)⟩⟩, ⟨.polynomial 50, [11, 92, 87], ⟨235, true, (170353/500000)⟩⟩, ⟨.polynomial 51, [27, 20, 87], ⟨123, true, (86417/250000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (86417/250000)⟩, ⟨235, true, (170353/500000)⟩, ⟨17, true, (326413/1000000)⟩, ⟨48, true, (94091/250000)⟩, ⟨14, true, (104199/250000)⟩, ⟨34, true, (82073/200000)⟩, ⟨24, true, (20197/62500)⟩, ⟨249, true, (91041/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [95, 93, 26], ⟨259, true, (355569/1000000)⟩⟩, ⟨.polynomial 53, [22, 48, 16], ⟨127, true, (76943/250000)⟩⟩, ⟨.polynomial 54, [44, 14, 86], ⟨346, true, (321989/1000000)⟩⟩, ⟨.polynomial 55, [92, 15, 47], ⟨356, true, (88649/250000)⟩⟩, ⟨.polynomial 56, [93, 91, 26], ⟨359, true, (8483/25000)⟩⟩, ⟨.polynomial 57, [89, 19, 36], ⟨468, true, (80691/250000)⟩⟩, ⟨.polynomial 3, [11, 106, 16, 108, 85], ⟨36, true, (77213/500000)⟩⟩, ⟨.polynomial 4, [109, 16, 10, 107, 86], ⟨68, true, (146773/1000000)⟩⟩]
def state38 : List Endpoint := [⟨68, true, (146773/1000000)⟩, ⟨36, true, (77213/500000)⟩, ⟨468, true, (80691/250000)⟩, ⟨359, true, (8483/25000)⟩, ⟨356, true, (88649/250000)⟩, ⟨346, true, (321989/1000000)⟩, ⟨127, true, (76943/250000)⟩, ⟨259, true, (355569/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 5, [16, 101, 46, 58, 77], ⟨126, true, (53419/500000)⟩⟩, ⟨.polynomial 6, [114, 58, 19, 106, 83], ⟨38, true, (50873/500000)⟩⟩, ⟨.polynomial 7, [10, 101, 107, 102, 85], ⟨138, true, (120619/1000000)⟩⟩, ⟨.polynomial 60, [19, 95, 107, 57, 81], ⟨147, true, (160573/1000000)⟩⟩, ⟨.polynomial 61, [108, 39, 19, 96, 82], ⟨479, true, (171553/1000000)⟩⟩, ⟨.polynomial 62, [23, 96, 56, 8, 78], ⟨59, true, (27167/200000)⟩⟩, ⟨.polynomial 8, [118, 62, 113, 22, 92], ⟨129, true, (99677/1000000)⟩⟩, ⟨.polynomial 72, [107, 49, 103, 63, 34], ⟨139, true, (62619/500000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (62619/500000)⟩, ⟨129, true, (99677/1000000)⟩, ⟨59, true, (27167/200000)⟩, ⟨479, true, (171553/1000000)⟩, ⟨147, true, (160573/1000000)⟩, ⟨138, true, (120619/1000000)⟩, ⟨38, true, (50873/500000)⟩, ⟨126, true, (53419/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨139, true, (62619/500000)⟩, ⟨129, true, (99677/1000000)⟩, ⟨59, true, (27167/200000)⟩, ⟨479, true, (171553/1000000)⟩, ⟨147, true, (160573/1000000)⟩, ⟨138, true, (120619/1000000)⟩, ⟨38, true, (50873/500000)⟩, ⟨126, true, (53419/500000)⟩, ⟨68, true, (146773/1000000)⟩, ⟨36, true, (77213/500000)⟩, ⟨468, true, (80691/250000)⟩, ⟨359, true, (8483/25000)⟩, ⟨356, true, (88649/250000)⟩, ⟨346, true, (321989/1000000)⟩, ⟨127, true, (76943/250000)⟩, ⟨259, true, (355569/1000000)⟩, ⟨235, true, (170353/500000)⟩, ⟨17, true, (326413/1000000)⟩, ⟨48, true, (94091/250000)⟩, ⟨14, true, (104199/250000)⟩, ⟨24, true, (20197/62500)⟩, ⟨249, true, (91041/125000)⟩, ⟨124, true, (176211/250000)⟩, ⟨58, true, (140457/200000)⟩, ⟨35, true, (45283/62500)⟩, ⟨37, true, (106527/500000)⟩, ⟨367, true, (62339/500000)⟩, ⟨237, true, (77353/500000)⟩, ⟨167, true, (52497/500000)⟩, ⟨16, true, (128419/1000000)⟩, ⟨369, false, (78351/200000)⟩, ⟨378, true, (95909/1000000)⟩, ⟨469, true, (29181/125000)⟩, ⟨236, true, (145843/1000000)⟩, ⟨679, true, (64239/500000)⟩, ⟨678, true, (20487/200000)⟩, ⟨169, true, (96387/1000000)⟩, ⟨57, true, (161459/500000)⟩, ⟨45, true, (192041/500000)⟩, ⟨15, true, (152299/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 36, 40, 43, 44, 46, 47, 50, 56, 57, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 11, [6, 65, 23, 70, 56], ⟨358, true, (12413/125000)⟩⟩, ⟨.polynomial 12, [22, 63, 2, 65, 48], ⟨149, true, (20453/200000)⟩⟩, ⟨.polynomial 63, [9, 82, 30, 22, 16, 83, 59], ⟨267, true, (48133/500000)⟩⟩, ⟨.polynomial 14, [64, 27, 34, 42, 8, 40, 58], ⟨137, true, (137979/1000000)⟩⟩, ⟨.polynomial 15, [75, 76, 71, 25, 17, 5, 55], ⟨146, true, (195607/1000000)⟩⟩, ⟨.polynomial 64, [82, 4, 40, 29, 13, 73, 46], ⟨78, true, (39081/250000)⟩⟩, ⟨.polynomial 18, [44, 73, 85, 77, 87, 75, 65], ⟨456, true, (99057/500000)⟩⟩, ⟨.polynomial 19, [86, 3, 84, 76, 44, 74, 66], ⟨567, true, (137027/1000000)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (137027/1000000)⟩, ⟨456, true, (99057/500000)⟩, ⟨78, true, (39081/250000)⟩, ⟨146, true, (195607/1000000)⟩, ⟨137, true, (137979/1000000)⟩, ⟨267, true, (48133/500000)⟩, ⟨149, true, (20453/200000)⟩, ⟨358, true, (12413/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [70, 17, 86, 20, 10, 75, 38], ⟨15, true, (38271/250000)⟩⟩, ⟨.polynomial 67, [47, 40, 74, 34, 27, 77, 64], ⟨347, true, (104567/1000000)⟩⟩, ⟨.polynomial 68, [30, 46, 29, 82, 93, 42, 60], ⟨69, true, (10453/100000)⟩⟩, ⟨.polynomial 27, [36, 91, 1], ⟨34, true, (410621/1000000)⟩⟩, ⟨.polynomial 28, [93, 91, 5], ⟨45, true, (192057/500000)⟩⟩, ⟨.polynomial 31, [92, 90, 5], ⟨57, true, (323027/1000000)⟩⟩, ⟨.polynomial 32, [91, 3, 48], ⟨79, true, (40751/125000)⟩⟩, ⟨.polynomial 33, [48, 22, 82], ⟨123, true, (345681/1000000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (345681/1000000)⟩, ⟨79, true, (40751/125000)⟩, ⟨57, true, (323027/1000000)⟩, ⟨45, true, (192057/500000)⟩, ⟨34, true, (410621/1000000)⟩, ⟨69, true, (10453/100000)⟩, ⟨347, true, (104567/1000000)⟩, ⟨15, true, (38271/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 69, [91, 13, 79], ⟨246, true, (141133/500000)⟩⟩, ⟨.polynomial 35, [24, 14, 45], ⟨127, true, (154049/500000)⟩⟩, ⟨.polynomial 71, [15, 90, 52], ⟨279, true, (19859/62500)⟩⟩, ⟨.polynomial 70, [9, 85, 22], ⟨349, true, (2307/6250)⟩⟩, ⟨.polynomial 36, [88, 46, 12], ⟨356, true, (70941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 0, 100, 30, 99, 21, 83], ⟨169, true, (4821/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 90, 8, 47, 13, 91], ⟨157, true, (204767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 91, 9, 48, 46, 22], ⟨578, true, (111113/1000000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (111113/1000000)⟩, ⟨157, true, (204767/1000000)⟩, ⟨169, true, (4821/50000)⟩, ⟨356, true, (70941/200000)⟩, ⟨349, true, (2307/6250)⟩, ⟨279, true, (19859/62500)⟩, ⟨127, true, (154049/500000)⟩, ⟨246, true, (141133/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 92, 10, 49, 102, 24, 86], ⟨179, true, (104881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 92, 54, 34, 19, 56, 86], ⟨678, true, (102489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 93, 55, 35, 11, 92, 1], ⟨679, true, (128613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [85, 20, 106, 108, 15, 51], ⟨36, true, (154461/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [70, 56, 105, 57, 112, 12, 55], ⟨236, true, (146263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 96, 36, 0, 50, 9, 27], ⟨469, true, (116841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 97, 37, 1, 45, 41, 92], ⟨569, true, (10617/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 26, 38, 14, 107, 101, 36], ⟨368, true, (50947/500000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (50947/500000)⟩, ⟨569, true, (10617/62500)⟩, ⟨469, true, (116841/500000)⟩, ⟨236, true, (146263/1000000)⟩, ⟨36, true, (154461/1000000)⟩, ⟨679, true, (128613/1000000)⟩, ⟨678, true, (102489/1000000)⟩, ⟨179, true, (104881/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨368, true, (50947/500000)⟩, ⟨569, true, (10617/62500)⟩, ⟨469, true, (116841/500000)⟩, ⟨236, true, (146263/1000000)⟩, ⟨36, true, (154461/1000000)⟩, ⟨679, true, (128613/1000000)⟩, ⟨678, true, (102489/1000000)⟩, ⟨578, true, (111113/1000000)⟩, ⟨157, true, (204767/1000000)⟩, ⟨169, true, (4821/50000)⟩, ⟨356, true, (70941/200000)⟩, ⟨349, true, (2307/6250)⟩, ⟨279, true, (19859/62500)⟩, ⟨127, true, (154049/500000)⟩, ⟨246, true, (141133/500000)⟩, ⟨123, true, (345681/1000000)⟩, ⟨57, true, (323027/1000000)⟩, ⟨45, true, (192057/500000)⟩, ⟨347, true, (104567/1000000)⟩, ⟨15, true, (38271/250000)⟩, ⟨567, true, (137027/1000000)⟩, ⟨78, true, (39081/250000)⟩, ⟨146, true, (195607/1000000)⟩, ⟨267, true, (48133/500000)⟩, ⟨149, true, (20453/200000)⟩, ⟨358, true, (12413/125000)⟩, ⟨129, true, (99677/1000000)⟩, ⟨147, true, (160573/1000000)⟩, ⟨138, true, (120619/1000000)⟩, ⟨38, true, (50873/500000)⟩, ⟨468, true, (80691/250000)⟩, ⟨259, true, (355569/1000000)⟩, ⟨235, true, (170353/500000)⟩, ⟨17, true, (326413/1000000)⟩, ⟨24, true, (20197/62500)⟩, ⟨249, true, (91041/125000)⟩, ⟨124, true, (176211/250000)⟩, ⟨35, true, (45283/62500)⟩, ⟨367, true, (62339/500000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 31, 33, 36, 37, 38, 42, 47, 48, 49, 52, 53, 54, 56, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 27, 13, 74, 75, 69, 28], ⟨378, true, (9593/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [49, 63, 24, 75, 36, 3], ⟨479, true, (34319/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [50, 64, 25, 76, 33, 65, 3], ⟨579, true, (76773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [50, 5, 74, 17, 39, 29], ⟨126, true, (106887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [51, 6, 75, 18, 54, 15], ⟨369, false, (97859/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [52, 7, 76, 19, 54, 29], ⟨146, false, (93659/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [53, 4, 18, 80, 53], ⟨279, false, (6119/10000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 12, 78, 30, 89, 40, 84], ⟨16, true, (5139/40000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (5139/40000)⟩, ⟨279, false, (6119/10000)⟩, ⟨146, false, (93659/200000)⟩, ⟨369, false, (97859/250000)⟩, ⟨126, true, (106887/1000000)⟩, ⟨579, true, (76773/500000)⟩, ⟨479, true, (34319/200000)⟩, ⟨378, true, (9593/100000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [53, 70, 46, 26, 91, 42, 89], ⟨27, true, (68679/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 7, 74, 27, 75, 31, 18], ⟨167, true, (52513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 30, 48, 77, 79, 74, 40], ⟨478, true, (637/5000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [53, 71, 18, 19, 43, 26, 86], ⟨237, true, (77499/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [54, 72, 19, 20, 22, 78, 12], ⟨367, true, (124731/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [52, 19, 20, 33, 50, 17, 42], ⟨37, true, (53297/250000)⟩⟩, ⟨.polynomial 40, [90, 1], ⟨35, true, (724581/1000000)⟩⟩, ⟨.polynomial 41, [91, 21], ⟨58, true, (702339/1000000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (702339/1000000)⟩, ⟨35, true, (724581/1000000)⟩, ⟨37, true, (53297/250000)⟩, ⟨367, true, (124731/1000000)⟩, ⟨237, true, (77499/500000)⟩, ⟨478, true, (637/5000)⟩, ⟨167, true, (52513/500000)⟩, ⟨27, true, (68679/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 42, [78, 6], ⟨124, true, (176219/250000)⟩⟩, ⟨.polynomial 43, [79, 22], ⟨249, true, (728463/1000000)⟩⟩, ⟨.polynomial 44, [9, 97, 92], ⟨24, true, (161679/500000)⟩⟩, ⟨.polynomial 45, [5, 98, 37], ⟨34, true, (82151/200000)⟩⟩, ⟨.polynomial 47, [100, 12, 42], ⟨14, true, (208541/500000)⟩⟩, ⟨.polynomial 48, [100, 42, 10], ⟨48, true, (94181/250000)⟩⟩, ⟨.polynomial 49, [14, 98, 12], ⟨17, true, (326501/1000000)⟩⟩, ⟨.polynomial 50, [11, 95, 90], ⟨235, true, (170499/500000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (170499/500000)⟩, ⟨17, true, (326501/1000000)⟩, ⟨48, true, (94181/250000)⟩, ⟨14, true, (208541/500000)⟩, ⟨34, true, (82151/200000)⟩, ⟨24, true, (161679/500000)⟩, ⟨249, true, (728463/1000000)⟩, ⟨124, true, (176219/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [27, 20, 90], ⟨123, true, (6923/20000)⟩⟩, ⟨.polynomial 52, [98, 96, 26], ⟨259, true, (11121/31250)⟩⟩, ⟨.polynomial 53, [22, 49, 16], ⟨127, true, (308179/1000000)⟩⟩, ⟨.polynomial 54, [45, 14, 89], ⟨346, true, (161149/500000)⟩⟩, ⟨.polynomial 55, [95, 15, 48], ⟨356, true, (177379/500000)⟩⟩, ⟨.polynomial 56, [96, 94, 26], ⟨359, true, (169773/500000)⟩⟩, ⟨.polynomial 57, [92, 19, 36], ⟨468, true, (322889/1000000)⟩⟩, ⟨.polynomial 3, [11, 109, 16, 111, 88], ⟨36, true, (77243/500000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (77243/500000)⟩, ⟨468, true, (322889/1000000)⟩, ⟨359, true, (169773/500000)⟩, ⟨356, true, (177379/500000)⟩, ⟨346, true, (161149/500000)⟩, ⟨127, true, (308179/1000000)⟩, ⟨259, true, (11121/31250)⟩, ⟨123, true, (6923/20000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨36, true, (77243/500000)⟩, ⟨468, true, (322889/1000000)⟩, ⟨359, true, (169773/500000)⟩, ⟨356, true, (177379/500000)⟩, ⟨346, true, (161149/500000)⟩, ⟨127, true, (308179/1000000)⟩, ⟨259, true, (11121/31250)⟩, ⟨123, true, (6923/20000)⟩, ⟨235, true, (170499/500000)⟩, ⟨17, true, (326501/1000000)⟩, ⟨48, true, (94181/250000)⟩, ⟨14, true, (208541/500000)⟩, ⟨24, true, (161679/500000)⟩, ⟨249, true, (728463/1000000)⟩, ⟨124, true, (176219/250000)⟩, ⟨58, true, (702339/1000000)⟩, ⟨35, true, (724581/1000000)⟩, ⟨37, true, (53297/250000)⟩, ⟨367, true, (124731/1000000)⟩, ⟨237, true, (77499/500000)⟩, ⟨167, true, (52513/500000)⟩, ⟨16, true, (5139/40000)⟩, ⟨146, false, (93659/200000)⟩, ⟨369, false, (97859/250000)⟩, ⟨378, true, (9593/100000)⟩, ⟨469, true, (116841/500000)⟩, ⟨236, true, (146263/1000000)⟩, ⟨679, true, (128613/1000000)⟩, ⟨678, true, (102489/1000000)⟩, ⟨169, true, (4821/50000)⟩, ⟨246, true, (141133/500000)⟩, ⟨57, true, (323027/1000000)⟩, ⟨45, true, (192057/500000)⟩, ⟨15, true, (38271/250000)⟩, ⟨146, true, (195607/1000000)⟩, ⟨149, true, (20453/200000)⟩, ⟨358, true, (12413/125000)⟩, ⟨129, true, (99677/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 31, 34, 35, 37, 38, 41, 46, 48, 49, 51, 54, 56, 57, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 4, [79, 15, 10, 77, 56], ⟨68, true, (146829/1000000)⟩⟩, ⟨.polynomial 5, [15, 71, 31, 38, 47], ⟨126, true, (10689/100000)⟩⟩, ⟨.polynomial 6, [84, 38, 18, 76, 53], ⟨38, true, (25439/250000)⟩⟩, ⟨.polynomial 7, [10, 71, 77, 72, 55], ⟨138, true, (120687/1000000)⟩⟩, ⟨.polynomial 60, [18, 65, 77, 38, 51], ⟨147, true, (8031/50000)⟩⟩, ⟨.polynomial 61, [78, 30, 18, 66, 52], ⟨479, true, (171619/1000000)⟩⟩, ⟨.polynomial 62, [22, 66, 39, 8, 48], ⟨59, true, (17023/125000)⟩⟩, ⟨.polynomial 8, [88, 42, 83, 21, 62], ⟨129, true, (12461/125000)⟩⟩]
def state48 : List Endpoint := [⟨129, true, (12461/125000)⟩, ⟨59, true, (17023/125000)⟩, ⟨479, true, (171619/1000000)⟩, ⟨147, true, (8031/50000)⟩, ⟨138, true, (120687/1000000)⟩, ⟨38, true, (25439/250000)⟩, ⟨126, true, (10689/100000)⟩, ⟨68, true, (146829/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 72, [77, 37, 73, 43, 30], ⟨139, true, (125383/1000000)⟩⟩, ⟨.polynomial 11, [6, 72, 24, 77, 63], ⟨358, true, (6207/62500)⟩⟩, ⟨.polynomial 12, [23, 70, 2, 72, 55], ⟨149, true, (102283/1000000)⟩⟩, ⟨.polynomial 63, [9, 89, 31, 23, 16, 90, 66], ⟨267, true, (19273/200000)⟩⟩, ⟨.polynomial 14, [71, 28, 36, 45, 8, 43, 65], ⟨137, true, (69057/500000)⟩⟩, ⟨.polynomial 15, [82, 83, 78, 26, 17, 5, 62], ⟨146, true, (195669/1000000)⟩⟩, ⟨.polynomial 64, [89, 4, 42, 30, 13, 80, 53], ⟨78, true, (78203/500000)⟩⟩, ⟨.polynomial 18, [47, 80, 92, 84, 94, 82, 72], ⟨456, true, (99059/500000)⟩⟩]
def state49 : List Endpoint := [⟨456, true, (99059/500000)⟩, ⟨78, true, (78203/500000)⟩, ⟨146, true, (195669/1000000)⟩, ⟨137, true, (69057/500000)⟩, ⟨267, true, (19273/200000)⟩, ⟨149, true, (102283/1000000)⟩, ⟨358, true, (6207/62500)⟩, ⟨139, true, (125383/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [93, 3, 91, 83, 47, 81, 73], ⟨567, true, (137061/1000000)⟩⟩, ⟨.polynomial 66, [77, 17, 93, 20, 10, 82, 40], ⟨15, true, (30669/200000)⟩⟩, ⟨.polynomial 67, [50, 42, 81, 35, 28, 84, 71], ⟨347, true, (13079/125000)⟩⟩, ⟨.polynomial 68, [31, 48, 30, 89, 100, 44, 67], ⟨69, true, (5231/50000)⟩⟩, ⟨.polynomial 27, [37, 98, 1], ⟨34, true, (20541/50000)⟩⟩, ⟨.polynomial 28, [100, 98, 5], ⟨45, true, (192059/500000)⟩⟩, ⟨.polynomial 31, [99, 97, 5], ⟨57, true, (323061/1000000)⟩⟩, ⟨.polynomial 32, [98, 3, 50], ⟨79, true, (326233/1000000)⟩⟩]
def state50 : List Endpoint := [⟨79, true, (326233/1000000)⟩, ⟨57, true, (323061/1000000)⟩, ⟨45, true, (192059/500000)⟩, ⟨34, true, (20541/50000)⟩, ⟨69, true, (5231/50000)⟩, ⟨347, true, (13079/125000)⟩, ⟨15, true, (30669/200000)⟩, ⟨567, true, (137061/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [50, 22, 89], ⟨123, true, (346153/1000000)⟩⟩, ⟨.polynomial 69, [98, 13, 86], ⟨246, true, (56473/200000)⟩⟩, ⟨.polynomial 35, [24, 14, 46], ⟨127, true, (308281/1000000)⟩⟩, ⟨.polynomial 71, [15, 97, 54], ⟨279, true, (158989/500000)⟩⟩, ⟨.polynomial 70, [9, 92, 22], ⟨349, true, (369251/1000000)⟩⟩, ⟨.polynomial 36, [95, 47, 12], ⟨356, true, (44349/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 0, 107, 30, 106, 21, 90], ⟨169, true, (19287/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 97, 8, 48, 13, 98], ⟨157, true, (40963/200000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (40963/200000)⟩, ⟨169, true, (19287/200000)⟩, ⟨356, true, (44349/125000)⟩, ⟨349, true, (369251/1000000)⟩, ⟨279, true, (158989/500000)⟩, ⟨127, true, (308281/1000000)⟩, ⟨246, true, (56473/200000)⟩, ⟨123, true, (346153/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [90, 98, 9, 49, 47, 22], ⟨578, true, (55563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 99, 10, 50, 109, 24, 93], ⟨179, true, (20987/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 99, 55, 34, 19, 58, 93], ⟨678, true, (12813/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [92, 100, 56, 35, 11, 99, 1], ⟨679, true, (64329/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [92, 20, 113, 115, 15, 52], ⟨36, true, (30899/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [77, 57, 112, 58, 119, 12, 56], ⟨236, true, (146407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 103, 36, 0, 51, 9, 27], ⟨469, true, (58439/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [89, 104, 37, 1, 45, 41, 99], ⟨569, true, (169971/1000000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (169971/1000000)⟩, ⟨469, true, (58439/250000)⟩, ⟨236, true, (146407/1000000)⟩, ⟨36, true, (30899/200000)⟩, ⟨679, true, (64329/500000)⟩, ⟨678, true, (12813/125000)⟩, ⟨179, true, (20987/200000)⟩, ⟨578, true, (55563/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨569, true, (169971/1000000)⟩, ⟨469, true, (58439/250000)⟩, ⟨236, true, (146407/1000000)⟩, ⟨36, true, (30899/200000)⟩, ⟨679, true, (64329/500000)⟩, ⟨678, true, (12813/125000)⟩, ⟨578, true, (55563/500000)⟩, ⟨157, true, (40963/200000)⟩, ⟨169, true, (19287/200000)⟩, ⟨356, true, (44349/125000)⟩, ⟨349, true, (369251/1000000)⟩, ⟨279, true, (158989/500000)⟩, ⟨127, true, (308281/1000000)⟩, ⟨246, true, (56473/200000)⟩, ⟨123, true, (346153/1000000)⟩, ⟨57, true, (323061/1000000)⟩, ⟨45, true, (192059/500000)⟩, ⟨347, true, (13079/125000)⟩, ⟨15, true, (30669/200000)⟩, ⟨567, true, (137061/1000000)⟩, ⟨78, true, (78203/500000)⟩, ⟨146, true, (195669/1000000)⟩, ⟨267, true, (19273/200000)⟩, ⟨149, true, (102283/1000000)⟩, ⟨358, true, (6207/62500)⟩, ⟨129, true, (12461/125000)⟩, ⟨147, true, (8031/50000)⟩, ⟨138, true, (120687/1000000)⟩, ⟨38, true, (25439/250000)⟩, ⟨126, true, (10689/100000)⟩, ⟨468, true, (322889/1000000)⟩, ⟨259, true, (11121/31250)⟩, ⟨235, true, (170499/500000)⟩, ⟨17, true, (326501/1000000)⟩, ⟨24, true, (161679/500000)⟩, ⟨249, true, (728463/1000000)⟩, ⟨124, true, (176219/250000)⟩, ⟨35, true, (724581/1000000)⟩, ⟨367, true, (124731/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 25, 26, 28, 29, 30, 32, 35, 36, 37, 38, 41, 46, 48, 49, 52, 53, 54, 56, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 21, 29, 13, 75, 69, 27], ⟨368, true, (101919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 27, 13, 75, 76, 70, 28], ⟨378, true, (95937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [50, 64, 24, 76, 37, 3], ⟨479, true, (10727/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [51, 65, 25, 77, 34, 66, 3], ⟨579, true, (76809/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 5, 75, 17, 40, 29], ⟨126, true, (21381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [52, 6, 76, 18, 55, 15], ⟨369, false, (391337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [53, 7, 77, 19, 55, 29], ⟨146, false, (468179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [54, 4, 18, 81, 54], ⟨279, false, (611863/1000000)⟩⟩]
def state53 : List Endpoint := [⟨279, false, (611863/1000000)⟩, ⟨146, false, (468179/1000000)⟩, ⟨369, false, (391337/1000000)⟩, ⟨126, true, (21381/200000)⟩, ⟨579, true, (76809/500000)⟩, ⟨479, true, (10727/62500)⟩, ⟨378, true, (95937/1000000)⟩, ⟨368, true, (101919/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 12, 79, 30, 90, 41, 85], ⟨16, true, (12849/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [54, 71, 47, 26, 92, 43, 90], ⟨27, true, (137417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 7, 75, 27, 76, 31, 18], ⟨167, true, (21007/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 30, 49, 78, 80, 75, 41], ⟨478, true, (127419/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [54, 72, 18, 19, 44, 26, 87], ⟨237, true, (155099/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 73, 19, 20, 22, 79, 12], ⟨367, true, (124747/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 19, 20, 33, 51, 17, 42], ⟨37, true, (8529/40000)⟩⟩, ⟨.polynomial 40, [91, 1], ⟨35, true, (724597/1000000)⟩⟩]
def state54 : List Endpoint := [⟨35, true, (724597/1000000)⟩, ⟨37, true, (8529/40000)⟩, ⟨367, true, (124747/1000000)⟩, ⟨237, true, (155099/1000000)⟩, ⟨478, true, (127419/1000000)⟩, ⟨167, true, (21007/200000)⟩, ⟨27, true, (137417/1000000)⟩, ⟨16, true, (12849/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 41, [92, 21], ⟨58, true, (351177/500000)⟩⟩, ⟨.polynomial 42, [79, 6], ⟨124, true, (140977/200000)⟩⟩, ⟨.polynomial 43, [80, 22], ⟨249, true, (182127/250000)⟩⟩, ⟨.polynomial 44, [9, 98, 93], ⟨24, true, (323417/1000000)⟩⟩, ⟨.polynomial 45, [5, 99, 37], ⟨34, true, (410857/1000000)⟩⟩, ⟨.polynomial 47, [101, 12, 42], ⟨14, true, (417159/1000000)⟩⟩, ⟨.polynomial 48, [101, 42, 10], ⟨48, true, (15073/40000)⟩⟩, ⟨.polynomial 49, [14, 99, 12], ⟨17, true, (13061/40000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (13061/40000)⟩, ⟨48, true, (15073/40000)⟩, ⟨14, true, (417159/1000000)⟩, ⟨34, true, (410857/1000000)⟩, ⟨24, true, (323417/1000000)⟩, ⟨249, true, (182127/250000)⟩, ⟨124, true, (140977/200000)⟩, ⟨58, true, (351177/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 50, [11, 96, 91], ⟨235, true, (341099/1000000)⟩⟩, ⟨.polynomial 51, [27, 20, 91], ⟨123, true, (43289/125000)⟩⟩, ⟨.polynomial 52, [99, 97, 26], ⟨259, true, (355971/1000000)⟩⟩, ⟨.polynomial 53, [22, 49, 16], ⟨127, true, (61661/200000)⟩⟩, ⟨.polynomial 54, [45, 14, 90], ⟨346, true, (322379/1000000)⟩⟩, ⟨.polynomial 55, [96, 15, 48], ⟨356, true, (44351/125000)⟩⟩, ⟨.polynomial 56, [97, 95, 26], ⟨359, true, (169809/500000)⟩⟩, ⟨.polynomial 57, [93, 19, 36], ⟨468, true, (322923/1000000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (322923/1000000)⟩, ⟨359, true, (169809/500000)⟩, ⟨356, true, (44351/125000)⟩, ⟨346, true, (322379/1000000)⟩, ⟨127, true, (61661/200000)⟩, ⟨259, true, (355971/1000000)⟩, ⟨123, true, (43289/125000)⟩, ⟨235, true, (341099/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨468, true, (322923/1000000)⟩, ⟨359, true, (169809/500000)⟩, ⟨356, true, (44351/125000)⟩, ⟨346, true, (322379/1000000)⟩, ⟨127, true, (61661/200000)⟩, ⟨259, true, (355971/1000000)⟩, ⟨123, true, (43289/125000)⟩, ⟨235, true, (341099/1000000)⟩, ⟨17, true, (13061/40000)⟩, ⟨48, true, (15073/40000)⟩, ⟨14, true, (417159/1000000)⟩, ⟨34, true, (410857/1000000)⟩, ⟨24, true, (323417/1000000)⟩, ⟨249, true, (182127/250000)⟩, ⟨124, true, (140977/200000)⟩, ⟨58, true, (351177/500000)⟩, ⟨35, true, (724597/1000000)⟩, ⟨37, true, (8529/40000)⟩, ⟨367, true, (124747/1000000)⟩, ⟨237, true, (155099/1000000)⟩, ⟨167, true, (21007/200000)⟩, ⟨16, true, (12849/100000)⟩, ⟨146, false, (468179/1000000)⟩, ⟨369, false, (391337/1000000)⟩, ⟨378, true, (95937/1000000)⟩, ⟨469, true, (58439/250000)⟩, ⟨236, true, (146407/1000000)⟩, ⟨679, true, (64329/500000)⟩, ⟨678, true, (12813/125000)⟩, ⟨169, true, (19287/200000)⟩, ⟨246, true, (56473/200000)⟩, ⟨57, true, (323061/1000000)⟩, ⟨45, true, (192059/500000)⟩, ⟨15, true, (30669/200000)⟩, ⟨146, true, (195669/1000000)⟩, ⟨149, true, (102283/1000000)⟩, ⟨358, true, (6207/62500)⟩, ⟨129, true, (12461/125000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 30, 33, 34, 36, 37, 40, 45, 47, 48, 50, 53, 55, 56, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 3, [11, 77, 16, 79, 56], ⟨36, true, (77251/500000)⟩⟩, ⟨.polynomial 4, [80, 16, 10, 78, 57], ⟨68, true, (29369/200000)⟩⟩, ⟨.polynomial 5, [16, 72, 32, 39, 48], ⟨126, true, (53453/500000)⟩⟩, ⟨.polynomial 6, [85, 39, 19, 77, 54], ⟨38, true, (101759/1000000)⟩⟩, ⟨.polynomial 7, [10, 72, 78, 73, 56], ⟨138, true, (12071/100000)⟩⟩, ⟨.polynomial 60, [19, 66, 78, 39, 52], ⟨147, true, (160633/1000000)⟩⟩, ⟨.polynomial 61, [79, 31, 19, 67, 53], ⟨479, true, (4291/25000)⟩⟩, ⟨.polynomial 62, [23, 67, 40, 8, 49], ⟨59, true, (1363/10000)⟩⟩]
def state57 : List Endpoint := [⟨59, true, (1363/10000)⟩, ⟨479, true, (4291/25000)⟩, ⟨147, true, (160633/1000000)⟩, ⟨138, true, (12071/100000)⟩, ⟨38, true, (101759/1000000)⟩, ⟨126, true, (53453/500000)⟩, ⟨68, true, (29369/200000)⟩, ⟨36, true, (77251/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 8, [89, 43, 84, 22, 63], ⟨129, true, (99691/1000000)⟩⟩, ⟨.polynomial 72, [78, 38, 74, 44, 31], ⟨139, true, (62717/500000)⟩⟩, ⟨.polynomial 11, [6, 73, 25, 78, 64], ⟨358, true, (49657/500000)⟩⟩, ⟨.polynomial 12, [24, 71, 2, 73, 56], ⟨149, true, (102289/1000000)⟩⟩, ⟨.polynomial 63, [9, 90, 32, 24, 16, 91, 67], ⟨267, true, (19279/200000)⟩⟩, ⟨.polynomial 14, [72, 29, 37, 46, 8, 44, 66], ⟨137, true, (138159/1000000)⟩⟩, ⟨.polynomial 15, [83, 84, 79, 27, 17, 5, 63], ⟨146, true, (195687/1000000)⟩⟩, ⟨.polynomial 64, [90, 4, 43, 31, 13, 81, 54], ⟨78, true, (39107/250000)⟩⟩]
def state58 : List Endpoint := [⟨78, true, (39107/250000)⟩, ⟨146, true, (195687/1000000)⟩, ⟨137, true, (138159/1000000)⟩, ⟨267, true, (19279/200000)⟩, ⟨149, true, (102289/1000000)⟩, ⟨358, true, (49657/500000)⟩, ⟨139, true, (62717/500000)⟩, ⟨129, true, (99691/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [48, 81, 93, 85, 95, 83, 73], ⟨456, true, (198119/1000000)⟩⟩, ⟨.polynomial 19, [94, 3, 92, 84, 48, 82, 74], ⟨567, true, (8567/62500)⟩⟩, ⟨.polynomial 66, [78, 17, 94, 20, 10, 83, 41], ⟨15, true, (153427/1000000)⟩⟩, ⟨.polynomial 67, [51, 43, 82, 36, 28, 85, 72], ⟨347, true, (2093/20000)⟩⟩, ⟨.polynomial 68, [32, 49, 30, 90, 101, 45, 68], ⟨69, true, (13081/125000)⟩⟩, ⟨.polynomial 27, [38, 99, 1], ⟨34, true, (3287/8000)⟩⟩, ⟨.polynomial 28, [101, 99, 5], ⟨45, true, (384119/1000000)⟩⟩, ⟨.polynomial 31, [100, 98, 5], ⟨57, true, (5048/15625)⟩⟩]
def state59 : List Endpoint := [⟨57, true, (5048/15625)⟩, ⟨45, true, (384119/1000000)⟩, ⟨34, true, (3287/8000)⟩, ⟨69, true, (13081/125000)⟩, ⟨347, true, (2093/20000)⟩, ⟨15, true, (153427/1000000)⟩, ⟨567, true, (8567/62500)⟩, ⟨456, true, (198119/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 32, [99, 3, 51], ⟨79, true, (163153/500000)⟩⟩, ⟨.polynomial 33, [51, 22, 90], ⟨123, true, (346313/1000000)⟩⟩, ⟨.polynomial 69, [99, 13, 87], ⟨246, true, (56479/200000)⟩⟩, ⟨.polynomial 35, [24, 14, 47], ⟨127, true, (19271/62500)⟩⟩, ⟨.polynomial 71, [15, 98, 55], ⟨279, true, (318053/1000000)⟩⟩, ⟨.polynomial 70, [9, 93, 22], ⟨349, true, (36929/100000)⟩⟩, ⟨.polynomial 36, [96, 48, 12], ⟨356, true, (354819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 0, 108, 30, 107, 21, 91], ⟨169, true, (96441/1000000)⟩⟩]
def state60 : List Endpoint := [⟨169, true, (96441/1000000)⟩, ⟨356, true, (354819/1000000)⟩, ⟨349, true, (36929/100000)⟩, ⟨279, true, (318053/1000000)⟩, ⟨127, true, (19271/62500)⟩, ⟨246, true, (56479/200000)⟩, ⟨123, true, (346313/1000000)⟩, ⟨79, true, (163153/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [90, 98, 8, 49, 13, 99], ⟨157, true, (20483/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [91, 99, 9, 50, 48, 22], ⟨578, true, (111129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 100, 10, 51, 110, 24, 94], ⟨179, true, (20991/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 100, 56, 34, 19, 59, 94], ⟨678, true, (102509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 101, 57, 35, 11, 100, 1], ⟨679, true, (64337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [93, 20, 114, 116, 15, 53], ⟨36, true, (30901/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [78, 58, 113, 59, 120, 12, 57], ⟨236, true, (18307/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [89, 104, 36, 0, 52, 9, 27], ⟨469, true, (233779/1000000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (233779/1000000)⟩, ⟨236, true, (18307/125000)⟩, ⟨36, true, (30901/200000)⟩, ⟨679, true, (64337/500000)⟩, ⟨678, true, (102509/1000000)⟩, ⟨179, true, (20991/200000)⟩, ⟨578, true, (111129/1000000)⟩, ⟨157, true, (20483/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨469, true, (233779/1000000)⟩, ⟨236, true, (18307/125000)⟩, ⟨36, true, (30901/200000)⟩, ⟨679, true, (64337/500000)⟩, ⟨678, true, (102509/1000000)⟩, ⟨578, true, (111129/1000000)⟩, ⟨157, true, (20483/100000)⟩, ⟨169, true, (96441/1000000)⟩, ⟨356, true, (354819/1000000)⟩, ⟨349, true, (36929/100000)⟩, ⟨279, true, (318053/1000000)⟩, ⟨127, true, (19271/62500)⟩, ⟨246, true, (56479/200000)⟩, ⟨123, true, (346313/1000000)⟩, ⟨57, true, (5048/15625)⟩, ⟨45, true, (384119/1000000)⟩, ⟨347, true, (2093/20000)⟩, ⟨15, true, (153427/1000000)⟩, ⟨567, true, (8567/62500)⟩, ⟨456, true, (198119/1000000)⟩, ⟨78, true, (39107/250000)⟩, ⟨146, true, (195687/1000000)⟩, ⟨267, true, (19279/200000)⟩, ⟨149, true, (102289/1000000)⟩, ⟨358, true, (49657/500000)⟩, ⟨129, true, (99691/1000000)⟩, ⟨147, true, (160633/1000000)⟩, ⟨138, true, (12071/100000)⟩, ⟨38, true, (101759/1000000)⟩, ⟨126, true, (53453/500000)⟩, ⟨468, true, (322923/1000000)⟩, ⟨359, true, (169809/500000)⟩, ⟨259, true, (355971/1000000)⟩, ⟨235, true, (341099/1000000)⟩, ⟨17, true, (13061/40000)⟩, ⟨24, true, (323417/1000000)⟩, ⟨249, true, (182127/250000)⟩, ⟨124, true, (140977/200000)⟩, ⟨35, true, (724597/1000000)⟩, ⟨367, true, (124747/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 34, 35, 36, 37, 40, 41, 45, 47, 48, 52, 53, 54, 56, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 67, 29, 1, 32, 31, 62], ⟨569, true, (170003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 22, 30, 13, 77, 71, 28], ⟨368, true, (101927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 28, 13, 77, 78, 72, 29], ⟨378, true, (4797/50000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [52, 66, 25, 78, 39, 3], ⟨479, true, (42911/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [53, 67, 26, 79, 36, 68, 3], ⟨579, true, (153641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [53, 5, 77, 17, 42, 30], ⟨126, true, (10691/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [54, 6, 78, 18, 57, 15], ⟨369, false, (391307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [55, 7, 79, 19, 57, 30], ⟨146, false, (468143/1000000)⟩⟩]
def state62 : List Endpoint := [⟨146, false, (468143/1000000)⟩, ⟨369, false, (391307/1000000)⟩, ⟨126, true, (10691/100000)⟩, ⟨579, true, (153641/1000000)⟩, ⟨479, true, (42911/250000)⟩, ⟨378, true, (4797/50000)⟩, ⟨368, true, (101927/1000000)⟩, ⟨569, true, (170003/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [56, 4, 18, 83, 56], ⟨279, false, (611851/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 12, 81, 31, 92, 43, 87], ⟨16, true, (25699/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [56, 73, 49, 26, 94, 45, 92], ⟨27, true, (68717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 7, 77, 27, 78, 32, 18], ⟨167, true, (52519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [53, 30, 51, 80, 82, 77, 42], ⟨478, true, (1991/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [56, 74, 18, 19, 46, 26, 89], ⟨237, true, (155133/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 75, 19, 20, 22, 81, 12], ⟨367, true, (7797/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [55, 19, 20, 33, 53, 17, 43], ⟨37, true, (213237/1000000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (213237/1000000)⟩, ⟨367, true, (7797/62500)⟩, ⟨237, true, (155133/1000000)⟩, ⟨478, true, (1991/15625)⟩, ⟨167, true, (52519/500000)⟩, ⟨27, true, (68717/500000)⟩, ⟨16, true, (25699/200000)⟩, ⟨279, false, (611851/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 40, [93, 1], ⟨35, true, (362301/500000)⟩⟩, ⟨.polynomial 41, [94, 21], ⟨58, true, (702359/1000000)⟩⟩, ⟨.polynomial 42, [81, 6], ⟨124, true, (88111/125000)⟩⟩, ⟨.polynomial 43, [82, 22], ⟨249, true, (182131/250000)⟩⟩, ⟨.polynomial 44, [9, 100, 95], ⟨24, true, (161717/500000)⟩⟩, ⟨.polynomial 45, [5, 101, 37], ⟨34, true, (410887/1000000)⟩⟩, ⟨.polynomial 47, [103, 12, 43], ⟨14, true, (208591/500000)⟩⟩, ⟨.polynomial 48, [103, 43, 10], ⟨48, true, (94213/250000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (94213/250000)⟩, ⟨14, true, (208591/500000)⟩, ⟨34, true, (410887/1000000)⟩, ⟨24, true, (161717/500000)⟩, ⟨249, true, (182131/250000)⟩, ⟨124, true, (88111/125000)⟩, ⟨58, true, (702359/1000000)⟩, ⟨35, true, (362301/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 49, [14, 101, 12], ⟨17, true, (326533/1000000)⟩⟩, ⟨.polynomial 50, [11, 98, 93], ⟨235, true, (341133/1000000)⟩⟩, ⟨.polynomial 51, [27, 20, 93], ⟨123, true, (173183/500000)⟩⟩, ⟨.polynomial 52, [101, 99, 26], ⟨259, true, (356003/1000000)⟩⟩, ⟨.polynomial 53, [22, 50, 16], ⟨127, true, (308343/1000000)⟩⟩, ⟨.polynomial 54, [45, 14, 92], ⟨346, true, (161201/500000)⟩⟩, ⟨.polynomial 55, [98, 15, 48], ⟨356, true, (44353/125000)⟩⟩, ⟨.polynomial 56, [99, 97, 26], ⟨359, true, (339641/1000000)⟩⟩]
def state65 : List Endpoint := [⟨359, true, (339641/1000000)⟩, ⟨356, true, (44353/125000)⟩, ⟨346, true, (161201/500000)⟩, ⟨127, true, (308343/1000000)⟩, ⟨259, true, (356003/1000000)⟩, ⟨123, true, (173183/500000)⟩, ⟨235, true, (341133/1000000)⟩, ⟨17, true, (326533/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨359, true, (339641/1000000)⟩, ⟨356, true, (44353/125000)⟩, ⟨346, true, (161201/500000)⟩, ⟨127, true, (308343/1000000)⟩, ⟨259, true, (356003/1000000)⟩, ⟨123, true, (173183/500000)⟩, ⟨235, true, (341133/1000000)⟩, ⟨17, true, (326533/1000000)⟩, ⟨48, true, (94213/250000)⟩, ⟨14, true, (208591/500000)⟩, ⟨34, true, (410887/1000000)⟩, ⟨24, true, (161717/500000)⟩, ⟨249, true, (182131/250000)⟩, ⟨124, true, (88111/125000)⟩, ⟨58, true, (702359/1000000)⟩, ⟨35, true, (362301/500000)⟩, ⟨37, true, (213237/1000000)⟩, ⟨367, true, (7797/62500)⟩, ⟨237, true, (155133/1000000)⟩, ⟨478, true, (1991/15625)⟩, ⟨167, true, (52519/500000)⟩, ⟨16, true, (25699/200000)⟩, ⟨146, false, (468143/1000000)⟩, ⟨369, false, (391307/1000000)⟩, ⟨126, true, (10691/100000)⟩, ⟨378, true, (4797/50000)⟩, ⟨469, true, (233779/1000000)⟩, ⟨679, true, (64337/500000)⟩, ⟨678, true, (102509/1000000)⟩, ⟨169, true, (96441/1000000)⟩, ⟨57, true, (5048/15625)⟩, ⟨45, true, (384119/1000000)⟩, ⟨15, true, (153427/1000000)⟩, ⟨456, true, (198119/1000000)⟩, ⟨146, true, (195687/1000000)⟩, ⟨149, true, (102289/1000000)⟩, ⟨358, true, (49657/500000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 29, 32, 35, 36, 39, 46, 47, 49, 51, 53, 55, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [60, 19, 28], ⟨468, true, (322933/1000000)⟩⟩, ⟨.polynomial 3, [11, 75, 16, 77, 56], ⟨36, true, (154507/1000000)⟩⟩, ⟨.polynomial 4, [78, 16, 10, 76, 57], ⟨68, true, (146849/1000000)⟩⟩, ⟨.polynomial 6, [82, 39, 18, 74, 53], ⟨38, true, (318/3125)⟩⟩, ⟨.polynomial 7, [9, 71, 75, 72, 55], ⟨138, true, (60359/500000)⟩⟩, ⟨.polynomial 60, [18, 65, 75, 39, 51], ⟨147, true, (160637/1000000)⟩⟩, ⟨.polynomial 61, [76, 32, 18, 66, 52], ⟨479, true, (171647/1000000)⟩⟩, ⟨.polynomial 62, [22, 66, 39, 7, 48], ⟨59, true, (8521/62500)⟩⟩]
def state66 : List Endpoint := [⟨59, true, (8521/62500)⟩, ⟨479, true, (171647/1000000)⟩, ⟨147, true, (160637/1000000)⟩, ⟨138, true, (60359/500000)⟩, ⟨38, true, (318/3125)⟩, ⟨68, true, (146849/1000000)⟩, ⟨36, true, (154507/1000000)⟩, ⟨468, true, (322933/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 8, [86, 43, 81, 21, 62], ⟨129, true, (24923/250000)⟩⟩, ⟨.polynomial 72, [77, 38, 73, 44, 31], ⟨139, true, (31363/250000)⟩⟩, ⟨.polynomial 11, [6, 72, 24, 77, 63], ⟨358, true, (19863/200000)⟩⟩, ⟨.polynomial 12, [23, 70, 2, 72, 55], ⟨149, true, (102291/1000000)⟩⟩, ⟨.polynomial 63, [36, 87, 32, 23, 15, 88, 66], ⟨267, true, (24101/250000)⟩⟩, ⟨.polynomial 14, [71, 28, 38, 45, 8, 43, 65], ⟨137, true, (138173/1000000)⟩⟩, ⟨.polynomial 15, [82, 83, 78, 26, 16, 5, 62], ⟨146, true, (48923/250000)⟩⟩, ⟨.polynomial 64, [87, 4, 43, 30, 12, 80, 53], ⟨78, true, (39109/250000)⟩⟩]
def state67 : List Endpoint := [⟨78, true, (39109/250000)⟩, ⟨146, true, (48923/250000)⟩, ⟨137, true, (138173/1000000)⟩, ⟨267, true, (24101/250000)⟩, ⟨149, true, (102291/1000000)⟩, ⟨358, true, (19863/200000)⟩, ⟨139, true, (31363/250000)⟩, ⟨129, true, (24923/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 19, [90, 2, 88, 82, 46, 80, 72], ⟨567, true, (34269/250000)⟩⟩, ⟨.polynomial 66, [76, 15, 90, 18, 9, 81, 40], ⟨15, true, (38363/250000)⟩⟩, ⟨.polynomial 67, [49, 43, 80, 34, 26, 83, 70], ⟨347, true, (6541/62500)⟩⟩, ⟨.polynomial 68, [30, 48, 28, 88, 97, 45, 66], ⟨69, true, (104657/1000000)⟩⟩, ⟨.polynomial 27, [36, 95, 1], ⟨34, true, (410893/1000000)⟩⟩, ⟨.polynomial 31, [95, 93, 4], ⟨57, true, (80769/250000)⟩⟩, ⟨.polynomial 32, [94, 2, 49], ⟨79, true, (326331/1000000)⟩⟩, ⟨.polynomial 69, [93, 10, 83], ⟨246, true, (70601/250000)⟩⟩]
def state68 : List Endpoint := [⟨246, true, (70601/250000)⟩, ⟨79, true, (326331/1000000)⟩, ⟨57, true, (80769/250000)⟩, ⟨34, true, (410893/1000000)⟩, ⟨69, true, (104657/1000000)⟩, ⟨347, true, (6541/62500)⟩, ⟨15, true, (38363/250000)⟩, ⟨567, true, (34269/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 35, [48, 11, 44], ⟨127, true, (4818/15625)⟩⟩, ⟨.polynomial 71, [12, 94, 52], ⟨279, true, (159039/500000)⟩⟩, ⟨.polynomial 70, [7, 89, 19], ⟨349, true, (369303/1000000)⟩⟩, ⟨.polynomial 36, [92, 44, 10], ⟨356, true, (88707/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 0, 102, 26, 101, 18, 87], ⟨169, true, (96443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 94, 7, 45, 11, 95], ⟨157, true, (40967/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [87, 95, 8, 46, 44, 19], ⟨578, true, (111131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 96, 9, 47, 104, 21, 90], ⟨179, true, (104961/1000000)⟩⟩]
def state69 : List Endpoint := [⟨179, true, (104961/1000000)⟩, ⟨578, true, (111131/1000000)⟩, ⟨157, true, (40967/200000)⟩, ⟨169, true, (96443/1000000)⟩, ⟨356, true, (88707/250000)⟩, ⟨349, true, (369303/1000000)⟩, ⟨279, true, (159039/500000)⟩, ⟨127, true, (4818/15625)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 96, 53, 30, 16, 57, 90], ⟨678, true, (102511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 97, 54, 31, 10, 96, 1], ⟨679, true, (128679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [89, 67, 108, 110, 13, 49], ⟨36, true, (38627/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [74, 55, 107, 56, 114, 40, 53], ⟨236, true, (18309/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 100, 60, 0, 48, 9, 24], ⟨469, true, (116893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [86, 101, 61, 1, 41, 37, 96], ⟨569, true, (42503/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 23, 62, 14, 109, 105, 33], ⟨368, true, (10193/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [86, 33, 14, 109, 110, 106, 34], ⟨378, true, (95941/1000000)⟩⟩]
def state70 : List Endpoint := [⟨378, true, (95941/1000000)⟩, ⟨368, true, (10193/100000)⟩, ⟨569, true, (42503/250000)⟩, ⟨469, true, (116893/500000)⟩, ⟨236, true, (18309/125000)⟩, ⟨36, true, (38627/250000)⟩, ⟨679, true, (128679/1000000)⟩, ⟨678, true, (102511/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨378, true, (95941/1000000)⟩, ⟨368, true, (10193/100000)⟩, ⟨569, true, (42503/250000)⟩, ⟨469, true, (116893/500000)⟩, ⟨236, true, (18309/125000)⟩, ⟨36, true, (38627/250000)⟩, ⟨679, true, (128679/1000000)⟩, ⟨678, true, (102511/1000000)⟩, ⟨578, true, (111131/1000000)⟩, ⟨157, true, (40967/200000)⟩, ⟨169, true, (96443/1000000)⟩, ⟨356, true, (88707/250000)⟩, ⟨349, true, (369303/1000000)⟩, ⟨279, true, (159039/500000)⟩, ⟨246, true, (70601/250000)⟩, ⟨57, true, (80769/250000)⟩, ⟨347, true, (6541/62500)⟩, ⟨15, true, (38363/250000)⟩, ⟨567, true, (34269/250000)⟩, ⟨78, true, (39109/250000)⟩, ⟨146, true, (48923/250000)⟩, ⟨267, true, (24101/250000)⟩, ⟨149, true, (102291/1000000)⟩, ⟨358, true, (19863/200000)⟩, ⟨129, true, (24923/250000)⟩, ⟨38, true, (318/3125)⟩, ⟨468, true, (322933/1000000)⟩, ⟨259, true, (356003/1000000)⟩, ⟨123, true, (173183/500000)⟩, ⟨235, true, (341133/1000000)⟩, ⟨17, true, (326533/1000000)⟩, ⟨24, true, (161717/500000)⟩, ⟨249, true, (182131/250000)⟩, ⟨124, true, (88111/125000)⟩, ⟨35, true, (362301/500000)⟩, ⟨367, true, (7797/62500)⟩, ⟨45, true, (384119/1000000)⟩, ⟨568, false, (156327/250000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25931513711/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 23, 24, 25, 27, 28, 29, 31, 36, 39, 44, 45, 46, 47, 51, 52, 53, 55, 57, 71, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [45, 57, 21, 67, 32, 3], ⟨479, true, (2682/15625)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [46, 58, 22, 68, 28, 59, 3], ⟨579, true, (153649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [46, 5, 68, 16, 35, 26], ⟨126, true, (3341/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [47, 6, 69, 17, 50, 15], ⟨369, false, (195649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [48, 7, 70, 18, 50, 26], ⟨146, false, (468133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [49, 4, 18, 72, 49], ⟨279, false, (611847/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 12, 72, 27, 81, 36, 76], ⟨16, true, (8031/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [50, 64, 42, 23, 83, 38, 81], ⟨27, true, (137439/1000000)⟩⟩]
def state71 : List Endpoint := [⟨27, true, (137439/1000000)⟩, ⟨16, true, (8031/62500)⟩, ⟨279, false, (611847/1000000)⟩, ⟨146, false, (468133/1000000)⟩, ⟨369, false, (195649/500000)⟩, ⟨126, true, (3341/31250)⟩, ⟨579, true, (153649/1000000)⟩, ⟨479, true, (2682/15625)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 7, 68, 24, 69, 28, 18], ⟨167, true, (105039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 27, 44, 71, 73, 68, 35], ⟨478, true, (5097/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 65, 18, 19, 39, 38, 78], ⟨237, true, (19393/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 66, 19, 20, 22, 72, 12], ⟨367, true, (62377/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [49, 19, 20, 30, 46, 17, 37], ⟨37, true, (213241/1000000)⟩⟩, ⟨.polynomial 40, [82, 1], ⟨35, true, (181151/250000)⟩⟩, ⟨.polynomial 41, [83, 21], ⟨58, true, (702361/1000000)⟩⟩, ⟨.polynomial 42, [72, 6], ⟨124, true, (704889/1000000)⟩⟩]
def state72 : List Endpoint := [⟨124, true, (704889/1000000)⟩, ⟨58, true, (702361/1000000)⟩, ⟨35, true, (181151/250000)⟩, ⟨37, true, (213241/1000000)⟩, ⟨367, true, (62377/500000)⟩, ⟨237, true, (19393/125000)⟩, ⟨478, true, (5097/40000)⟩, ⟨167, true, (105039/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 43, [73, 22], ⟨249, true, (728529/1000000)⟩⟩, ⟨.polynomial 44, [9, 89, 84], ⟨24, true, (323439/1000000)⟩⟩, ⟨.polynomial 45, [5, 90, 34], ⟨34, true, (410897/1000000)⟩⟩, ⟨.polynomial 47, [92, 12, 39], ⟨14, true, (104297/250000)⟩⟩, ⟨.polynomial 48, [92, 39, 10], ⟨48, true, (376861/1000000)⟩⟩, ⟨.polynomial 49, [14, 90, 12], ⟨17, true, (65307/200000)⟩⟩, ⟨.polynomial 51, [26, 19, 83], ⟨123, true, (21649/62500)⟩⟩, ⟨.polynomial 53, [20, 44, 14], ⟨127, true, (61671/200000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (61671/200000)⟩, ⟨123, true, (21649/62500)⟩, ⟨17, true, (65307/200000)⟩, ⟨48, true, (376861/1000000)⟩, ⟨14, true, (104297/250000)⟩, ⟨34, true, (410897/1000000)⟩, ⟨24, true, (323439/1000000)⟩, ⟨249, true, (728529/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨127, true, (61671/200000)⟩, ⟨123, true, (21649/62500)⟩, ⟨17, true, (65307/200000)⟩, ⟨48, true, (376861/1000000)⟩, ⟨14, true, (104297/250000)⟩, ⟨34, true, (410897/1000000)⟩, ⟨24, true, (323439/1000000)⟩, ⟨249, true, (728529/1000000)⟩, ⟨124, true, (704889/1000000)⟩, ⟨58, true, (702361/1000000)⟩, ⟨35, true, (181151/250000)⟩, ⟨37, true, (213241/1000000)⟩, ⟨367, true, (62377/500000)⟩, ⟨237, true, (19393/125000)⟩, ⟨478, true, (5097/40000)⟩, ⟨167, true, (105039/1000000)⟩, ⟨16, true, (8031/62500)⟩, ⟨146, false, (468133/1000000)⟩, ⟨369, false, (195649/500000)⟩, ⟨126, true, (3341/31250)⟩, ⟨579, true, (153649/1000000)⟩, ⟨378, true, (95941/1000000)⟩, ⟨469, true, (116893/500000)⟩, ⟨679, true, (128679/1000000)⟩, ⟨678, true, (102511/1000000)⟩, ⟨578, true, (111131/1000000)⟩, ⟨169, true, (96443/1000000)⟩, ⟨57, true, (80769/250000)⟩, ⟨347, true, (6541/62500)⟩, ⟨15, true, (38363/250000)⟩, ⟨567, true, (34269/250000)⟩, ⟨149, true, (102291/1000000)⟩, ⟨358, true, (19863/200000)⟩, ⟨45, true, (384119/1000000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (171549558358821/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (128092679/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 24, 27, 30, 31, 32, 34, 39, 40, 41, 42, 46, 47, 60, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 54, [28, 12, 51], ⟨346, true, (32241/100000)⟩⟩, ⟨.polynomial 55, [56, 13, 31], ⟨356, true, (35483/100000)⟩⟩, ⟨.polynomial 56, [57, 55, 22], ⟨359, true, (339649/1000000)⟩⟩, ⟨.polynomial 57, [54, 17, 27], ⟨468, true, (40367/125000)⟩⟩, ⟨.polynomial 3, [9, 68, 14, 70, 50], ⟨36, true, (154509/1000000)⟩⟩, ⟨.polynomial 4, [71, 14, 8, 69, 51], ⟨68, true, (146851/1000000)⟩⟩, ⟨.polynomial 7, [7, 63, 67, 64, 49], ⟨138, true, (1509/12500)⟩⟩, ⟨.polynomial 61, [67, 29, 14, 58, 46], ⟨479, true, (171649/1000000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (171649/1000000)⟩, ⟨138, true, (1509/12500)⟩, ⟨68, true, (146851/1000000)⟩, ⟨36, true, (154509/1000000)⟩, ⟨468, true, (40367/125000)⟩, ⟨359, true, (339649/1000000)⟩, ⟨356, true, (35483/100000)⟩, ⟨346, true, (32241/100000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [18, 58, 37, 5, 45], ⟨59, true, (136347/1000000)⟩⟩, ⟨.polynomial 8, [76, 40, 72, 17, 54], ⟨129, true, (99693/1000000)⟩⟩, ⟨.polynomial 72, [68, 36, 64, 41, 27], ⟨139, true, (125457/1000000)⟩⟩, ⟨.polynomial 63, [30, 76, 26, 17, 11, 77, 56], ⟨267, true, (96407/1000000)⟩⟩, ⟨.polynomial 14, [61, 22, 33, 41, 5, 39, 56], ⟨137, true, (69089/500000)⟩⟩, ⟨.polynomial 15, [71, 72, 67, 20, 12, 3, 54], ⟨146, true, (97847/500000)⟩⟩, ⟨.polynomial 64, [76, 46, 38, 24, 8, 69, 48], ⟨78, true, (156439/1000000)⟩⟩, ⟨.polynomial 19, [79, 2, 77, 71, 42, 69, 62], ⟨567, true, (137077/1000000)⟩⟩]
def state75 : List Endpoint := [⟨567, true, (137077/1000000)⟩, ⟨78, true, (156439/1000000)⟩, ⟨146, true, (97847/500000)⟩, ⟨137, true, (69089/500000)⟩, ⟨267, true, (96407/1000000)⟩, ⟨139, true, (125457/1000000)⟩, ⟨129, true, (99693/1000000)⟩, ⟨59, true, (136347/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 66, [66, 11, 79, 14, 7, 70, 34], ⟨15, true, (7673/50000)⟩⟩, ⟨.polynomial 67, [50, 38, 69, 28, 20, 72, 61], ⟨347, true, (52329/500000)⟩⟩, ⟨.polynomial 68, [24, 44, 22, 77, 85, 40, 58], ⟨69, true, (5233/50000)⟩⟩, ⟨.polynomial 31, [83, 81, 3], ⟨57, true, (323077/1000000)⟩⟩, ⟨.polynomial 32, [82, 1, 43], ⟨79, true, (326339/1000000)⟩⟩, ⟨.polynomial 69, [81, 9, 72], ⟨246, true, (282407/1000000)⟩⟩, ⟨.polynomial 71, [10, 81, 45], ⟨279, true, (159043/500000)⟩⟩, ⟨.polynomial 70, [5, 76, 15], ⟨349, true, (369307/1000000)⟩⟩]
def state76 : List Endpoint := [⟨349, true, (369307/1000000)⟩, ⟨279, true, (159043/500000)⟩, ⟨246, true, (282407/1000000)⟩, ⟨79, true, (326339/1000000)⟩, ⟨57, true, (323077/1000000)⟩, ⟨69, true, (5233/50000)⟩, ⟨347, true, (52329/500000)⟩, ⟨15, true, (7673/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨349, true, (369307/1000000)⟩, ⟨279, true, (159043/500000)⟩, ⟨246, true, (282407/1000000)⟩, ⟨79, true, (326339/1000000)⟩, ⟨57, true, (323077/1000000)⟩, ⟨15, true, (7673/50000)⟩, ⟨567, true, (137077/1000000)⟩, ⟨78, true, (156439/1000000)⟩, ⟨146, true, (97847/500000)⟩, ⟨267, true, (96407/1000000)⟩, ⟨139, true, (125457/1000000)⟩, ⟨129, true, (99693/1000000)⟩, ⟨138, true, (1509/12500)⟩, ⟨36, true, (154509/1000000)⟩, ⟨468, true, (40367/125000)⟩, ⟨123, true, (21649/62500)⟩, ⟨17, true, (65307/200000)⟩, ⟨249, true, (728529/1000000)⟩, ⟨124, true, (704889/1000000)⟩, ⟨58, true, (702361/1000000)⟩, ⟨37, true, (213241/1000000)⟩, ⟨367, true, (62377/500000)⟩, ⟨237, true, (19393/125000)⟩, ⟨167, true, (105039/1000000)⟩, ⟨16, true, (8031/62500)⟩, ⟨126, true, (3341/31250)⟩, ⟨678, true, (102511/1000000)⟩, ⟨578, true, (111131/1000000)⟩, ⟨149, true, (102291/1000000)⟩, ⟨356, false, (621157/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨158, false, (51939195631/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (13086717634101/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (64198069/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14, 17, 19, 20, 25, 26, 31, 32, 33, 35, 36, 37, 39, 40, 43, 48, 49, 55, 58, 59, 60, 62, 63, 64, 66, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 90, 91, 92] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 36, [45, 21, 6], ⟨356, true, (354831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [39, 46, 5, 21, 6, 47], ⟨157, true, (51209/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [40, 47, 6, 22, 54, 12, 42], ⟨179, true, (104963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [40, 47, 27, 16, 6, 46, 0], ⟨679, true, (3217/25000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [34, 27, 55, 28, 59, 19, 26], ⟨236, true, (146477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 49, 30, 0, 22, 5, 33], ⟨469, true, (233789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 14, 31, 8, 56, 53, 18], ⟨368, true, (101931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [40, 48, 16, 56, 24, 1], ⟨479, true, (3433/20000)⟩⟩]
def state77 : List Endpoint := [⟨479, true, (3433/20000)⟩, ⟨368, true, (101931/1000000)⟩, ⟨469, true, (233789/1000000)⟩, ⟨236, true, (146477/1000000)⟩, ⟨679, true, (3217/25000)⟩, ⟨179, true, (104963/1000000)⟩, ⟨157, true, (51209/250000)⟩, ⟨356, true, (354831/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [40, 2, 56, 10, 26, 19], ⟨126, true, (106913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [41, 1, 10, 58, 41], ⟨279, false, (122369/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 58, 19, 64, 26, 62], ⟨16, true, (128497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [40, 17, 32, 56, 58, 53, 25], ⟨478, true, (63713/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 51, 39, 10, 11, 56, 5], ⟨367, true, (24951/200000)⟩⟩, ⟨.polynomial 40, [64, 0], ⟨35, true, (144921/200000)⟩⟩, ⟨.polynomial 43, [55, 10], ⟨249, true, (72853/100000)⟩⟩, ⟨.polynomial 46, [28, 4, 59], ⟨13, true, (188003/500000)⟩⟩]
def state78 : List Endpoint := [⟨13, true, (188003/500000)⟩, ⟨249, true, (72853/100000)⟩, ⟨35, true, (144921/200000)⟩, ⟨367, true, (24951/200000)⟩, ⟨478, true, (63713/500000)⟩, ⟨16, true, (128497/1000000)⟩, ⟨279, false, (122369/200000)⟩, ⟨126, true, (106913/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨13, true, (188003/500000)⟩, ⟨249, true, (72853/100000)⟩, ⟨35, true, (144921/200000)⟩, ⟨478, true, (63713/500000)⟩, ⟨126, true, (106913/1000000)⟩, ⟨236, true, (146477/1000000)⟩, ⟨78, true, (156439/1000000)⟩, ⟨58, true, (702361/1000000)⟩, ⟨167, true, (105039/1000000)⟩, ⟨678, true, (102511/1000000)⟩, ⟨14, false, (189/251)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 4, 7, 11, 23, 35, 39, 42, 52, 57, 60, 63, 67, 69] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 51, [5, 4, 12], ⟨123, true, (34639/100000)⟩⟩, ⟨.polynomial 57, [12, 4, 10], ⟨468, true, (322937/1000000)⟩⟩]
def state79 : List Endpoint := [⟨468, true, (322937/1000000)⟩, ⟨123, true, (34639/100000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-144921/200000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-188003/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-702361/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-34639/100000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-72853/100000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-322937/1000000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-156439/1000000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-102511/1000000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8]), (-1,[6]), ((-16569263/63000000),[])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (144921/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((144921/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (188003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((188003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (702361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((702361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (34639/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((34639/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (72853/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((72853/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨468, true, (322937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((322937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (156439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((156439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (102511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((102511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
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
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (105039/1000000)⟩) (by decide +kernel)
    change (((105039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((189/251):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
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

def terminalBox : Box := [((31/251),(442359/1000000)), ((31/251),(96259/200000)), ((151029/250000),(220/251)), ((65991/125000),(220/251)), ((65991/125000),(220/251)), ((276247/500000),(220/251)), ((43301/200000),(18653/40000)), ((60813/200000),(110777/200000)), ((479509/1000000),(156699/200000)), ((296353/1000000),(83581/125000)), ((191501/250000),1), ((31/251),(453349/1000000)), ((31/251),(20189/50000)), ((399967/500000),1)]

def box0 : Box := [((31/251),(223753/500000)), ((31/251),(96259/200000)), ((150261/250000),(220/251)), ((505423/1000000),(220/251)), ((505423/1000000),(220/251)), ((276247/500000),(220/251)), ((43301/200000),(235599/500000)), ((37399/125000),(110777/200000)), ((115879/250000),(156699/200000)), ((266419/1000000),(83581/125000)), ((757251/1000000),1), ((31/251),(117009/250000)), ((31/251),(416259/1000000)), ((399967/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(150261/250000)⟩, ⟨1,0,false,(223753/500000)⟩, ⟨1,5,true,(276247/500000)⟩, ⟨2,10,true,(757251/1000000)⟩, ⟨2,11,false,(117009/250000)⟩, ⟨3,1,false,(96259/200000)⟩, ⟨4,12,false,(416259/1000000)⟩, ⟨4,13,true,(399967/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(221197/500000)), ((31/251),(96259/200000)), ((150261/250000),(220/251)), ((527803/1000000),(220/251)), ((505423/1000000),(220/251)), ((276247/500000),(220/251)), ((43301/200000),(235599/500000)), ((152019/500000),(110777/200000)), ((479509/1000000),(156699/200000)), ((295117/1000000),(83581/125000)), ((152673/200000),1), ((31/251),(1451/3125)), ((31/251),(416259/1000000)), ((399967/500000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(152673/200000)⟩, ⟨6,3,true,(527803/1000000)⟩, ⟨6,11,false,(1451/3125)⟩, ⟨7,9,true,(34993/125000)⟩, ⟨8,9,true,(295117/1000000)⟩, ⟨9,0,false,(221197/500000)⟩, ⟨9,7,true,(152019/500000)⟩, ⟨10,8,true,(479509/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(221197/500000)), ((31/251),(96259/200000)), ((604099/1000000),(220/251)), ((65991/125000),(220/251)), ((527803/1000000),(220/251)), ((276247/500000),(220/251)), ((43301/200000),(29147/62500)), ((152019/500000),(110777/200000)), ((479509/1000000),(156699/200000)), ((296353/1000000),(83581/125000)), ((765989/1000000),1), ((31/251),(453427/1000000)), ((31/251),(201923/500000)), ((399967/500000),1)]
def cutGroup2 : List Cut := [⟨11,4,true,(527803/1000000)⟩, ⟨0,2,true,(604099/1000000)⟩, ⟨2,11,false,(453427/1000000)⟩, ⟨4,12,false,(201923/500000)⟩, ⟨5,10,true,(765989/1000000)⟩, ⟨6,3,true,(65991/125000)⟩, ⟨12,6,false,(29147/62500)⟩, ⟨8,9,true,(296353/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨9,0,false,(442359/1000000)⟩, ⟨9,7,true,(60813/200000)⟩, ⟨11,4,true,(65991/125000)⟩, ⟨0,2,true,(151029/250000)⟩, ⟨2,11,false,(453349/1000000)⟩, ⟨4,12,false,(20189/50000)⟩, ⟨5,10,true,(191501/250000)⟩, ⟨12,6,false,(18653/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21119575554481/251000000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((181212779/3150050000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((685942663213/25100000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-16017891651/200000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((5349993/157502500))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7081603500177/50200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2005213898517/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4237160559/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4779580481/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-614506466291/5020000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1617684458347/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-139884616293/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2324938459503177/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((32936965219769/50200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2600157292669/3921875000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨568, false, (8371932827/12600200000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (3861147821433/6275000000000)⟩, ⟨138, false, (38959300376371/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨39, false, (2577090609/3150050000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (18192951/50200000)⟩, ⟨25, false, (32936965219769/50200000000000)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (666274599/6300100000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨349, true, (546482845451/1568750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2885117864489/7843750000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (8371932827/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8371932827/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25941022093/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25941022093/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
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
    cap_seed hs (3,1,9) false (3861147821433/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((3861147821433/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (38959300376371/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((38959300376371/62750000000000))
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
    cap_seed hs (3,4,9) true (12870093351/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12870093351/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((8150874617/12600200000))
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
    cap_seed hs (2,4,6) true (5214673306007/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((5214673306007/10040000000000))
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
    cap_seed hs (0,4,9) true (6509149029/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((6509149029/7875125000))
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
    cap_seed hs (0,4,5) true (2600157292669/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2600157292669/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2577090609/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2577090609/3150050000))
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
    cap_seed hs (0,2,1) true (18192951/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((18192951/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (32936965219769/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((32936965219769/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (32695562019769/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((32695562019769/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (666274599/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-666274599/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33717939/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33717939/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (546482845451/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-546482845451/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (66635737/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-66635737/125500000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (2885117864489/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2885117864489/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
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
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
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
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(1,[267, 49]), (-1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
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
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 78, 47], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [83, 80, 42], ⟨45, true, (72939/250000)⟩⟩, ⟨.polynomial 2, [93, 79, 91, 85, 28], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [89, 82, 88, 85, 26], ⟨36, true, (74473/500000)⟩⟩, ⟨.polynomial 4, [86, 81, 84, 83, 27], ⟨68, true, (68243/500000)⟩⟩, ⟨.polynomial 5, [71, 61, 70, 63, 15], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [97, 52, 91, 73, 21], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [75, 58, 74, 61, 12], ⟨234, true, (30331/250000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (30331/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨68, true, (68243/500000)⟩, ⟨36, true, (74473/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨45, true, (72939/250000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [76, 59, 75, 62, 24], ⟨138, true, (28533/250000)⟩⟩, ⟨.polynomial 8, [97, 47, 82, 75, 31], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [94, 44, 83, 59, 14], ⟨15, true, (123381/1000000)⟩⟩, ⟨.polynomial 9, [95, 45, 84, 60, 30], ⟨139, true, (115031/1000000)⟩⟩, ⟨.polynomial 10, [90, 54, 82, 59, 11], ⟨579, true, (102863/1000000)⟩⟩, ⟨.polynomial 11, [6, 53, 90, 64, 34], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [77, 48, 4, 53, 23], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [83, 97, 60, 105, 9, 101, 37], ⟨236, true, (29837/250000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (29837/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨139, true, (115031/1000000)⟩, ⟨15, true, (123381/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (28533/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [47, 101, 59, 5, 7, 94, 34], ⟨137, true, (123057/1000000)⟩⟩, ⟨.polynomial 15, [62, 80, 49, 9, 5, 82, 29], ⟨369, true, (197/1600)⟩⟩, ⟨.polynomial 16, [72, 74, 63, 81, 71, 8, 31], ⟨146, true, (187307/1000000)⟩⟩, ⟨.polynomial 17, [68, 75, 64, 79, 67, 9, 32], ⟨156, true, (136839/1000000)⟩⟩, ⟨.polynomial 18, [95, 6, 51, 105, 94, 67, 26], ⟨78, true, (26869/200000)⟩⟩, ⟨.polynomial 19, [19, 66, 100, 75, 103, 70, 46], ⟨456, true, (191647/1000000)⟩⟩, ⟨.polynomial 20, [101, 5, 94, 71, 100, 67, 47], ⟨567, true, (132371/1000000)⟩⟩, ⟨.polynomial 21, [88, 11, 79, 77, 86, 68, 37], ⟨469, true, (110619/500000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (110619/500000)⟩, ⟨567, true, (132371/1000000)⟩, ⟨456, true, (191647/1000000)⟩, ⟨78, true, (26869/200000)⟩, ⟨156, true, (136839/1000000)⟩, ⟨146, true, (187307/1000000)⟩, ⟨369, true, (197/1600)⟩, ⟨137, true, (123057/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [86, 12, 80, 73, 84, 69, 38], ⟨569, true, (3281/25000)⟩⟩, ⟨.polynomial 23, [11, 101, 102, 70, 18, 5, 51], ⟨168, true, (99179/1000000)⟩⟩, ⟨.polynomial 24, [116, 57, 90, 100, 107, 85, 29], ⟨27, true, (6461/62500)⟩⟩, ⟨.polynomial 25, [112, 57, 13, 99, 20, 4, 45], ⟨367, true, (24671/250000)⟩⟩, ⟨.polynomial 26, [13, 85, 18, 65, 91, 61, 40], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 27, [114, 59, 76, 24, 107, 73, 29], ⟨37, true, (77647/500000)⟩⟩, ⟨.polynomial 28, [3, 111, 94], ⟨24, true, (9043/31250)⟩⟩, ⟨.polynomial 29, [27, 107, 76], ⟨13, true, (167473/500000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (167473/500000)⟩, ⟨24, true, (9043/31250)⟩, ⟨37, true, (77647/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (24671/250000)⟩, ⟨27, true, (6461/62500)⟩, ⟨168, true, (99179/1000000)⟩, ⟨569, true, (3281/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (167473/500000)⟩, ⟨24, true, (9043/31250)⟩, ⟨37, true, (77647/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (24671/250000)⟩, ⟨27, true, (6461/62500)⟩, ⟨168, true, (99179/1000000)⟩, ⟨569, true, (3281/25000)⟩, ⟨469, true, (110619/500000)⟩, ⟨567, true, (132371/1000000)⟩, ⟨456, true, (191647/1000000)⟩, ⟨78, true, (26869/200000)⟩, ⟨146, true, (187307/1000000)⟩, ⟨369, true, (197/1600)⟩, ⟨236, true, (29837/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨139, true, (115031/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (28533/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (74473/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨139, false, (3861147821433/6275000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨39, false, (2577090609/3150050000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (18192951/50200000)⟩, ⟨25, false, (32936965219769/50200000000000)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨349, true, (546482845451/1568750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 33, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 71, 72, 74, 77, 79, 81, 82, 83, 84, 86, 87, 88, 89, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 108, 109, 111, 113, 114, 117, 119, 120, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [86, 84, 10], ⟨45, true, (377647/1000000)⟩⟩, ⟨.polynomial 31, [87, 83, 13], ⟨14, true, (373307/1000000)⟩⟩, ⟨.polynomial 32, [87, 13, 57], ⟨48, true, (64069/200000)⟩⟩, ⟨.polynomial 33, [87, 83, 12], ⟨57, true, (318371/1000000)⟩⟩, ⟨.polynomial 34, [84, 83, 7], ⟨79, true, (140159/500000)⟩⟩, ⟨.polynomial 35, [19, 27, 66], ⟨123, true, (315587/1000000)⟩⟩, ⟨.polynomial 36, [78, 75, 13], ⟨259, true, (7931/25000)⟩⟩, ⟨.polynomial 37, [29, 77, 60], ⟨127, true, (289239/1000000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (289239/1000000)⟩, ⟨259, true, (7931/25000)⟩, ⟨123, true, (315587/1000000)⟩, ⟨79, true, (140159/500000)⟩, ⟨57, true, (318371/1000000)⟩, ⟨48, true, (64069/200000)⟩, ⟨14, true, (373307/1000000)⟩, ⟨45, true, (377647/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [70, 12, 17], ⟨356, true, (64811/200000)⟩⟩, ⟨.polynomial 39, [71, 69, 26], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 40, [3, 60], ⟨59, true, (113773/1000000)⟩⟩, ⟨.polynomial 41, [9, 56], ⟨15, true, (131373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [63, 86, 97, 17, 61, 56], ⟨17, false, (589699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [64, 87, 98, 18, 34, 90, 78], ⟨378, true, (93599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [65, 88, 99, 19, 12, 90], ⟨147, true, (381/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 6, 99, 38, 96, 33, 69], ⟨169, true, (95337/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (95337/1000000)⟩, ⟨147, true, (381/2500)⟩, ⟨378, true, (93599/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨15, true, (131373/1000000)⟩, ⟨59, true, (113773/1000000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨356, true, (64811/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 78, 12, 18, 4, 79], ⟨157, true, (209117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [65, 79, 13, 19, 100, 33], ⟨578, true, (109131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 80, 14, 20, 99, 36, 72], ⟨179, true, (50501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 80, 101, 42, 30, 5, 71], ⟨678, true, (9891/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 81, 102, 43, 15, 80, 1], ⟨679, true, (121201/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 31, 105, 107, 18, 104], ⟨68, true, (71143/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [67, 32, 106, 108, 70, 90], ⟨356, false, (613271/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [68, 33, 107, 109, 63, 82], ⟨568, false, (12351/20000)⟩⟩]
def state6 : List Endpoint := [⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨68, true, (71143/500000)⟩, ⟨679, true, (121201/1000000)⟩, ⟨678, true, (9891/100000)⟩, ⟨179, true, (50501/500000)⟩, ⟨578, true, (109131/1000000)⟩, ⟨157, true, (209117/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 30, 2, 106, 114, 18, 101], ⟨236, true, (6753/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 86, 47, 0, 18, 15, 79], ⟨569, true, (31047/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 39, 95, 1, 115, 26, 107], ⟨16, true, (61441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 39, 49, 102, 104, 92, 47], ⟨368, true, (49863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 13, 20, 102, 105, 93, 48], ⟨378, true, (47621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [62, 86, 99, 103, 102, 37], ⟨479, true, (163879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [63, 87, 100, 104, 23, 88, 4], ⟨579, true, (28859/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [63, 39, 100, 106, 107, 50], ⟨126, true, (1634/15625)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (1634/15625)⟩, ⟨579, true, (28859/200000)⟩, ⟨479, true, (163879/1000000)⟩, ⟨378, true, (47621/500000)⟩, ⟨368, true, (49863/500000)⟩, ⟨16, true, (61441/500000)⟩, ⟨569, true, (31047/200000)⟩, ⟨236, true, (6753/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨126, true, (1634/15625)⟩, ⟨579, true, (28859/200000)⟩, ⟨479, true, (163879/1000000)⟩, ⟨378, true, (47621/500000)⟩, ⟨368, true, (49863/500000)⟩, ⟨16, true, (61441/500000)⟩, ⟨569, true, (31047/200000)⟩, ⟨236, true, (6753/50000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨68, true, (71143/500000)⟩, ⟨679, true, (121201/1000000)⟩, ⟨678, true, (9891/100000)⟩, ⟨578, true, (109131/1000000)⟩, ⟨157, true, (209117/1000000)⟩, ⟨169, true, (95337/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨59, true, (113773/1000000)⟩, ⟨356, true, (64811/200000)⟩, ⟨123, true, (315587/1000000)⟩, ⟨57, true, (318371/1000000)⟩, ⟨45, true, (377647/1000000)⟩, ⟨24, true, (9043/31250)⟩, ⟨367, true, (24671/250000)⟩, ⟨469, true, (110619/500000)⟩, ⟨567, true, (132371/1000000)⟩, ⟨146, true, (187307/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (74473/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨139, false, (3861147821433/6275000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨39, false, (2577090609/3150050000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨349, true, (546482845451/1568750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 23, 26, 28, 31, 33, 36, 40, 41, 44, 47, 48, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 106, 107, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [40, 24, 71, 76, 43, 67], ⟨369, false, (79289/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 3, 64, 70, 65, 27, 16], ⟨167, true, (103999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 27, 25, 67, 70, 64, 61], ⟨478, true, (60603/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [37, 15, 0, 63, 25, 89, 35], ⟨27, true, (127537/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [37, 61, 17, 18, 82, 23, 81], ⟨237, true, (71751/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 62, 18, 19, 23, 69, 9], ⟨367, true, (120801/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [14, 18, 19, 31, 91, 37, 36], ⟨37, true, (20193/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [15, 19, 20, 32, 88, 17], ⟨78, true, (68149/500000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (68149/500000)⟩, ⟨37, true, (20193/100000)⟩, ⟨367, true, (120801/1000000)⟩, ⟨237, true, (71751/500000)⟩, ⟨27, true, (127537/1000000)⟩, ⟨478, true, (60603/500000)⟩, ⟨167, true, (103999/1000000)⟩, ⟨369, false, (79289/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [87, 2], ⟨35, true, (720651/1000000)⟩⟩, ⟨.polynomial 43, [88, 21], ⟨58, true, (17469/25000)⟩⟩, ⟨.polynomial 44, [70, 8], ⟨124, true, (703849/1000000)⟩⟩, ⟨.polynomial 45, [71, 22], ⟨249, true, (721051/1000000)⟩⟩, ⟨.polynomial 46, [8, 95, 87], ⟨24, true, (313537/1000000)⟩⟩, ⟨.polynomial 47, [6, 96, 82], ⟨34, true, (38793/100000)⟩⟩, ⟨.polynomial 48, [45, 19, 78], ⟨13, true, (91207/250000)⟩⟩, ⟨.polynomial 49, [99, 20, 41], ⟨14, true, (403189/1000000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (403189/1000000)⟩, ⟨13, true, (91207/250000)⟩, ⟨34, true, (38793/100000)⟩, ⟨24, true, (313537/1000000)⟩, ⟨249, true, (721051/1000000)⟩, ⟨124, true, (703849/1000000)⟩, ⟨58, true, (17469/25000)⟩, ⟨35, true, (720651/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [99, 8, 13], ⟨48, true, (43813/125000)⟩⟩, ⟨.polynomial 51, [22, 96, 15], ⟨17, true, (319881/1000000)⟩⟩, ⟨.polynomial 52, [13, 91, 83], ⟨235, true, (164751/500000)⟩⟩, ⟨.polynomial 53, [26, 19, 83], ⟨123, true, (83159/250000)⟩⟩, ⟨.polynomial 54, [94, 91, 26], ⟨259, true, (68247/200000)⟩⟩, ⟨.polynomial 55, [21, 93, 19], ⟨127, true, (12063/40000)⟩⟩, ⟨.polynomial 56, [91, 16, 82], ⟨346, true, (306801/1000000)⟩⟩, ⟨.polynomial 57, [88, 17, 48], ⟨356, true, (86543/250000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (86543/250000)⟩, ⟨346, true, (306801/1000000)⟩, ⟨127, true, (12063/40000)⟩, ⟨259, true, (68247/200000)⟩, ⟨123, true, (83159/250000)⟩, ⟨235, true, (164751/500000)⟩, ⟨17, true, (319881/1000000)⟩, ⟨48, true, (43813/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [89, 87, 25], ⟨359, true, (66059/200000)⟩⟩, ⟨.polynomial 59, [85, 22, 37], ⟨468, true, (78279/250000)⟩⟩, ⟨.polynomial 3, [12, 108, 17, 110, 78], ⟨36, true, (31101/200000)⟩⟩, ⟨.polynomial 60, [18, 107, 12, 44, 80], ⟨15, true, (8291/62500)⟩⟩, ⟨.polynomial 4, [112, 18, 11, 110, 80], ⟨68, true, (9199/62500)⟩⟩, ⟨.polynomial 61, [16, 58, 116, 17, 71], ⟨29, true, (27819/250000)⟩⟩, ⟨.polynomial 5, [19, 101, 106, 59, 70], ⟨126, true, (105621/1000000)⟩⟩, ⟨.polynomial 6, [119, 59, 22, 108, 76], ⟨38, true, (4043/40000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (4043/40000)⟩, ⟨126, true, (105621/1000000)⟩, ⟨29, true, (27819/250000)⟩, ⟨68, true, (9199/62500)⟩, ⟨15, true, (8291/62500)⟩, ⟨36, true, (31101/200000)⟩, ⟨468, true, (78279/250000)⟩, ⟨359, true, (66059/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [12, 100, 109, 102, 78], ⟨138, true, (12169/100000)⟩⟩, ⟨.polynomial 62, [22, 93, 108, 59, 74], ⟨147, true, (159567/1000000)⟩⟩, ⟨.polynomial 63, [109, 58, 22, 94, 75], ⟨479, true, (84361/500000)⟩⟩, ⟨.polynomial 64, [26, 93, 7, 10, 71], ⟨59, true, (126453/1000000)⟩⟩, ⟨.polynomial 8, [123, 63, 116, 25, 87], ⟨129, true, (99/1000)⟩⟩, ⟨.polynomial 9, [22, 95, 117, 103, 72], ⟨15, true, (136353/1000000)⟩⟩, ⟨.polynomial 9, [23, 96, 118, 104, 86], ⟨139, true, (1017/8000)⟩⟩, ⟨.polynomial 11, [7, 101, 29, 107, 89], ⟨358, true, (19757/200000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (19757/200000)⟩, ⟨139, true, (1017/8000)⟩, ⟨15, true, (136353/1000000)⟩, ⟨129, true, (99/1000)⟩, ⟨59, true, (126453/1000000)⟩, ⟨479, true, (84361/500000)⟩, ⟨147, true, (159567/1000000)⟩, ⟨138, true, (12169/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (19757/200000)⟩, ⟨139, true, (1017/8000)⟩, ⟨15, true, (136353/1000000)⟩, ⟨129, true, (99/1000)⟩, ⟨59, true, (126453/1000000)⟩, ⟨479, true, (84361/500000)⟩, ⟨147, true, (159567/1000000)⟩, ⟨138, true, (12169/100000)⟩, ⟨38, true, (4043/40000)⟩, ⟨126, true, (105621/1000000)⟩, ⟨29, true, (27819/250000)⟩, ⟨68, true, (9199/62500)⟩, ⟨36, true, (31101/200000)⟩, ⟨468, true, (78279/250000)⟩, ⟨359, true, (66059/200000)⟩, ⟨356, true, (86543/250000)⟩, ⟨346, true, (306801/1000000)⟩, ⟨127, true, (12063/40000)⟩, ⟨259, true, (68247/200000)⟩, ⟨235, true, (164751/500000)⟩, ⟨17, true, (319881/1000000)⟩, ⟨48, true, (43813/125000)⟩, ⟨14, true, (403189/1000000)⟩, ⟨24, true, (313537/1000000)⟩, ⟨249, true, (721051/1000000)⟩, ⟨124, true, (703849/1000000)⟩, ⟨58, true, (17469/25000)⟩, ⟨35, true, (720651/1000000)⟩, ⟨37, true, (20193/100000)⟩, ⟨367, true, (120801/1000000)⟩, ⟨237, true, (71751/500000)⟩, ⟨27, true, (127537/1000000)⟩, ⟨167, true, (103999/1000000)⟩, ⟨369, false, (79289/200000)⟩, ⟨378, true, (47621/500000)⟩, ⟨16, true, (61441/500000)⟩, ⟨236, true, (6753/50000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨679, true, (121201/1000000)⟩, ⟨678, true, (9891/100000)⟩, ⟨169, true, (95337/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨57, true, (318371/1000000)⟩, ⟨45, true, (377647/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 43, 45, 47, 48, 49, 51, 52, 55, 56, 60, 61, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 113, 114, 115, 116, 117, 119, 120, 122, 123, 124, 126, 127, 128] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [24, 67, 3, 69, 49], ⟨149, true, (50641/500000)⟩⟩, ⟨.polynomial 65, [10, 87, 33, 24, 18, 88, 62], ⟨267, true, (23399/250000)⟩⟩, ⟨.polynomial 14, [68, 29, 36, 4, 9, 45, 59], ⟨137, true, (67741/500000)⟩⟩, ⟨.polynomial 16, [79, 80, 75, 27, 19, 6, 56], ⟨146, true, (19497/100000)⟩⟩, ⟨.polynomial 66, [87, 4, 44, 31, 15, 77, 42], ⟨78, true, (19191/125000)⟩⟩, ⟨.polynomial 19, [49, 77, 90, 81, 92, 79, 68], ⟨456, true, (163/800)⟩⟩, ⟨.polynomial 20, [91, 3, 89, 80, 49, 78, 69], ⟨567, true, (139669/1000000)⟩⟩, ⟨.polynomial 21, [88, 8, 84, 83, 31, 79, 61], ⟨469, true, (115081/500000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (115081/500000)⟩, ⟨567, true, (139669/1000000)⟩, ⟨456, true, (163/800)⟩, ⟨78, true, (19191/125000)⟩, ⟨146, true, (19497/100000)⟩, ⟨137, true, (67741/500000)⟩, ⟨267, true, (23399/250000)⟩, ⟨149, true, (50641/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [75, 20, 92, 23, 12, 80, 41], ⟨15, true, (147349/1000000)⟩⟩, ⟨.polynomial 68, [53, 43, 79, 37, 30, 82, 66], ⟨347, true, (99651/1000000)⟩⟩, ⟨.polynomial 69, [33, 51, 32, 87, 99, 2, 62], ⟨69, true, (20261/200000)⟩⟩, ⟨.polynomial 70, [39, 97, 1], ⟨34, true, (394581/1000000)⟩⟩, ⟨.polynomial 30, [99, 97, 6], ⟨45, true, (1559/4000)⟩⟩, ⟨.polynomial 33, [98, 96, 6], ⟨57, true, (325669/1000000)⟩⟩, ⟨.polynomial 34, [97, 3, 53], ⟨79, true, (157753/500000)⟩⟩, ⟨.polynomial 35, [51, 24, 87], ⟨123, true, (333681/1000000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (333681/1000000)⟩, ⟨79, true, (157753/500000)⟩, ⟨57, true, (325669/1000000)⟩, ⟨45, true, (1559/4000)⟩, ⟨34, true, (394581/1000000)⟩, ⟨69, true, (20261/200000)⟩, ⟨347, true, (99651/1000000)⟩, ⟨15, true, (147349/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [96, 14, 84], ⟨246, true, (69899/250000)⟩⟩, ⟨.polynomial 37, [26, 15, 49], ⟨127, true, (18951/62500)⟩⟩, ⟨.polynomial 72, [8, 89, 23], ⟨349, true, (361373/1000000)⟩⟩, ⟨.polynomial 38, [92, 48, 12], ⟨356, true, (35347/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [85, 100, 106, 51, 30, 70], ⟨279, false, (76287/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 1, 106, 33, 105, 22, 88], ⟨169, true, (4831/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 95, 8, 50, 13, 96], ⟨157, true, (107643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [87, 96, 9, 51, 49, 23], ⟨578, true, (55423/500000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (55423/500000)⟩, ⟨157, true, (107643/500000)⟩, ⟨169, true, (4831/50000)⟩, ⟨279, false, (76287/125000)⟩, ⟨356, true, (35347/100000)⟩, ⟨349, true, (361373/1000000)⟩, ⟨127, true, (18951/62500)⟩, ⟨246, true, (69899/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 97, 10, 52, 108, 25, 91], ⟨179, true, (105679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 97, 60, 37, 20, 59, 91], ⟨678, true, (50973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 98, 61, 38, 11, 97, 1], ⟨679, true, (127341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [89, 21, 112, 114, 15, 54], ⟨36, true, (78219/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [70, 60, 111, 63, 118, 12, 58], ⟨236, true, (3537/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 101, 38, 0, 53, 10, 28], ⟨469, true, (230237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [84, 102, 39, 1, 48, 44, 97], ⟨569, true, (82977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 27, 40, 14, 113, 106, 38], ⟨368, true, (102151/1000000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (102151/1000000)⟩, ⟨569, true, (82977/500000)⟩, ⟨469, true, (230237/1000000)⟩, ⟨236, true, (3537/25000)⟩, ⟨36, true, (78219/500000)⟩, ⟨679, true, (127341/1000000)⟩, ⟨678, true, (50973/500000)⟩, ⟨179, true, (105679/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨368, true, (102151/1000000)⟩, ⟨569, true, (82977/500000)⟩, ⟨469, true, (230237/1000000)⟩, ⟨236, true, (3537/25000)⟩, ⟨36, true, (78219/500000)⟩, ⟨679, true, (127341/1000000)⟩, ⟨678, true, (50973/500000)⟩, ⟨578, true, (55423/500000)⟩, ⟨157, true, (107643/500000)⟩, ⟨169, true, (4831/50000)⟩, ⟨279, false, (76287/125000)⟩, ⟨356, true, (35347/100000)⟩, ⟨349, true, (361373/1000000)⟩, ⟨127, true, (18951/62500)⟩, ⟨246, true, (69899/250000)⟩, ⟨123, true, (333681/1000000)⟩, ⟨57, true, (325669/1000000)⟩, ⟨45, true, (1559/4000)⟩, ⟨347, true, (99651/1000000)⟩, ⟨15, true, (147349/1000000)⟩, ⟨567, true, (139669/1000000)⟩, ⟨78, true, (19191/125000)⟩, ⟨146, true, (19497/100000)⟩, ⟨267, true, (23399/250000)⟩, ⟨149, true, (50641/500000)⟩, ⟨358, true, (19757/200000)⟩, ⟨129, true, (99/1000)⟩, ⟨147, true, (159567/1000000)⟩, ⟨138, true, (12169/100000)⟩, ⟨38, true, (4043/40000)⟩, ⟨468, true, (78279/250000)⟩, ⟨259, true, (68247/200000)⟩, ⟨235, true, (164751/500000)⟩, ⟨17, true, (319881/1000000)⟩, ⟨24, true, (313537/1000000)⟩, ⟨249, true, (721051/1000000)⟩, ⟨124, true, (703849/1000000)⟩, ⟨35, true, (720651/1000000)⟩, ⟨367, true, (120801/1000000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 25, 27, 28, 30, 31, 32, 35, 38, 39, 40, 45, 50, 51, 52, 55, 56, 57, 59, 61, 69, 70, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 27, 13, 77, 78, 72, 28], ⟨378, true, (24011/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [49, 66, 24, 78, 36, 3], ⟨479, true, (85167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [50, 67, 25, 79, 33, 68, 3], ⟨579, true, (15051/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [50, 5, 77, 17, 39, 29], ⟨126, true, (106261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [51, 6, 78, 18, 54, 16], ⟨369, false, (394551/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 10, 79, 28, 90, 38, 85], ⟨16, true, (127573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [51, 71, 44, 24, 92, 40, 90], ⟨27, true, (134183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 5, 75, 25, 76, 29, 16], ⟨167, true, (52523/500000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (52523/500000)⟩, ⟨27, true, (134183/1000000)⟩, ⟨16, true, (127573/1000000)⟩, ⟨369, false, (394551/1000000)⟩, ⟨126, true, (106261/1000000)⟩, ⟨579, true, (15051/100000)⟩, ⟨479, true, (85167/500000)⟩, ⟨378, true, (24011/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 28, 46, 78, 80, 75, 38], ⟨478, true, (126379/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [51, 72, 16, 17, 41, 24, 87], ⟨237, true, (19013/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 73, 17, 18, 21, 79, 10], ⟨367, true, (124807/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 17, 18, 31, 48, 15, 40], ⟨37, true, (53323/250000)⟩⟩, ⟨.polynomial 42, [91, 1], ⟨35, true, (724657/1000000)⟩⟩, ⟨.polynomial 43, [92, 19], ⟨58, true, (175449/250000)⟩⟩, ⟨.polynomial 44, [79, 6], ⟨124, true, (11014/15625)⟩⟩, ⟨.polynomial 45, [80, 20], ⟨249, true, (727191/1000000)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (727191/1000000)⟩, ⟨124, true, (11014/15625)⟩, ⟨58, true, (175449/250000)⟩, ⟨35, true, (724657/1000000)⟩, ⟨37, true, (53323/250000)⟩, ⟨367, true, (124807/1000000)⟩, ⟨237, true, (19013/125000)⟩, ⟨478, true, (126379/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [9, 98, 93], ⟨24, true, (320183/1000000)⟩⟩, ⟨.polynomial 47, [5, 99, 35], ⟨34, true, (405943/1000000)⟩⟩, ⟨.polynomial 48, [22, 12, 87], ⟨13, true, (377011/1000000)⟩⟩, ⟨.polynomial 49, [102, 13, 41], ⟨14, true, (415543/1000000)⟩⟩, ⟨.polynomial 50, [102, 41, 11], ⟨48, true, (372907/1000000)⟩⟩, ⟨.polynomial 51, [15, 100, 13], ⟨17, true, (325619/1000000)⟩⟩, ⟨.polynomial 52, [12, 97, 92], ⟨235, true, (42263/125000)⟩⟩, ⟨.polynomial 53, [26, 19, 92], ⟨123, true, (340741/1000000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (340741/1000000)⟩, ⟨235, true, (42263/125000)⟩, ⟨17, true, (325619/1000000)⟩, ⟨48, true, (372907/1000000)⟩, ⟨14, true, (415543/1000000)⟩, ⟨13, true, (377011/1000000)⟩, ⟨34, true, (405943/1000000)⟩, ⟨24, true, (320183/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [100, 98, 25], ⟨259, true, (175977/500000)⟩⟩, ⟨.polynomial 55, [21, 48, 17], ⟨127, true, (304903/1000000)⟩⟩, ⟨.polynomial 56, [44, 15, 91], ⟨346, true, (158729/500000)⟩⟩, ⟨.polynomial 57, [97, 16, 47], ⟨356, true, (89369/250000)⟩⟩, ⟨.polynomial 58, [98, 96, 25], ⟨359, true, (33651/100000)⟩⟩, ⟨.polynomial 59, [94, 20, 35], ⟨468, true, (12853/40000)⟩⟩, ⟨.polynomial 3, [12, 111, 17, 113, 89], ⟨36, true, (158593/1000000)⟩⟩, ⟨.polynomial 4, [114, 17, 10, 112, 90], ⟨68, true, (4711/31250)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (4711/31250)⟩, ⟨36, true, (158593/1000000)⟩, ⟨468, true, (12853/40000)⟩, ⟨359, true, (33651/100000)⟩, ⟨356, true, (89369/250000)⟩, ⟨346, true, (158729/500000)⟩, ⟨127, true, (304903/1000000)⟩, ⟨259, true, (175977/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [15, 58, 117, 16, 81], ⟨29, true, (56661/500000)⟩⟩, ⟨.polynomial 5, [18, 107, 47, 59, 80], ⟨126, true, (106373/1000000)⟩⟩, ⟨.polynomial 6, [120, 59, 21, 112, 86], ⟨38, true, (101701/1000000)⟩⟩, ⟨.polynomial 7, [11, 107, 113, 108, 88], ⟨138, true, (7677/62500)⟩⟩, ⟨.polynomial 62, [21, 101, 113, 58, 84], ⟨147, true, (80563/500000)⟩⟩, ⟨.polynomial 63, [114, 39, 21, 102, 85], ⟨479, true, (171433/1000000)⟩⟩, ⟨.polynomial 64, [25, 102, 57, 9, 81], ⟨59, true, (6673/50000)⟩⟩, ⟨.polynomial 8, [124, 63, 119, 24, 97], ⟨129, true, (99569/1000000)⟩⟩]
def state21 : List Endpoint := [⟨129, true, (99569/1000000)⟩, ⟨59, true, (6673/50000)⟩, ⟨479, true, (171433/1000000)⟩, ⟨147, true, (80563/500000)⟩, ⟨138, true, (7677/62500)⟩, ⟨38, true, (101701/1000000)⟩, ⟨126, true, (106373/1000000)⟩, ⟨29, true, (56661/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨129, true, (99569/1000000)⟩, ⟨59, true, (6673/50000)⟩, ⟨479, true, (171433/1000000)⟩, ⟨147, true, (80563/500000)⟩, ⟨138, true, (7677/62500)⟩, ⟨38, true, (101701/1000000)⟩, ⟨126, true, (106373/1000000)⟩, ⟨29, true, (56661/500000)⟩, ⟨68, true, (4711/31250)⟩, ⟨36, true, (158593/1000000)⟩, ⟨468, true, (12853/40000)⟩, ⟨359, true, (33651/100000)⟩, ⟨356, true, (89369/250000)⟩, ⟨346, true, (158729/500000)⟩, ⟨127, true, (304903/1000000)⟩, ⟨259, true, (175977/500000)⟩, ⟨235, true, (42263/125000)⟩, ⟨17, true, (325619/1000000)⟩, ⟨48, true, (372907/1000000)⟩, ⟨14, true, (415543/1000000)⟩, ⟨13, true, (377011/1000000)⟩, ⟨24, true, (320183/1000000)⟩, ⟨249, true, (727191/1000000)⟩, ⟨124, true, (11014/15625)⟩, ⟨58, true, (175449/250000)⟩, ⟨35, true, (724657/1000000)⟩, ⟨37, true, (53323/250000)⟩, ⟨367, true, (124807/1000000)⟩, ⟨237, true, (19013/125000)⟩, ⟨167, true, (52523/500000)⟩, ⟨27, true, (134183/1000000)⟩, ⟨16, true, (127573/1000000)⟩, ⟨369, false, (394551/1000000)⟩, ⟨378, true, (24011/250000)⟩, ⟨236, true, (3537/25000)⟩, ⟨679, true, (127341/1000000)⟩, ⟨678, true, (50973/500000)⟩, ⟨169, true, (4831/50000)⟩, ⟨246, true, (69899/250000)⟩, ⟨57, true, (325669/1000000)⟩, ⟨45, true, (1559/4000)⟩, ⟨15, true, (147349/1000000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 39, 43, 45, 46, 49, 54, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [20, 67, 83, 74, 58], ⟨139, true, (64421/500000)⟩⟩, ⟨.polynomial 11, [6, 71, 25, 76, 61], ⟨358, true, (49619/500000)⟩⟩, ⟨.polynomial 12, [24, 69, 2, 71, 51], ⟨149, true, (102111/1000000)⟩⟩, ⟨.polynomial 65, [9, 88, 32, 24, 17, 89, 64], ⟨267, true, (95463/1000000)⟩⟩, ⟨.polynomial 14, [70, 29, 37, 45, 8, 43, 61], ⟨137, true, (69337/500000)⟩⟩, ⟨.polynomial 16, [81, 82, 77, 27, 18, 5, 58], ⟨146, true, (197369/1000000)⟩⟩, ⟨.polynomial 66, [88, 4, 42, 31, 14, 79, 49], ⟨78, true, (158371/1000000)⟩⟩, ⟨.polynomial 19, [47, 79, 91, 83, 93, 81, 70], ⟨456, true, (41091/200000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (41091/200000)⟩, ⟨78, true, (158371/1000000)⟩, ⟨146, true, (197369/1000000)⟩, ⟨137, true, (69337/500000)⟩, ⟨267, true, (95463/1000000)⟩, ⟨149, true, (102111/1000000)⟩, ⟨358, true, (49619/500000)⟩, ⟨139, true, (64421/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [92, 3, 90, 82, 47, 80, 71], ⟨567, true, (35287/250000)⟩⟩, ⟨.polynomial 21, [47, 8, 86, 85, 31, 81, 63], ⟨469, true, (23187/100000)⟩⟩, ⟨.polynomial 67, [77, 19, 93, 22, 11, 82, 42], ⟨15, true, (153101/1000000)⟩⟩, ⟨.polynomial 68, [51, 44, 81, 37, 29, 84, 68], ⟨347, true, (52453/500000)⟩⟩, ⟨.polynomial 69, [33, 49, 31, 89, 100, 2, 64], ⟨69, true, (25997/250000)⟩⟩, ⟨.polynomial 70, [39, 98, 1], ⟨34, true, (205599/500000)⟩⟩, ⟨.polynomial 30, [100, 98, 6], ⟨45, true, (78291/200000)⟩⟩, ⟨.polynomial 33, [99, 97, 6], ⟨57, true, (81787/250000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (81787/250000)⟩, ⟨45, true, (78291/200000)⟩, ⟨34, true, (205599/500000)⟩, ⟨69, true, (25997/250000)⟩, ⟨347, true, (52453/500000)⟩, ⟨15, true, (153101/1000000)⟩, ⟨469, true, (23187/100000)⟩, ⟨567, true, (35287/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [98, 3, 51], ⟨79, true, (324329/1000000)⟩⟩, ⟨.polynomial 35, [51, 23, 89], ⟨123, true, (340853/1000000)⟩⟩, ⟨.polynomial 71, [98, 14, 86], ⟨246, true, (281463/1000000)⟩⟩, ⟨.polynomial 37, [25, 15, 48], ⟨127, true, (153441/500000)⟩⟩, ⟨.polynomial 72, [8, 91, 22], ⟨349, true, (369339/1000000)⟩⟩, ⟨.polynomial 38, [94, 48, 12], ⟨356, true, (71791/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [87, 102, 107, 52, 29, 72], ⟨279, false, (152501/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 1, 107, 32, 106, 22, 90], ⟨169, true, (48401/500000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (48401/500000)⟩, ⟨279, false, (152501/250000)⟩, ⟨356, true, (71791/200000)⟩, ⟨349, true, (369339/1000000)⟩, ⟨127, true, (153441/500000)⟩, ⟨246, true, (281463/1000000)⟩, ⟨123, true, (340853/1000000)⟩, ⟨79, true, (324329/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 97, 8, 50, 13, 98], ⟨157, true, (216803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [89, 98, 9, 51, 49, 23], ⟨578, true, (111503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 99, 10, 52, 109, 25, 93], ⟨179, true, (106377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 99, 58, 36, 20, 60, 93], ⟨678, true, (102799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 100, 59, 37, 11, 99, 1], ⟨679, true, (128811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [91, 21, 113, 115, 15, 54], ⟨36, true, (15933/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [74, 59, 112, 61, 119, 12, 58], ⟨236, true, (72437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 103, 37, 0, 53, 10, 28], ⟨469, true, (233261/1000000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (233261/1000000)⟩, ⟨236, true, (72437/500000)⟩, ⟨36, true, (15933/100000)⟩, ⟨679, true, (128811/1000000)⟩, ⟨678, true, (102799/1000000)⟩, ⟨179, true, (106377/1000000)⟩, ⟨578, true, (111503/1000000)⟩, ⟨157, true, (216803/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨469, true, (233261/1000000)⟩, ⟨236, true, (72437/500000)⟩, ⟨36, true, (15933/100000)⟩, ⟨679, true, (128811/1000000)⟩, ⟨678, true, (102799/1000000)⟩, ⟨578, true, (111503/1000000)⟩, ⟨157, true, (216803/1000000)⟩, ⟨169, true, (48401/500000)⟩, ⟨279, false, (152501/250000)⟩, ⟨356, true, (71791/200000)⟩, ⟨349, true, (369339/1000000)⟩, ⟨127, true, (153441/500000)⟩, ⟨246, true, (281463/1000000)⟩, ⟨123, true, (340853/1000000)⟩, ⟨57, true, (81787/250000)⟩, ⟨45, true, (78291/200000)⟩, ⟨347, true, (52453/500000)⟩, ⟨15, true, (153101/1000000)⟩, ⟨567, true, (35287/250000)⟩, ⟨78, true, (158371/1000000)⟩, ⟨146, true, (197369/1000000)⟩, ⟨267, true, (95463/1000000)⟩, ⟨149, true, (102111/1000000)⟩, ⟨358, true, (49619/500000)⟩, ⟨129, true, (99569/1000000)⟩, ⟨147, true, (80563/500000)⟩, ⟨138, true, (7677/62500)⟩, ⟨38, true, (101701/1000000)⟩, ⟨126, true, (106373/1000000)⟩, ⟨468, true, (12853/40000)⟩, ⟨359, true, (33651/100000)⟩, ⟨259, true, (175977/500000)⟩, ⟨235, true, (42263/125000)⟩, ⟨17, true, (325619/1000000)⟩, ⟨24, true, (320183/1000000)⟩, ⟨249, true, (727191/1000000)⟩, ⟨124, true, (11014/15625)⟩, ⟨35, true, (724657/1000000)⟩, ⟨367, true, (124807/1000000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 25, 26, 28, 29, 30, 32, 35, 36, 37, 38, 42, 43, 47, 48, 49, 53, 54, 55, 57, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [51, 68, 28, 1, 31, 30, 63], ⟨569, true, (5273/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 21, 29, 13, 78, 72, 27], ⟨368, true, (102579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 27, 13, 78, 79, 73, 28], ⟨378, true, (19233/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [51, 67, 24, 79, 38, 3], ⟨479, true, (85987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [52, 68, 25, 80, 35, 69, 3], ⟨579, true, (4779/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [52, 5, 78, 17, 41, 29], ⟨126, true, (53383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [53, 6, 79, 18, 56, 16], ⟨369, false, (196051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [54, 7, 80, 19, 56, 29], ⟨146, false, (469241/1000000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (469241/1000000)⟩, ⟨369, false, (196051/500000)⟩, ⟨126, true, (53383/500000)⟩, ⟨579, true, (4779/31250)⟩, ⟨479, true, (85987/500000)⟩, ⟨378, true, (19233/200000)⟩, ⟨368, true, (102579/1000000)⟩, ⟨569, true, (5273/31250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 11, 81, 29, 92, 41, 87], ⟨16, true, (8029/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [54, 73, 47, 25, 94, 43, 92], ⟨27, true, (136831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 6, 77, 26, 78, 30, 17], ⟨167, true, (52683/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 29, 49, 80, 82, 77, 40], ⟨478, true, (15953/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [54, 74, 17, 18, 44, 25, 89], ⟨237, true, (154239/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 75, 18, 19, 22, 81, 11], ⟨367, true, (31389/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 18, 19, 32, 51, 16, 41], ⟨37, true, (43161/200000)⟩⟩, ⟨.polynomial 42, [93, 1], ⟨35, true, (362703/500000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (362703/500000)⟩, ⟨37, true, (43161/200000)⟩, ⟨367, true, (31389/250000)⟩, ⟨237, true, (154239/1000000)⟩, ⟨478, true, (15953/125000)⟩, ⟨167, true, (52683/500000)⟩, ⟨27, true, (136831/1000000)⟩, ⟨16, true, (8029/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [94, 20], ⟨58, true, (702649/1000000)⟩⟩, ⟨.polynomial 44, [81, 6], ⟨124, true, (11019/15625)⟩⟩, ⟨.polynomial 45, [82, 21], ⟨249, true, (728661/1000000)⟩⟩, ⟨.polynomial 46, [9, 100, 95], ⟨24, true, (322831/1000000)⟩⟩, ⟨.polynomial 47, [5, 101, 36], ⟨34, true, (413711/1000000)⟩⟩, ⟨.polynomial 49, [103, 12, 41], ⟨14, true, (418833/1000000)⟩⟩, ⟨.polynomial 50, [103, 41, 10], ⟨48, true, (75799/200000)⟩⟩, ⟨.polynomial 51, [14, 101, 12], ⟨17, true, (32683/100000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (32683/100000)⟩, ⟨48, true, (75799/200000)⟩, ⟨14, true, (418833/1000000)⟩, ⟨34, true, (413711/1000000)⟩, ⟨24, true, (322831/1000000)⟩, ⟨249, true, (728661/1000000)⟩, ⟨124, true, (11019/15625)⟩, ⟨58, true, (702649/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [11, 98, 93], ⟨235, true, (340239/1000000)⟩⟩, ⟨.polynomial 53, [26, 19, 93], ⟨123, true, (1077/3125)⟩⟩, ⟨.polynomial 54, [101, 99, 25], ⟨259, true, (22171/62500)⟩⟩, ⟨.polynomial 73, [48, 100, 30], ⟨279, true, (158637/500000)⟩⟩, ⟨.polynomial 56, [44, 14, 92], ⟨346, true, (161731/500000)⟩⟩, ⟨.polynomial 57, [98, 15, 47], ⟨356, true, (44963/125000)⟩⟩, ⟨.polynomial 58, [99, 97, 25], ⟨359, true, (21183/62500)⟩⟩, ⟨.polynomial 59, [95, 19, 35], ⟨468, true, (323423/1000000)⟩⟩]
def state29 : List Endpoint := [⟨468, true, (323423/1000000)⟩, ⟨359, true, (21183/62500)⟩, ⟨356, true, (44963/125000)⟩, ⟨346, true, (161731/500000)⟩, ⟨279, true, (158637/500000)⟩, ⟨259, true, (22171/62500)⟩, ⟨123, true, (1077/3125)⟩, ⟨235, true, (340239/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨468, true, (323423/1000000)⟩, ⟨359, true, (21183/62500)⟩, ⟨356, true, (44963/125000)⟩, ⟨346, true, (161731/500000)⟩, ⟨279, true, (158637/500000)⟩, ⟨259, true, (22171/62500)⟩, ⟨123, true, (1077/3125)⟩, ⟨235, true, (340239/1000000)⟩, ⟨17, true, (32683/100000)⟩, ⟨48, true, (75799/200000)⟩, ⟨14, true, (418833/1000000)⟩, ⟨34, true, (413711/1000000)⟩, ⟨24, true, (322831/1000000)⟩, ⟨249, true, (728661/1000000)⟩, ⟨124, true, (11019/15625)⟩, ⟨58, true, (702649/1000000)⟩, ⟨35, true, (362703/500000)⟩, ⟨37, true, (43161/200000)⟩, ⟨367, true, (31389/250000)⟩, ⟨237, true, (154239/1000000)⟩, ⟨167, true, (52683/500000)⟩, ⟨27, true, (136831/1000000)⟩, ⟨16, true, (8029/62500)⟩, ⟨146, false, (469241/1000000)⟩, ⟨369, false, (196051/500000)⟩, ⟨378, true, (19233/200000)⟩, ⟨469, true, (233261/1000000)⟩, ⟨236, true, (72437/500000)⟩, ⟨679, true, (128811/1000000)⟩, ⟨678, true, (102799/1000000)⟩, ⟨169, true, (48401/500000)⟩, ⟨246, true, (281463/1000000)⟩, ⟨57, true, (81787/250000)⟩, ⟨45, true, (78291/200000)⟩, ⟨15, true, (153101/1000000)⟩, ⟨146, true, (197369/1000000)⟩, ⟨149, true, (102111/1000000)⟩, ⟨358, true, (49619/500000)⟩, ⟨129, true, (99569/1000000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 32, 33, 35, 36, 39, 44, 46, 47, 49, 52, 54, 55, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 3, [11, 80, 16, 82, 58], ⟨36, true, (39947/250000)⟩⟩, ⟨.polynomial 4, [83, 16, 10, 81, 59], ⟨68, true, (75863/500000)⟩⟩, ⟨.polynomial 61, [14, 40, 86, 15, 51], ⟨29, true, (113987/1000000)⟩⟩, ⟨.polynomial 5, [17, 76, 34, 41, 50], ⟨126, true, (267/2500)⟩⟩, ⟨.polynomial 6, [89, 41, 20, 81, 56], ⟨38, true, (2037/20000)⟩⟩, ⟨.polynomial 7, [11, 76, 82, 77, 58], ⟨138, true, (61691/500000)⟩⟩, ⟨.polynomial 62, [20, 70, 82, 41, 54], ⟨147, true, (161613/1000000)⟩⟩, ⟨.polynomial 63, [83, 33, 20, 71, 55], ⟨479, true, (86119/500000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (86119/500000)⟩, ⟨147, true, (161613/1000000)⟩, ⟨138, true, (61691/500000)⟩, ⟨38, true, (2037/20000)⟩, ⟨126, true, (267/2500)⟩, ⟨29, true, (113987/1000000)⟩, ⟨68, true, (75863/500000)⟩, ⟨36, true, (39947/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [24, 71, 42, 9, 51], ⟨59, true, (13617/100000)⟩⟩, ⟨.polynomial 8, [93, 45, 88, 23, 66], ⟨129, true, (99711/1000000)⟩⟩, ⟨.polynomial 74, [82, 40, 78, 46, 33], ⟨139, true, (32443/250000)⟩⟩, ⟨.polynomial 11, [6, 77, 26, 82, 67], ⟨358, true, (49681/500000)⟩⟩, ⟨.polynomial 12, [25, 75, 2, 77, 58], ⟨149, true, (10231/100000)⟩⟩, ⟨.polynomial 75, [41, 25, 17, 95, 86, 94, 68], ⟨267, true, (96473/1000000)⟩⟩, ⟨.polynomial 14, [76, 30, 39, 48, 8, 46, 68], ⟨137, true, (69909/500000)⟩⟩, ⟨.polynomial 16, [87, 88, 83, 28, 18, 5, 65], ⟨146, true, (99203/500000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (99203/500000)⟩, ⟨137, true, (69909/500000)⟩, ⟨267, true, (96473/1000000)⟩, ⟨149, true, (10231/100000)⟩, ⟨358, true, (49681/500000)⟩, ⟨139, true, (32443/250000)⟩, ⟨129, true, (99711/1000000)⟩, ⟨59, true, (13617/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [94, 4, 45, 32, 14, 85, 56], ⟨78, true, (159671/1000000)⟩⟩, ⟨.polynomial 19, [50, 85, 97, 89, 99, 87, 76], ⟨456, true, (41139/200000)⟩⟩, ⟨.polynomial 20, [98, 3, 96, 88, 50, 86, 77], ⟨567, true, (141517/1000000)⟩⟩, ⟨.polynomial 67, [82, 18, 98, 21, 10, 87, 43], ⟨15, true, (155511/1000000)⟩⟩, ⟨.polynomial 68, [53, 45, 86, 37, 29, 89, 74], ⟨347, true, (106059/1000000)⟩⟩, ⟨.polynomial 69, [33, 51, 31, 94, 105, 47, 70], ⟨69, true, (26211/250000)⟩⟩, ⟨.polynomial 70, [39, 103, 1], ⟨34, true, (25929/62500)⟩⟩, ⟨.polynomial 30, [105, 103, 5], ⟨45, true, (78339/200000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (78339/200000)⟩, ⟨34, true, (25929/62500)⟩, ⟨69, true, (26211/250000)⟩, ⟨347, true, (106059/1000000)⟩, ⟨15, true, (155511/1000000)⟩, ⟨567, true, (141517/1000000)⟩, ⟨456, true, (41139/200000)⟩, ⟨78, true, (159671/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [104, 102, 5], ⟨57, true, (327517/1000000)⟩⟩, ⟨.polynomial 34, [103, 3, 53], ⟨79, true, (65331/200000)⟩⟩, ⟨.polynomial 35, [53, 22, 94], ⟨123, true, (172337/500000)⟩⟩, ⟨.polynomial 71, [103, 13, 91], ⟨246, true, (282473/1000000)⟩⟩, ⟨.polynomial 37, [24, 14, 48], ⟨127, true, (308639/1000000)⟩⟩, ⟨.polynomial 72, [8, 96, 21], ⟨349, true, (371297/1000000)⟩⟩, ⟨.polynomial 38, [99, 48, 11], ⟨356, true, (360073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [92, 107, 112, 52, 28, 78], ⟨279, false, (609909/1000000)⟩⟩]
def state33 : List Endpoint := [⟨279, false, (609909/1000000)⟩, ⟨356, true, (360073/1000000)⟩, ⟨349, true, (371297/1000000)⟩, ⟨127, true, (308639/1000000)⟩, ⟨246, true, (282473/1000000)⟩, ⟨123, true, (172337/500000)⟩, ⟨79, true, (65331/200000)⟩, ⟨57, true, (327517/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 1, 112, 31, 111, 21, 95], ⟨169, true, (96901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [93, 102, 8, 50, 13, 103], ⟨157, true, (43457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [94, 103, 9, 51, 49, 22], ⟨578, true, (55841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 104, 10, 52, 114, 24, 98], ⟨179, true, (5337/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [95, 104, 58, 35, 19, 61, 98], ⟨678, true, (10301/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [96, 105, 59, 36, 11, 104, 1], ⟨679, true, (129251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [96, 20, 118, 120, 15, 54], ⟨36, true, (3199/20000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [80, 59, 117, 61, 124, 12, 58], ⟨236, true, (146031/1000000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (146031/1000000)⟩, ⟨36, true, (3199/20000)⟩, ⟨679, true, (129251/1000000)⟩, ⟨678, true, (10301/100000)⟩, ⟨179, true, (5337/50000)⟩, ⟨578, true, (55841/500000)⟩, ⟨157, true, (43457/200000)⟩, ⟨169, true, (96901/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨236, true, (146031/1000000)⟩, ⟨36, true, (3199/20000)⟩, ⟨679, true, (129251/1000000)⟩, ⟨678, true, (10301/100000)⟩, ⟨578, true, (55841/500000)⟩, ⟨157, true, (43457/200000)⟩, ⟨169, true, (96901/1000000)⟩, ⟨279, false, (609909/1000000)⟩, ⟨356, true, (360073/1000000)⟩, ⟨349, true, (371297/1000000)⟩, ⟨127, true, (308639/1000000)⟩, ⟨246, true, (282473/1000000)⟩, ⟨123, true, (172337/500000)⟩, ⟨57, true, (327517/1000000)⟩, ⟨45, true, (78339/200000)⟩, ⟨347, true, (106059/1000000)⟩, ⟨15, true, (155511/1000000)⟩, ⟨567, true, (141517/1000000)⟩, ⟨78, true, (159671/1000000)⟩, ⟨146, true, (99203/500000)⟩, ⟨267, true, (96473/1000000)⟩, ⟨149, true, (10231/100000)⟩, ⟨358, true, (49681/500000)⟩, ⟨129, true, (99711/1000000)⟩, ⟨147, true, (161613/1000000)⟩, ⟨138, true, (61691/500000)⟩, ⟨38, true, (2037/20000)⟩, ⟨126, true, (267/2500)⟩, ⟨468, true, (323423/1000000)⟩, ⟨359, true, (21183/62500)⟩, ⟨259, true, (22171/62500)⟩, ⟨235, true, (340239/1000000)⟩, ⟨17, true, (32683/100000)⟩, ⟨24, true, (322831/1000000)⟩, ⟨249, true, (728661/1000000)⟩, ⟨124, true, (11019/15625)⟩, ⟨35, true, (362703/500000)⟩, ⟨367, true, (31389/250000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 23, 24, 26, 27, 28, 30, 33, 34, 35, 36, 40, 41, 45, 47, 48, 52, 53, 54, 56, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 67, 27, 0, 34, 9, 21], ⟨469, true, (234097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [51, 68, 28, 1, 31, 30, 63], ⟨569, true, (169677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 21, 29, 13, 78, 72, 27], ⟨368, true, (102791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 27, 13, 78, 79, 73, 28], ⟨378, true, (96223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [51, 67, 24, 79, 38, 3], ⟨479, true, (172387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [52, 68, 25, 80, 35, 69, 3], ⟨579, true, (76797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [52, 5, 78, 17, 41, 29], ⟨126, true, (106961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [53, 6, 79, 18, 56, 16], ⟨369, false, (391027/1000000)⟩⟩]
def state35 : List Endpoint := [⟨369, false, (391027/1000000)⟩, ⟨126, true, (106961/1000000)⟩, ⟨579, true, (76797/500000)⟩, ⟨479, true, (172387/1000000)⟩, ⟨378, true, (96223/1000000)⟩, ⟨368, true, (102791/1000000)⟩, ⟨569, true, (169677/1000000)⟩, ⟨469, true, (234097/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [54, 7, 80, 19, 56, 29], ⟨146, false, (468049/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 11, 81, 29, 92, 41, 87], ⟨16, true, (64327/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [54, 73, 47, 25, 94, 43, 92], ⟨27, true, (17201/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 6, 77, 26, 78, 30, 17], ⟨167, true, (52751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 29, 49, 80, 82, 77, 40], ⟨478, true, (63971/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [54, 74, 17, 18, 44, 25, 89], ⟨237, true, (38763/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 75, 18, 19, 22, 81, 11], ⟨367, true, (7859/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 18, 19, 32, 51, 16, 41], ⟨37, true, (216369/1000000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (216369/1000000)⟩, ⟨367, true, (7859/62500)⟩, ⟨237, true, (38763/250000)⟩, ⟨478, true, (63971/500000)⟩, ⟨167, true, (52751/500000)⟩, ⟨27, true, (17201/125000)⟩, ⟨16, true, (64327/500000)⟩, ⟨146, false, (468049/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [93, 1], ⟨35, true, (362797/500000)⟩⟩, ⟨.polynomial 43, [94, 20], ⟨58, true, (35143/50000)⟩⟩, ⟨.polynomial 44, [81, 6], ⟨124, true, (88169/125000)⟩⟩, ⟨.polynomial 45, [82, 21], ⟨249, true, (729101/1000000)⟩⟩, ⟨.polynomial 46, [9, 100, 95], ⟨24, true, (40451/125000)⟩⟩, ⟨.polynomial 47, [5, 101, 36], ⟨34, true, (103857/250000)⟩⟩, ⟨.polynomial 49, [103, 12, 41], ⟨14, true, (21003/50000)⟩⟩, ⟨.polynomial 50, [103, 41, 10], ⟨48, true, (380613/1000000)⟩⟩]
def state37 : List Endpoint := [⟨48, true, (380613/1000000)⟩, ⟨14, true, (21003/50000)⟩, ⟨34, true, (103857/250000)⟩, ⟨24, true, (40451/125000)⟩, ⟨249, true, (729101/1000000)⟩, ⟨124, true, (88169/125000)⟩, ⟨58, true, (35143/50000)⟩, ⟨35, true, (362797/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [14, 101, 12], ⟨17, true, (81789/250000)⟩⟩, ⟨.polynomial 52, [11, 98, 93], ⟨235, true, (85263/250000)⟩⟩, ⟨.polynomial 53, [26, 19, 93], ⟨123, true, (43249/125000)⟩⟩, ⟨.polynomial 54, [101, 99, 25], ⟨259, true, (355677/1000000)⟩⟩, ⟨.polynomial 73, [48, 100, 30], ⟨279, true, (79681/250000)⟩⟩, ⟨.polynomial 56, [44, 14, 92], ⟨346, true, (324803/1000000)⟩⟩, ⟨.polynomial 57, [98, 15, 47], ⟨356, true, (360261/1000000)⟩⟩, ⟨.polynomial 58, [99, 97, 25], ⟨359, true, (169797/500000)⟩⟩]
def state38 : List Endpoint := [⟨359, true, (169797/500000)⟩, ⟨356, true, (360261/1000000)⟩, ⟨346, true, (324803/1000000)⟩, ⟨279, true, (79681/250000)⟩, ⟨259, true, (355677/1000000)⟩, ⟨123, true, (43249/125000)⟩, ⟨235, true, (85263/250000)⟩, ⟨17, true, (81789/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [95, 19, 35], ⟨468, true, (20247/62500)⟩⟩, ⟨.polynomial 3, [11, 112, 16, 114, 90], ⟨36, true, (32011/200000)⟩⟩, ⟨.polynomial 4, [115, 16, 10, 113, 91], ⟨68, true, (151983/1000000)⟩⟩, ⟨.polynomial 61, [14, 58, 118, 15, 83], ⟨29, true, (57087/500000)⟩⟩, ⟨.polynomial 5, [17, 108, 47, 59, 82], ⟨126, true, (4279/40000)⟩⟩, ⟨.polynomial 6, [121, 59, 20, 113, 88], ⟨38, true, (1592/15625)⟩⟩, ⟨.polynomial 7, [11, 108, 114, 109, 90], ⟨138, true, (30893/250000)⟩⟩, ⟨.polynomial 62, [20, 102, 114, 58, 86], ⟨147, true, (161823/1000000)⟩⟩]
def state39 : List Endpoint := [⟨147, true, (161823/1000000)⟩, ⟨138, true, (30893/250000)⟩, ⟨38, true, (1592/15625)⟩, ⟨126, true, (4279/40000)⟩, ⟨29, true, (57087/500000)⟩, ⟨68, true, (151983/1000000)⟩, ⟨36, true, (32011/200000)⟩, ⟨468, true, (20247/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨147, true, (161823/1000000)⟩, ⟨138, true, (30893/250000)⟩, ⟨38, true, (1592/15625)⟩, ⟨126, true, (4279/40000)⟩, ⟨29, true, (57087/500000)⟩, ⟨68, true, (151983/1000000)⟩, ⟨36, true, (32011/200000)⟩, ⟨468, true, (20247/62500)⟩, ⟨359, true, (169797/500000)⟩, ⟨356, true, (360261/1000000)⟩, ⟨346, true, (324803/1000000)⟩, ⟨279, true, (79681/250000)⟩, ⟨259, true, (355677/1000000)⟩, ⟨235, true, (85263/250000)⟩, ⟨17, true, (81789/250000)⟩, ⟨48, true, (380613/1000000)⟩, ⟨14, true, (21003/50000)⟩, ⟨24, true, (40451/125000)⟩, ⟨249, true, (729101/1000000)⟩, ⟨124, true, (88169/125000)⟩, ⟨58, true, (35143/50000)⟩, ⟨35, true, (362797/500000)⟩, ⟨37, true, (216369/1000000)⟩, ⟨367, true, (7859/62500)⟩, ⟨237, true, (38763/250000)⟩, ⟨167, true, (52751/500000)⟩, ⟨27, true, (17201/125000)⟩, ⟨16, true, (64327/500000)⟩, ⟨146, false, (468049/1000000)⟩, ⟨369, false, (391027/1000000)⟩, ⟨378, true, (96223/1000000)⟩, ⟨469, true, (234097/1000000)⟩, ⟨236, true, (146031/1000000)⟩, ⟨679, true, (129251/1000000)⟩, ⟨678, true, (10301/100000)⟩, ⟨169, true, (96901/1000000)⟩, ⟨57, true, (327517/1000000)⟩, ⟨45, true, (78339/200000)⟩, ⟨15, true, (155511/1000000)⟩, ⟨149, true, (10231/100000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 36, 39, 40, 42, 43, 46, 53, 54, 56, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [77, 31, 18, 65, 49], ⟨479, true, (86233/500000)⟩⟩, ⟨.polynomial 64, [22, 65, 39, 9, 45], ⟨59, true, (3431/25000)⟩⟩, ⟨.polynomial 8, [87, 41, 82, 21, 60], ⟨129, true, (12469/125000)⟩⟩, ⟨.polynomial 74, [76, 38, 72, 42, 31], ⟨139, true, (65127/500000)⟩⟩, ⟨.polynomial 11, [6, 71, 24, 76, 61], ⟨358, true, (1553/15625)⟩⟩, ⟨.polynomial 12, [23, 69, 2, 71, 52], ⟨149, true, (102369/1000000)⟩⟩, ⟨.polynomial 75, [39, 23, 17, 89, 80, 88, 62], ⟨267, true, (96929/1000000)⟩⟩, ⟨.polynomial 14, [70, 28, 37, 45, 8, 43, 62], ⟨137, true, (28047/200000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (28047/200000)⟩, ⟨267, true, (96929/1000000)⟩, ⟨149, true, (102369/1000000)⟩, ⟨358, true, (1553/15625)⟩, ⟨139, true, (65127/500000)⟩, ⟨129, true, (12469/125000)⟩, ⟨59, true, (3431/25000)⟩, ⟨479, true, (86233/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 16, [81, 82, 77, 26, 18, 5, 59], ⟨146, true, (3104/15625)⟩⟩, ⟨.polynomial 66, [88, 4, 43, 30, 14, 79, 50], ⟨78, true, (39999/250000)⟩⟩, ⟨.polynomial 19, [47, 79, 91, 83, 93, 81, 70], ⟨456, true, (205729/1000000)⟩⟩, ⟨.polynomial 20, [92, 3, 90, 82, 47, 80, 71], ⟨567, true, (35407/250000)⟩⟩, ⟨.polynomial 67, [76, 18, 92, 21, 10, 81, 41], ⟨15, true, (156389/1000000)⟩⟩, ⟨.polynomial 68, [50, 43, 80, 35, 28, 83, 68], ⟨347, true, (106343/1000000)⟩⟩, ⟨.polynomial 69, [31, 49, 30, 88, 99, 45, 64], ⟨69, true, (21037/200000)⟩⟩, ⟨.polynomial 70, [37, 97, 1], ⟨34, true, (12991/31250)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (12991/31250)⟩, ⟨69, true, (21037/200000)⟩, ⟨347, true, (106343/1000000)⟩, ⟨15, true, (156389/1000000)⟩, ⟨567, true, (35407/250000)⟩, ⟨456, true, (205729/1000000)⟩, ⟨78, true, (39999/250000)⟩, ⟨146, true, (3104/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [99, 97, 5], ⟨45, true, (391729/1000000)⟩⟩, ⟨.polynomial 33, [98, 96, 5], ⟨57, true, (81907/250000)⟩⟩, ⟨.polynomial 34, [97, 3, 51], ⟨79, true, (81859/250000)⟩⟩, ⟨.polynomial 35, [51, 22, 88], ⟨123, true, (173003/500000)⟩⟩, ⟨.polynomial 71, [97, 13, 85], ⟨246, true, (282929/1000000)⟩⟩, ⟨.polynomial 37, [24, 14, 46], ⟨127, true, (154703/500000)⟩⟩, ⟨.polynomial 72, [8, 90, 21], ⟨349, true, (371809/1000000)⟩⟩, ⟨.polynomial 38, [93, 46, 11], ⟨356, true, (90093/250000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (90093/250000)⟩, ⟨349, true, (371809/1000000)⟩, ⟨127, true, (154703/500000)⟩, ⟨246, true, (282929/1000000)⟩, ⟨123, true, (173003/500000)⟩, ⟨79, true, (81859/250000)⟩, ⟨57, true, (81907/250000)⟩, ⟨45, true, (391729/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [86, 101, 106, 50, 28, 72], ⟨279, false, (304941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 1, 106, 31, 105, 21, 89], ⟨169, true, (12119/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 96, 8, 48, 13, 97], ⟨157, true, (217447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [88, 97, 9, 49, 47, 22], ⟨578, true, (6983/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 98, 10, 50, 108, 24, 92], ⟨179, true, (4277/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 98, 56, 35, 19, 59, 92], ⟨678, true, (25767/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 99, 57, 36, 11, 98, 1], ⟨679, true, (129411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [90, 20, 112, 114, 15, 52], ⟨36, true, (32019/200000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (32019/200000)⟩, ⟨679, true, (129411/1000000)⟩, ⟨678, true, (25767/250000)⟩, ⟨179, true, (4277/40000)⟩, ⟨578, true, (6983/62500)⟩, ⟨157, true, (217447/1000000)⟩, ⟨169, true, (12119/125000)⟩, ⟨279, false, (304941/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨36, true, (32019/200000)⟩, ⟨679, true, (129411/1000000)⟩, ⟨678, true, (25767/250000)⟩, ⟨578, true, (6983/62500)⟩, ⟨157, true, (217447/1000000)⟩, ⟨169, true, (12119/125000)⟩, ⟨279, false, (304941/500000)⟩, ⟨356, true, (90093/250000)⟩, ⟨349, true, (371809/1000000)⟩, ⟨127, true, (154703/500000)⟩, ⟨246, true, (282929/1000000)⟩, ⟨123, true, (173003/500000)⟩, ⟨57, true, (81907/250000)⟩, ⟨45, true, (391729/1000000)⟩, ⟨347, true, (106343/1000000)⟩, ⟨15, true, (156389/1000000)⟩, ⟨567, true, (35407/250000)⟩, ⟨78, true, (39999/250000)⟩, ⟨146, true, (3104/15625)⟩, ⟨267, true, (96929/1000000)⟩, ⟨149, true, (102369/1000000)⟩, ⟨358, true, (1553/15625)⟩, ⟨129, true, (12469/125000)⟩, ⟨147, true, (161823/1000000)⟩, ⟨138, true, (30893/250000)⟩, ⟨38, true, (1592/15625)⟩, ⟨126, true, (4279/40000)⟩, ⟨468, true, (20247/62500)⟩, ⟨359, true, (169797/500000)⟩, ⟨259, true, (355677/1000000)⟩, ⟨235, true, (85263/250000)⟩, ⟨17, true, (81789/250000)⟩, ⟨24, true, (40451/125000)⟩, ⟨249, true, (729101/1000000)⟩, ⟨124, true, (88169/125000)⟩, ⟨35, true, (362797/500000)⟩, ⟨367, true, (7859/62500)⟩, ⟨237, true, (38763/250000)⟩, ⟨167, true, (52751/500000)⟩, ⟨16, true, (64327/500000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 22, 23, 25, 26, 27, 29, 32, 33, 34, 35, 39, 40, 44, 45, 46, 49, 50, 51, 53, 55, 56, 57, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [42, 38, 79, 39, 86, 11, 37], ⟨236, true, (73219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 70, 27, 0, 34, 9, 21], ⟨469, true, (46871/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 71, 28, 1, 31, 30, 66], ⟨569, true, (169983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 21, 29, 13, 81, 75, 27], ⟨368, true, (25717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 27, 13, 81, 82, 76, 28], ⟨378, true, (96243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [54, 70, 24, 82, 38, 3], ⟨479, true, (5391/31250)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [55, 71, 25, 83, 35, 72, 3], ⟨579, true, (76909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [55, 5, 81, 17, 41, 29], ⟨126, true, (669/6250)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (669/6250)⟩, ⟨579, true, (76909/500000)⟩, ⟨479, true, (5391/31250)⟩, ⟨378, true, (96243/1000000)⟩, ⟨368, true, (25717/250000)⟩, ⟨569, true, (169983/1000000)⟩, ⟨469, true, (46871/200000)⟩, ⟨236, true, (73219/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [56, 6, 82, 18, 59, 16], ⟨369, false, (390581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 7, 83, 19, 59, 29], ⟨146, false, (467521/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 11, 84, 29, 95, 41, 90], ⟨16, true, (64353/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [57, 76, 47, 25, 97, 43, 95], ⟨27, true, (68913/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 6, 80, 26, 81, 30, 17], ⟨167, true, (105539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [54, 29, 49, 83, 85, 80, 40], ⟨478, true, (64011/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [57, 77, 17, 18, 44, 25, 92], ⟨237, true, (77669/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 78, 18, 19, 22, 84, 11], ⟨367, true, (629/5000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (629/5000)⟩, ⟨237, true, (77669/500000)⟩, ⟨478, true, (64011/500000)⟩, ⟨167, true, (105539/1000000)⟩, ⟨27, true, (68913/500000)⟩, ⟨16, true, (64353/500000)⟩, ⟨146, false, (467521/1000000)⟩, ⟨369, false, (390581/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 18, 19, 32, 51, 16, 41], ⟨37, true, (108257/500000)⟩⟩, ⟨.polynomial 42, [96, 1], ⟨35, true, (14513/20000)⟩⟩, ⟨.polynomial 43, [97, 20], ⟨58, true, (351459/500000)⟩⟩, ⟨.polynomial 44, [84, 6], ⟨124, true, (705389/1000000)⟩⟩, ⟨.polynomial 45, [85, 21], ⟨249, true, (729261/1000000)⟩⟩, ⟨.polynomial 46, [9, 103, 98], ⟨24, true, (161913/500000)⟩⟩, ⟨.polynomial 47, [5, 104, 36], ⟨34, true, (415857/1000000)⟩⟩, ⟨.polynomial 49, [106, 12, 41], ⟨14, true, (210181/500000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (210181/500000)⟩, ⟨34, true, (415857/1000000)⟩, ⟨24, true, (161913/500000)⟩, ⟨249, true, (729261/1000000)⟩, ⟨124, true, (705389/1000000)⟩, ⟨58, true, (351459/500000)⟩, ⟨35, true, (14513/20000)⟩, ⟨37, true, (108257/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [106, 41, 10], ⟨48, true, (190509/500000)⟩⟩, ⟨.polynomial 51, [14, 104, 12], ⟨17, true, (65449/200000)⟩⟩, ⟨.polynomial 52, [11, 101, 96], ⟨235, true, (170669/500000)⟩⟩, ⟨.polynomial 53, [26, 19, 96], ⟨123, true, (173239/500000)⟩⟩, ⟨.polynomial 54, [104, 102, 25], ⟨259, true, (355983/1000000)⟩⟩, ⟨.polynomial 73, [48, 103, 30], ⟨279, true, (15967/50000)⟩⟩, ⟨.polynomial 56, [44, 14, 95], ⟨346, true, (325143/1000000)⟩⟩, ⟨.polynomial 57, [101, 15, 47], ⟨356, true, (90107/250000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (90107/250000)⟩, ⟨346, true, (325143/1000000)⟩, ⟨279, true, (15967/50000)⟩, ⟨259, true, (355983/1000000)⟩, ⟨123, true, (173239/500000)⟩, ⟨235, true, (170669/500000)⟩, ⟨17, true, (65449/200000)⟩, ⟨48, true, (190509/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨356, true, (90107/250000)⟩, ⟨346, true, (325143/1000000)⟩, ⟨279, true, (15967/50000)⟩, ⟨259, true, (355983/1000000)⟩, ⟨123, true, (173239/500000)⟩, ⟨235, true, (170669/500000)⟩, ⟨17, true, (65449/200000)⟩, ⟨48, true, (190509/500000)⟩, ⟨14, true, (210181/500000)⟩, ⟨34, true, (415857/1000000)⟩, ⟨24, true, (161913/500000)⟩, ⟨249, true, (729261/1000000)⟩, ⟨124, true, (705389/1000000)⟩, ⟨58, true, (351459/500000)⟩, ⟨35, true, (14513/20000)⟩, ⟨37, true, (108257/500000)⟩, ⟨367, true, (629/5000)⟩, ⟨237, true, (77669/500000)⟩, ⟨478, true, (64011/500000)⟩, ⟨167, true, (105539/1000000)⟩, ⟨27, true, (68913/500000)⟩, ⟨16, true, (64353/500000)⟩, ⟨146, false, (467521/1000000)⟩, ⟨369, false, (390581/1000000)⟩, ⟨579, true, (76909/500000)⟩, ⟨378, true, (96243/1000000)⟩, ⟨469, true, (46871/200000)⟩, ⟨236, true, (73219/500000)⟩, ⟨679, true, (129411/1000000)⟩, ⟨678, true, (25767/250000)⟩, ⟨169, true, (12119/125000)⟩, ⟨246, true, (282929/1000000)⟩, ⟨57, true, (81907/250000)⟩, ⟨45, true, (391729/1000000)⟩, ⟨15, true, (156389/1000000)⟩, ⟨146, true, (3104/15625)⟩, ⟨149, true, (102369/1000000)⟩, ⟨358, true, (1553/15625)⟩, ⟨129, true, (12469/125000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 31, 33, 34, 37, 42, 44, 45, 47, 50, 52, 53, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [69, 67, 24], ⟨359, true, (169909/500000)⟩⟩, ⟨.polynomial 59, [65, 19, 30], ⟨468, true, (32409/100000)⟩⟩, ⟨.polynomial 3, [11, 82, 16, 84, 60], ⟨36, true, (160123/1000000)⟩⟩, ⟨.polynomial 4, [85, 16, 10, 83, 61], ⟨68, true, (9503/62500)⟩⟩, ⟨.polynomial 61, [14, 42, 88, 15, 53], ⟨29, true, (114231/1000000)⟩⟩, ⟨.polynomial 5, [17, 78, 36, 43, 52], ⟨126, true, (26761/250000)⟩⟩, ⟨.polynomial 6, [91, 43, 20, 83, 58], ⟨38, true, (101899/1000000)⟩⟩, ⟨.polynomial 7, [11, 78, 84, 79, 60], ⟨138, true, (123641/1000000)⟩⟩]
def state48 : List Endpoint := [⟨138, true, (123641/1000000)⟩, ⟨38, true, (101899/1000000)⟩, ⟨126, true, (26761/250000)⟩, ⟨29, true, (114231/1000000)⟩, ⟨68, true, (9503/62500)⟩, ⟨36, true, (160123/1000000)⟩, ⟨468, true, (32409/100000)⟩, ⟨359, true, (169909/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [20, 72, 84, 43, 56], ⟨147, true, (80937/500000)⟩⟩, ⟨.polynomial 63, [85, 35, 20, 73, 57], ⟨479, true, (172541/1000000)⟩⟩, ⟨.polynomial 64, [24, 73, 44, 9, 53], ⟨59, true, (137627/1000000)⟩⟩, ⟨.polynomial 8, [95, 47, 90, 23, 68], ⟨129, true, (24941/250000)⟩⟩, ⟨.polynomial 74, [84, 42, 80, 48, 34], ⟨139, true, (130471/1000000)⟩⟩, ⟨.polynomial 11, [6, 79, 26, 84, 69], ⟨358, true, (99401/1000000)⟩⟩, ⟨.polynomial 12, [25, 77, 2, 79, 60], ⟨149, true, (102391/1000000)⟩⟩, ⟨.polynomial 75, [43, 25, 17, 97, 88, 96, 70], ⟨267, true, (12137/125000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (12137/125000)⟩, ⟨149, true, (102391/1000000)⟩, ⟨358, true, (99401/1000000)⟩, ⟨139, true, (130471/1000000)⟩, ⟨129, true, (24941/250000)⟩, ⟨59, true, (137627/1000000)⟩, ⟨479, true, (172541/1000000)⟩, ⟨147, true, (80937/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 14, [78, 30, 41, 50, 8, 48, 70], ⟨137, true, (140383/1000000)⟩⟩, ⟨.polynomial 16, [89, 90, 85, 28, 18, 5, 67], ⟨146, true, (99363/500000)⟩⟩, ⟨.polynomial 66, [96, 4, 47, 32, 14, 87, 58], ⟨78, true, (32017/200000)⟩⟩, ⟨.polynomial 19, [52, 87, 99, 91, 101, 89, 78], ⟨456, true, (102867/500000)⟩⟩, ⟨.polynomial 20, [100, 3, 98, 90, 52, 88, 79], ⟨567, true, (28333/200000)⟩⟩, ⟨.polynomial 67, [84, 18, 100, 21, 10, 89, 44], ⟨15, true, (39179/250000)⟩⟩, ⟨.polynomial 68, [55, 47, 88, 37, 29, 91, 76], ⟨347, true, (53207/500000)⟩⟩, ⟨.polynomial 69, [33, 53, 31, 96, 107, 49, 72], ⟨69, true, (105287/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (105287/1000000)⟩, ⟨347, true, (53207/500000)⟩, ⟨15, true, (39179/250000)⟩, ⟨567, true, (28333/200000)⟩, ⟨456, true, (102867/500000)⟩, ⟨78, true, (32017/200000)⟩, ⟨146, true, (99363/500000)⟩, ⟨137, true, (140383/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 70, [39, 105, 1], ⟨34, true, (51991/125000)⟩⟩, ⟨.polynomial 30, [107, 105, 5], ⟨45, true, (195867/500000)⟩⟩, ⟨.polynomial 33, [106, 104, 5], ⟨57, true, (65533/200000)⟩⟩, ⟨.polynomial 34, [105, 3, 55], ⟨79, true, (163849/500000)⟩⟩, ⟨.polynomial 35, [55, 22, 96], ⟨123, true, (173241/500000)⟩⟩, ⟨.polynomial 71, [105, 13, 93], ⟨246, true, (35387/125000)⟩⟩, ⟨.polynomial 37, [24, 14, 49], ⟨127, true, (309679/1000000)⟩⟩, ⟨.polynomial 72, [8, 98, 21], ⟨349, true, (74391/200000)⟩⟩]
def state51 : List Endpoint := [⟨349, true, (74391/200000)⟩, ⟨127, true, (309679/1000000)⟩, ⟨246, true, (35387/125000)⟩, ⟨123, true, (173241/500000)⟩, ⟨79, true, (163849/500000)⟩, ⟨57, true, (65533/200000)⟩, ⟨45, true, (195867/500000)⟩, ⟨34, true, (51991/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [101, 48, 11], ⟨356, true, (72093/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [94, 109, 114, 53, 28, 80], ⟨279, false, (304937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 1, 114, 31, 113, 21, 97], ⟨169, true, (3879/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [95, 104, 8, 50, 13, 105], ⟨157, true, (6797/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [96, 105, 9, 51, 49, 22], ⟨578, true, (55871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 106, 10, 52, 116, 24, 100], ⟨179, true, (1672/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [97, 106, 59, 35, 19, 63, 100], ⟨678, true, (20617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [98, 107, 60, 36, 11, 106, 1], ⟨679, true, (12947/100000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (12947/100000)⟩, ⟨678, true, (20617/200000)⟩, ⟨179, true, (1672/15625)⟩, ⟨578, true, (55871/500000)⟩, ⟨157, true, (6797/31250)⟩, ⟨169, true, (3879/40000)⟩, ⟨279, false, (304937/500000)⟩, ⟨356, true, (72093/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨679, true, (12947/100000)⟩, ⟨678, true, (20617/200000)⟩, ⟨578, true, (55871/500000)⟩, ⟨157, true, (6797/31250)⟩, ⟨169, true, (3879/40000)⟩, ⟨279, false, (304937/500000)⟩, ⟨356, true, (72093/200000)⟩, ⟨349, true, (74391/200000)⟩, ⟨127, true, (309679/1000000)⟩, ⟨246, true, (35387/125000)⟩, ⟨123, true, (173241/500000)⟩, ⟨57, true, (65533/200000)⟩, ⟨45, true, (195867/500000)⟩, ⟨34, true, (51991/125000)⟩, ⟨347, true, (53207/500000)⟩, ⟨15, true, (39179/250000)⟩, ⟨567, true, (28333/200000)⟩, ⟨456, true, (102867/500000)⟩, ⟨78, true, (32017/200000)⟩, ⟨146, true, (99363/500000)⟩, ⟨267, true, (12137/125000)⟩, ⟨149, true, (102391/1000000)⟩, ⟨358, true, (99401/1000000)⟩, ⟨129, true, (24941/250000)⟩, ⟨147, true, (80937/500000)⟩, ⟨138, true, (123641/1000000)⟩, ⟨38, true, (101899/1000000)⟩, ⟨126, true, (26761/250000)⟩, ⟨468, true, (32409/100000)⟩, ⟨359, true, (169909/500000)⟩, ⟨259, true, (355983/1000000)⟩, ⟨235, true, (170669/500000)⟩, ⟨17, true, (65449/200000)⟩, ⟨24, true, (161913/500000)⟩, ⟨249, true, (729261/1000000)⟩, ⟨124, true, (705389/1000000)⟩, ⟨35, true, (14513/20000)⟩, ⟨367, true, (629/5000)⟩, ⟨237, true, (77669/500000)⟩, ⟨167, true, (105539/1000000)⟩, ⟨16, true, (64353/500000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 31, 32, 33, 34, 38, 39, 43, 45, 46, 50, 51, 52, 54, 56, 57, 59, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 17, 82, 84, 13, 36], ⟨36, true, (160133/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [44, 40, 81, 41, 88, 11, 39], ⟨236, true, (146581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 72, 29, 0, 36, 9, 23], ⟨469, true, (58611/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [56, 73, 30, 1, 33, 32, 68], ⟨569, true, (21261/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 23, 31, 13, 83, 77, 29], ⟨368, true, (6431/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 29, 13, 83, 84, 78, 30], ⟨378, true, (96251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [56, 72, 26, 84, 40, 3], ⟨479, true, (172557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [57, 73, 27, 85, 37, 74, 3], ⟨579, true, (153891/1000000)⟩⟩]
def state53 : List Endpoint := [⟨579, true, (153891/1000000)⟩, ⟨479, true, (172557/1000000)⟩, ⟨378, true, (96251/1000000)⟩, ⟨368, true, (6431/62500)⟩, ⟨569, true, (21261/125000)⟩, ⟨469, true, (58611/250000)⟩, ⟨236, true, (146581/1000000)⟩, ⟨36, true, (160133/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 5, 83, 17, 43, 31], ⟨126, true, (107067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [58, 6, 84, 18, 61, 16], ⟨369, false, (195211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 7, 85, 19, 61, 31], ⟨146, false, (7302/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [16, 11, 86, 31, 97, 43, 92], ⟨16, true, (1609/12500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [59, 78, 49, 26, 99, 45, 97], ⟨27, true, (4309/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 6, 82, 27, 83, 32, 17], ⟨167, true, (2111/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 30, 51, 85, 87, 82, 42], ⟨478, true, (128043/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [59, 79, 17, 18, 46, 25, 94], ⟨237, true, (155439/1000000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (155439/1000000)⟩, ⟨478, true, (128043/1000000)⟩, ⟨167, true, (2111/20000)⟩, ⟨27, true, (4309/31250)⟩, ⟨16, true, (1609/12500)⟩, ⟨146, false, (7302/15625)⟩, ⟨369, false, (195211/500000)⟩, ⟨126, true, (107067/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 80, 18, 19, 22, 86, 11], ⟨367, true, (62909/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [58, 18, 19, 33, 53, 16, 43], ⟨37, true, (54139/250000)⟩⟩, ⟨.polynomial 42, [98, 1], ⟨35, true, (181417/250000)⟩⟩, ⟨.polynomial 43, [99, 20], ⟨58, true, (140587/200000)⟩⟩, ⟨.polynomial 44, [86, 6], ⟨124, true, (3527/5000)⟩⟩, ⟨.polynomial 45, [87, 21], ⟨249, true, (18233/25000)⟩⟩, ⟨.polynomial 46, [9, 105, 100], ⟨24, true, (20243/62500)⟩⟩, ⟨.polynomial 47, [5, 106, 37], ⟨34, true, (41597/100000)⟩⟩]
def state55 : List Endpoint := [⟨34, true, (41597/100000)⟩, ⟨24, true, (20243/62500)⟩, ⟨249, true, (18233/25000)⟩, ⟨124, true, (3527/5000)⟩, ⟨58, true, (140587/200000)⟩, ⟨35, true, (181417/250000)⟩, ⟨37, true, (54139/250000)⟩, ⟨367, true, (62909/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 49, [108, 12, 43], ⟨14, true, (210223/500000)⟩⟩, ⟨.polynomial 50, [108, 43, 10], ⟨48, true, (47641/125000)⟩⟩, ⟨.polynomial 51, [14, 106, 12], ⟨17, true, (32727/100000)⟩⟩, ⟨.polynomial 52, [11, 103, 98], ⟨235, true, (341439/1000000)⟩⟩, ⟨.polynomial 53, [26, 19, 98], ⟨123, true, (43331/125000)⟩⟩, ⟨.polynomial 54, [106, 104, 25], ⟨259, true, (44511/125000)⟩⟩, ⟨.polynomial 73, [50, 105, 30], ⟨279, true, (159783/500000)⟩⟩, ⟨.polynomial 56, [45, 14, 97], ⟨346, true, (20327/62500)⟩⟩]
def state56 : List Endpoint := [⟨346, true, (20327/62500)⟩, ⟨279, true, (159783/500000)⟩, ⟨259, true, (44511/125000)⟩, ⟨123, true, (43331/125000)⟩, ⟨235, true, (341439/1000000)⟩, ⟨17, true, (32727/100000)⟩, ⟨48, true, (47641/125000)⟩, ⟨14, true, (210223/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨346, true, (20327/62500)⟩, ⟨279, true, (159783/500000)⟩, ⟨259, true, (44511/125000)⟩, ⟨123, true, (43331/125000)⟩, ⟨235, true, (341439/1000000)⟩, ⟨17, true, (32727/100000)⟩, ⟨48, true, (47641/125000)⟩, ⟨14, true, (210223/500000)⟩, ⟨34, true, (41597/100000)⟩, ⟨24, true, (20243/62500)⟩, ⟨249, true, (18233/25000)⟩, ⟨124, true, (3527/5000)⟩, ⟨58, true, (140587/200000)⟩, ⟨35, true, (181417/250000)⟩, ⟨37, true, (54139/250000)⟩, ⟨367, true, (62909/500000)⟩, ⟨237, true, (155439/1000000)⟩, ⟨478, true, (128043/1000000)⟩, ⟨167, true, (2111/20000)⟩, ⟨27, true, (4309/31250)⟩, ⟨16, true, (1609/12500)⟩, ⟨146, false, (7302/15625)⟩, ⟨369, false, (195211/500000)⟩, ⟨579, true, (153891/1000000)⟩, ⟨378, true, (96251/1000000)⟩, ⟨469, true, (58611/250000)⟩, ⟨236, true, (146581/1000000)⟩, ⟨679, true, (12947/100000)⟩, ⟨678, true, (20617/200000)⟩, ⟨169, true, (3879/40000)⟩, ⟨246, true, (35387/125000)⟩, ⟨57, true, (65533/200000)⟩, ⟨45, true, (195867/500000)⟩, ⟨15, true, (39179/250000)⟩, ⟨567, true, (28333/200000)⟩, ⟨146, true, (99363/500000)⟩, ⟨149, true, (102391/1000000)⟩, ⟨358, true, (99401/1000000)⟩, ⟨129, true, (24941/250000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 32, 33, 36, 41, 43, 44, 47, 48, 51, 53, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [69, 15, 34], ⟨356, true, (360483/1000000)⟩⟩, ⟨.polynomial 58, [70, 68, 24], ⟨359, true, (339891/1000000)⟩⟩, ⟨.polynomial 59, [66, 19, 30], ⟨468, true, (10129/31250)⟩⟩, ⟨.polynomial 3, [11, 82, 16, 84, 61], ⟨36, true, (80071/500000)⟩⟩, ⟨.polynomial 4, [85, 16, 10, 83, 62], ⟨68, true, (30413/200000)⟩⟩, ⟨.polynomial 61, [14, 43, 88, 15, 54], ⟨29, true, (114249/1000000)⟩⟩, ⟨.polynomial 5, [17, 79, 36, 44, 53], ⟨126, true, (26767/250000)⟩⟩, ⟨.polynomial 6, [91, 44, 20, 83, 59], ⟨38, true, (50951/500000)⟩⟩]
def state57 : List Endpoint := [⟨38, true, (50951/500000)⟩, ⟨126, true, (26767/250000)⟩, ⟨29, true, (114249/1000000)⟩, ⟨68, true, (30413/200000)⟩, ⟨36, true, (80071/500000)⟩, ⟨468, true, (10129/31250)⟩, ⟨359, true, (339891/1000000)⟩, ⟨356, true, (360483/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 7, [11, 79, 84, 80, 61], ⟨138, true, (24733/200000)⟩⟩, ⟨.polynomial 62, [20, 73, 84, 44, 57], ⟨147, true, (161889/1000000)⟩⟩, ⟨.polynomial 63, [85, 35, 20, 74, 58], ⟨479, true, (172567/1000000)⟩⟩, ⟨.polynomial 64, [24, 74, 44, 9, 54], ⟨59, true, (17221/125000)⟩⟩, ⟨.polynomial 8, [95, 48, 90, 23, 69], ⟨129, true, (12471/125000)⟩⟩, ⟨.polynomial 74, [85, 42, 81, 49, 34], ⟨139, true, (26111/200000)⟩⟩, ⟨.polynomial 11, [6, 80, 26, 85, 70], ⟨358, true, (99403/1000000)⟩⟩, ⟨.polynomial 12, [25, 78, 2, 80, 61], ⟨149, true, (51199/500000)⟩⟩]
def state58 : List Endpoint := [⟨149, true, (51199/500000)⟩, ⟨358, true, (99403/1000000)⟩, ⟨139, true, (26111/200000)⟩, ⟨129, true, (12471/125000)⟩, ⟨59, true, (17221/125000)⟩, ⟨479, true, (172567/1000000)⟩, ⟨147, true, (161889/1000000)⟩, ⟨138, true, (24733/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 75, [43, 25, 17, 97, 89, 96, 71], ⟨267, true, (48577/500000)⟩⟩, ⟨.polynomial 14, [79, 30, 41, 50, 8, 48, 71], ⟨137, true, (35109/250000)⟩⟩, ⟨.polynomial 16, [90, 91, 86, 28, 18, 5, 68], ⟨146, true, (99373/500000)⟩⟩, ⟨.polynomial 66, [96, 4, 47, 32, 14, 88, 59], ⟨78, true, (160111/1000000)⟩⟩, ⟨.polynomial 19, [52, 88, 99, 92, 101, 90, 79], ⟨456, true, (41147/200000)⟩⟩, ⟨.polynomial 20, [100, 3, 98, 91, 52, 89, 80], ⟨567, true, (141677/1000000)⟩⟩, ⟨.polynomial 67, [85, 18, 100, 21, 10, 90, 44], ⟨15, true, (156831/1000000)⟩⟩, ⟨.polynomial 68, [55, 47, 89, 37, 29, 92, 77], ⟨347, true, (53217/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (53217/500000)⟩, ⟨15, true, (156831/1000000)⟩, ⟨567, true, (141677/1000000)⟩, ⟨456, true, (41147/200000)⟩, ⟨78, true, (160111/1000000)⟩, ⟨146, true, (99373/500000)⟩, ⟨137, true, (35109/250000)⟩, ⟨267, true, (48577/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [33, 53, 31, 97, 107, 49, 73], ⟨69, true, (105321/1000000)⟩⟩, ⟨.polynomial 70, [39, 105, 1], ⟨34, true, (41599/100000)⟩⟩, ⟨.polynomial 30, [107, 105, 5], ⟨45, true, (78347/200000)⟩⟩, ⟨.polynomial 33, [106, 104, 5], ⟨57, true, (327677/1000000)⟩⟩, ⟨.polynomial 34, [105, 3, 55], ⟨79, true, (327791/1000000)⟩⟩, ⟨.polynomial 35, [55, 22, 97], ⟨123, true, (346649/1000000)⟩⟩, ⟨.polynomial 71, [105, 13, 94], ⟨246, true, (141577/500000)⟩⟩, ⟨.polynomial 37, [24, 14, 49], ⟨127, true, (77443/250000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (77443/250000)⟩, ⟨246, true, (141577/500000)⟩, ⟨123, true, (346649/1000000)⟩, ⟨79, true, (327791/1000000)⟩, ⟨57, true, (327677/1000000)⟩, ⟨45, true, (78347/200000)⟩, ⟨34, true, (41599/100000)⟩, ⟨69, true, (105321/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [8, 99, 21], ⟨349, true, (372001/1000000)⟩⟩, ⟨.polynomial 38, [102, 48, 11], ⟨356, true, (72099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [95, 109, 114, 53, 28, 81], ⟨279, false, (38117/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 1, 114, 31, 113, 21, 98], ⟨169, true, (12123/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [96, 105, 8, 50, 13, 106], ⟨157, true, (217523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [97, 106, 9, 51, 49, 22], ⟨578, true, (55873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [98, 107, 10, 52, 116, 24, 101], ⟨179, true, (107039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [98, 107, 59, 35, 19, 63, 101], ⟨678, true, (10309/100000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (10309/100000)⟩, ⟨179, true, (107039/1000000)⟩, ⟨578, true, (55873/500000)⟩, ⟨157, true, (217523/1000000)⟩, ⟨169, true, (12123/125000)⟩, ⟨279, false, (38117/62500)⟩, ⟨356, true, (72099/200000)⟩, ⟨349, true, (372001/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨678, true, (10309/100000)⟩, ⟨179, true, (107039/1000000)⟩, ⟨578, true, (55873/500000)⟩, ⟨157, true, (217523/1000000)⟩, ⟨169, true, (12123/125000)⟩, ⟨279, false, (38117/62500)⟩, ⟨356, true, (72099/200000)⟩, ⟨349, true, (372001/1000000)⟩, ⟨127, true, (77443/250000)⟩, ⟨246, true, (141577/500000)⟩, ⟨123, true, (346649/1000000)⟩, ⟨79, true, (327791/1000000)⟩, ⟨57, true, (327677/1000000)⟩, ⟨45, true, (78347/200000)⟩, ⟨34, true, (41599/100000)⟩, ⟨347, true, (53217/500000)⟩, ⟨15, true, (156831/1000000)⟩, ⟨567, true, (141677/1000000)⟩, ⟨456, true, (41147/200000)⟩, ⟨78, true, (160111/1000000)⟩, ⟨146, true, (99373/500000)⟩, ⟨267, true, (48577/500000)⟩, ⟨149, true, (51199/500000)⟩, ⟨358, true, (99403/1000000)⟩, ⟨129, true, (12471/125000)⟩, ⟨147, true, (161889/1000000)⟩, ⟨138, true, (24733/200000)⟩, ⟨38, true, (50951/500000)⟩, ⟨126, true, (26767/250000)⟩, ⟨36, true, (80071/500000)⟩, ⟨468, true, (10129/31250)⟩, ⟨359, true, (339891/1000000)⟩, ⟨259, true, (44511/125000)⟩, ⟨235, true, (341439/1000000)⟩, ⟨17, true, (32727/100000)⟩, ⟨24, true, (20243/62500)⟩, ⟨249, true, (18233/25000)⟩, ⟨124, true, (3527/5000)⟩, ⟨35, true, (181417/250000)⟩, ⟨367, true, (62909/500000)⟩, ⟨237, true, (155439/1000000)⟩, ⟨167, true, (2111/20000)⟩, ⟨16, true, (1609/12500)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 30, 31, 32, 33, 36, 37, 38, 42, 44, 45, 49, 50, 51, 53, 55, 56, 58, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 72, 42, 29, 11, 71, 1], ⟨679, true, (129491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 19, 84, 86, 15, 39], ⟨36, true, (10009/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [47, 43, 83, 44, 90, 12, 42], ⟨236, true, (146631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [58, 75, 31, 0, 39, 10, 25], ⟨469, true, (9379/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 76, 32, 1, 36, 35, 71], ⟨569, true, (42531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 25, 33, 14, 85, 80, 31], ⟨368, true, (51453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 31, 14, 85, 86, 81, 32], ⟨378, true, (96253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [59, 75, 28, 86, 44, 27], ⟨147, true, (161893/1000000)⟩⟩]
def state62 : List Endpoint := [⟨147, true, (161893/1000000)⟩, ⟨378, true, (96253/1000000)⟩, ⟨368, true, (51453/500000)⟩, ⟨569, true, (42531/250000)⟩, ⟨469, true, (9379/40000)⟩, ⟨236, true, (146631/1000000)⟩, ⟨36, true, (10009/62500)⟩, ⟨679, true, (129491/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [60, 76, 29, 87, 44, 4], ⟨479, true, (172573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [61, 77, 30, 88, 41, 78, 4], ⟨579, true, (153917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 6, 87, 19, 47, 34], ⟨126, true, (26769/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [62, 7, 88, 20, 65, 18], ⟨369, false, (390367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 8, 89, 21, 65, 34], ⟨146, false, (467261/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [18, 12, 90, 34, 100, 47, 95], ⟨16, true, (32181/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [63, 82, 53, 29, 102, 49, 100], ⟨27, true, (137907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 6, 86, 30, 87, 35, 19], ⟨167, true, (52777/500000)⟩⟩]
def state63 : List Endpoint := [⟨167, true, (52777/500000)⟩, ⟨27, true, (137907/1000000)⟩, ⟨16, true, (32181/250000)⟩, ⟨146, false, (467261/1000000)⟩, ⟨369, false, (390367/1000000)⟩, ⟨126, true, (26769/250000)⟩, ⟨579, true, (153917/1000000)⟩, ⟨479, true, (172573/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [60, 33, 55, 89, 91, 86, 46], ⟨478, true, (128049/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [63, 83, 19, 20, 50, 27, 97], ⟨237, true, (6219/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 84, 20, 21, 24, 90, 12], ⟨367, true, (5033/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [62, 19, 21, 36, 57, 17, 46], ⟨37, true, (27071/125000)⟩⟩, ⟨.polynomial 42, [101, 1], ⟨35, true, (29027/40000)⟩⟩, ⟨.polynomial 43, [102, 21], ⟨58, true, (35147/50000)⟩⟩, ⟨.polynomial 44, [90, 6], ⟨124, true, (176351/250000)⟩⟩, ⟨.polynomial 45, [91, 22], ⟨249, true, (729341/1000000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (729341/1000000)⟩, ⟨124, true, (176351/250000)⟩, ⟨58, true, (35147/50000)⟩, ⟨35, true, (29027/40000)⟩, ⟨37, true, (27071/125000)⟩, ⟨367, true, (5033/40000)⟩, ⟨237, true, (6219/40000)⟩, ⟨478, true, (128049/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨249, true, (729341/1000000)⟩, ⟨124, true, (176351/250000)⟩, ⟨58, true, (35147/50000)⟩, ⟨35, true, (29027/40000)⟩, ⟨37, true, (27071/125000)⟩, ⟨367, true, (5033/40000)⟩, ⟨237, true, (6219/40000)⟩, ⟨478, true, (128049/1000000)⟩, ⟨167, true, (52777/500000)⟩, ⟨27, true, (137907/1000000)⟩, ⟨16, true, (32181/250000)⟩, ⟨146, false, (467261/1000000)⟩, ⟨369, false, (390367/1000000)⟩, ⟨126, true, (26769/250000)⟩, ⟨579, true, (153917/1000000)⟩, ⟨147, true, (161893/1000000)⟩, ⟨378, true, (96253/1000000)⟩, ⟨469, true, (9379/40000)⟩, ⟨236, true, (146631/1000000)⟩, ⟨679, true, (129491/1000000)⟩, ⟨678, true, (10309/100000)⟩, ⟨169, true, (12123/125000)⟩, ⟨57, true, (327677/1000000)⟩, ⟨45, true, (78347/200000)⟩, ⟨347, true, (53217/500000)⟩, ⟨15, true, (156831/1000000)⟩, ⟨567, true, (141677/1000000)⟩, ⟨456, true, (41147/200000)⟩, ⟨78, true, (160111/1000000)⟩, ⟨146, true, (99373/500000)⟩, ⟨267, true, (48577/500000)⟩, ⟨149, true, (51199/500000)⟩, ⟨358, true, (99403/1000000)⟩, ⟨129, true, (12471/125000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 24, 28, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [9, 75, 70], ⟨24, true, (323907/1000000)⟩⟩, ⟨.polynomial 47, [5, 76, 25], ⟨34, true, (208001/500000)⟩⟩, ⟨.polynomial 49, [78, 12, 31], ⟨14, true, (42047/100000)⟩⟩, ⟨.polynomial 50, [78, 31, 10], ⟨48, true, (9529/25000)⟩⟩, ⟨.polynomial 51, [14, 76, 12], ⟨17, true, (163639/500000)⟩⟩, ⟨.polynomial 52, [11, 74, 69], ⟨235, true, (13659/40000)⟩⟩, ⟨.polynomial 53, [24, 19, 69], ⟨123, true, (346707/1000000)⟩⟩, ⟨.polynomial 73, [37, 75, 26], ⟨279, true, (63929/200000)⟩⟩]
def state65 : List Endpoint := [⟨279, true, (63929/200000)⟩, ⟨123, true, (346707/1000000)⟩, ⟨235, true, (13659/40000)⟩, ⟨17, true, (163639/500000)⟩, ⟨48, true, (9529/25000)⟩, ⟨14, true, (42047/100000)⟩, ⟨34, true, (208001/500000)⟩, ⟨24, true, (323907/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [32, 13, 67], ⟨346, true, (325259/1000000)⟩⟩, ⟨.polynomial 57, [73, 14, 35], ⟨356, true, (180251/500000)⟩⟩, ⟨.polynomial 58, [74, 72, 24], ⟨359, true, (339917/1000000)⟩⟩, ⟨.polynomial 59, [70, 18, 31], ⟨468, true, (324139/1000000)⟩⟩, ⟨.polynomial 3, [10, 86, 15, 88, 65], ⟨36, true, (160147/1000000)⟩⟩, ⟨.polynomial 4, [89, 15, 9, 87, 66], ⟨68, true, (152071/1000000)⟩⟩, ⟨.polynomial 61, [13, 47, 92, 14, 58], ⟨29, true, (22851/200000)⟩⟩, ⟨.polynomial 6, [94, 47, 18, 86, 62], ⟨38, true, (101903/1000000)⟩⟩]
def state66 : List Endpoint := [⟨38, true, (101903/1000000)⟩, ⟨29, true, (22851/200000)⟩, ⟨68, true, (152071/1000000)⟩, ⟨36, true, (160147/1000000)⟩, ⟨468, true, (324139/1000000)⟩, ⟨359, true, (339917/1000000)⟩, ⟨356, true, (180251/500000)⟩, ⟨346, true, (325259/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 7, [9, 82, 87, 83, 64], ⟨138, true, (123673/1000000)⟩⟩, ⟨.polynomial 63, [87, 34, 17, 76, 60], ⟨479, true, (172577/1000000)⟩⟩, ⟨.polynomial 64, [21, 76, 43, 7, 56], ⟨59, true, (68909/500000)⟩⟩, ⟨.polynomial 8, [97, 50, 92, 20, 71], ⟨129, true, (99769/1000000)⟩⟩, ⟨.polynomial 74, [87, 41, 83, 51, 31], ⟨139, true, (65293/500000)⟩⟩, ⟨.polynomial 11, [5, 82, 23, 87, 72], ⟨358, true, (24851/250000)⟩⟩, ⟨.polynomial 12, [22, 80, 2, 82, 63], ⟨149, true, (102401/1000000)⟩⟩, ⟨.polynomial 75, [42, 22, 15, 99, 91, 98, 73], ⟨267, true, (48587/500000)⟩⟩]
def state67 : List Endpoint := [⟨267, true, (48587/500000)⟩, ⟨149, true, (102401/1000000)⟩, ⟨358, true, (24851/250000)⟩, ⟨139, true, (65293/500000)⟩, ⟨129, true, (99769/1000000)⟩, ⟨59, true, (68909/500000)⟩, ⟨479, true, (172577/1000000)⟩, ⟨138, true, (123673/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 14, [81, 27, 40, 49, 7, 46, 73], ⟨137, true, (28091/200000)⟩⟩, ⟨.polynomial 16, [92, 93, 88, 25, 16, 5, 70], ⟨146, true, (198753/1000000)⟩⟩, ⟨.polynomial 66, [98, 4, 46, 29, 12, 90, 61], ⟨78, true, (4003/25000)⟩⟩, ⟨.polynomial 20, [101, 2, 99, 92, 49, 90, 81], ⟨567, true, (70841/500000)⟩⟩, ⟨.polynomial 67, [86, 15, 101, 18, 9, 91, 40], ⟨15, true, (156871/1000000)⟩⟩, ⟨.polynomial 68, [52, 45, 90, 33, 25, 93, 78], ⟨347, true, (2661/25000)⟩⟩, ⟨.polynomial 69, [29, 51, 27, 98, 108, 47, 74], ⟨69, true, (26333/250000)⟩⟩, ⟨.polynomial 70, [35, 106, 1], ⟨34, true, (52001/125000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (52001/125000)⟩, ⟨69, true, (26333/250000)⟩, ⟨347, true, (2661/25000)⟩, ⟨15, true, (156871/1000000)⟩, ⟨567, true, (70841/500000)⟩, ⟨78, true, (4003/25000)⟩, ⟨146, true, (198753/1000000)⟩, ⟨137, true, (28091/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨34, true, (52001/125000)⟩, ⟨69, true, (26333/250000)⟩, ⟨347, true, (2661/25000)⟩, ⟨15, true, (156871/1000000)⟩, ⟨567, true, (70841/500000)⟩, ⟨78, true, (4003/25000)⟩, ⟨146, true, (198753/1000000)⟩, ⟨267, true, (48587/500000)⟩, ⟨149, true, (102401/1000000)⟩, ⟨358, true, (24851/250000)⟩, ⟨139, true, (65293/500000)⟩, ⟨129, true, (99769/1000000)⟩, ⟨479, true, (172577/1000000)⟩, ⟨138, true, (123673/1000000)⟩, ⟨38, true, (101903/1000000)⟩, ⟨29, true, (22851/200000)⟩, ⟨36, true, (160147/1000000)⟩, ⟨468, true, (324139/1000000)⟩, ⟨123, true, (346707/1000000)⟩, ⟨235, true, (13659/40000)⟩, ⟨17, true, (163639/500000)⟩, ⟨24, true, (323907/1000000)⟩, ⟨249, true, (729341/1000000)⟩, ⟨124, true, (176351/250000)⟩, ⟨58, true, (35147/50000)⟩, ⟨35, true, (29027/40000)⟩, ⟨37, true, (27071/125000)⟩, ⟨367, true, (5033/40000)⟩, ⟨237, true, (6219/40000)⟩, ⟨478, true, (128049/1000000)⟩, ⟨167, true, (52777/500000)⟩, ⟨27, true, (137907/1000000)⟩, ⟨16, true, (32181/250000)⟩, ⟨126, true, (26769/250000)⟩, ⟨147, true, (161893/1000000)⟩, ⟨378, true, (96253/1000000)⟩, ⟨679, true, (129491/1000000)⟩, ⟨45, true, (78347/200000)⟩, ⟨456, true, (41147/200000)⟩, ⟨568, false, (12351/20000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨158, false, (25941022093/31500500000)⟩, ⟨349, false, (12870093351/15750250000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (32695562019769/50200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 48, 51, 55, 59, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 32, [75, 5, 29], ⟨48, true, (381169/1000000)⟩⟩, ⟨.polynomial 33, [75, 73, 5], ⟨57, true, (163841/500000)⟩⟩, ⟨.polynomial 34, [74, 3, 38], ⟨79, true, (327823/1000000)⟩⟩, ⟨.polynomial 71, [73, 10, 63], ⟨246, true, (141587/500000)⟩⟩, ⟨.polynomial 37, [37, 11, 34], ⟨127, true, (77451/250000)⟩⟩, ⟨.polynomial 72, [7, 68, 17], ⟨349, true, (372017/1000000)⟩⟩, ⟨.polynomial 38, [71, 33, 10], ⟨356, true, (360507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [64, 77, 82, 38, 22, 53], ⟨279, false, (609871/1000000)⟩⟩]
def state69 : List Endpoint := [⟨279, false, (609871/1000000)⟩, ⟨356, true, (360507/1000000)⟩, ⟨349, true, (372017/1000000)⟩, ⟨127, true, (77451/250000)⟩, ⟨246, true, (141587/500000)⟩, ⟨79, true, (327823/1000000)⟩, ⟨57, true, (163841/500000)⟩, ⟨48, true, (381169/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 1, 82, 24, 81, 18, 67], ⟨169, true, (24247/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 74, 7, 35, 12, 75], ⟨157, true, (217531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 75, 8, 36, 34, 19], ⟨578, true, (111747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 76, 9, 37, 84, 21, 70], ⟨179, true, (107051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 76, 44, 28, 17, 47, 70], ⟨678, true, (25773/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 77, 45, 29, 10, 76, 1], ⟨679, true, (64749/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 52, 88, 90, 14, 39], ⟨36, true, (40037/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [69, 53, 89, 91, 14, 39], ⟨68, true, (19009/125000)⟩⟩]
def state70 : List Endpoint := [⟨68, true, (19009/125000)⟩, ⟨36, true, (40037/250000)⟩, ⟨679, true, (64749/500000)⟩, ⟨678, true, (25773/250000)⟩, ⟨179, true, (107051/1000000)⟩, ⟨578, true, (111747/1000000)⟩, ⟨157, true, (217531/1000000)⟩, ⟨169, true, (24247/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [57, 46, 88, 48, 95, 34, 44], ⟨236, true, (146649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 81, 50, 0, 39, 11, 25], ⟨469, true, (117243/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 24, 51, 14, 89, 85, 31], ⟨368, true, (102909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 53, 14, 89, 90, 86, 32], ⟨378, true, (48127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [67, 80, 27, 90, 42, 2], ⟨479, true, (172579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [67, 3, 90, 17, 44, 32], ⟨126, true, (107079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [68, 4, 91, 18, 70, 30], ⟨146, false, (467237/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [15, 9, 92, 30, 101, 43, 96], ⟨16, true, (5149/40000)⟩⟩]
def state71 : List Endpoint := [⟨16, true, (5149/40000)⟩, ⟨146, false, (467237/1000000)⟩, ⟨126, true, (107079/1000000)⟩, ⟨479, true, (172579/1000000)⟩, ⟨378, true, (48127/500000)⟩, ⟨368, true, (102909/1000000)⟩, ⟨469, true, (117243/500000)⟩, ⟨236, true, (146649/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [68, 84, 51, 26, 103, 45, 101], ⟨27, true, (137913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 4, 88, 27, 89, 31, 16], ⟨167, true, (21111/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 30, 53, 91, 93, 88, 43], ⟨478, true, (128051/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [69, 85, 16, 17, 46, 45, 98], ⟨237, true, (155487/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [70, 86, 17, 18, 21, 92, 9], ⟨367, true, (125827/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [68, 16, 18, 33, 54, 14, 43], ⟨37, true, (216573/1000000)⟩⟩, ⟨.polynomial 42, [102, 1], ⟨35, true, (725677/1000000)⟩⟩, ⟨.polynomial 43, [103, 18], ⟨58, true, (351471/500000)⟩⟩]
def state72 : List Endpoint := [⟨58, true, (351471/500000)⟩, ⟨35, true, (725677/1000000)⟩, ⟨37, true, (216573/1000000)⟩, ⟨367, true, (125827/1000000)⟩, ⟨237, true, (155487/1000000)⟩, ⟨478, true, (128051/1000000)⟩, ⟨167, true, (21111/200000)⟩, ⟨27, true, (137913/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨58, true, (351471/500000)⟩, ⟨35, true, (725677/1000000)⟩, ⟨37, true, (216573/1000000)⟩, ⟨237, true, (155487/1000000)⟩, ⟨478, true, (128051/1000000)⟩, ⟨167, true, (21111/200000)⟩, ⟨27, true, (137913/1000000)⟩, ⟨16, true, (5149/40000)⟩, ⟨146, false, (467237/1000000)⟩, ⟨126, true, (107079/1000000)⟩, ⟨378, true, (48127/500000)⟩, ⟨469, true, (117243/500000)⟩, ⟨236, true, (146649/1000000)⟩, ⟨68, true, (19009/125000)⟩, ⟨679, true, (64749/500000)⟩, ⟨678, true, (25773/250000)⟩, ⟨169, true, (24247/250000)⟩, ⟨57, true, (163841/500000)⟩, ⟨347, true, (2661/25000)⟩, ⟨15, true, (156871/1000000)⟩, ⟨78, true, (4003/25000)⟩, ⟨146, true, (198753/1000000)⟩, ⟨267, true, (48587/500000)⟩, ⟨149, true, (102401/1000000)⟩, ⟨358, true, (24851/250000)⟩, ⟨45, true, (78347/200000)⟩, ⟨456, true, (41147/200000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (5214673306007/10040000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6509149029/7875125000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33717939/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66635737/125500000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 19, 23, 30, 34, 35, 37, 38, 39, 40, 41, 69, 70, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 44, [43, 5], ⟨124, true, (141081/200000)⟩⟩, ⟨.polynomial 45, [44, 15], ⟨249, true, (182337/250000)⟩⟩, ⟨.polynomial 46, [8, 60, 55], ⟨24, true, (323913/1000000)⟩⟩, ⟨.polynomial 47, [5, 61, 21], ⟨34, true, (416013/1000000)⟩⟩, ⟨.polynomial 49, [63, 11, 25], ⟨14, true, (210239/500000)⟩⟩, ⟨.polynomial 50, [63, 25, 9], ⟨48, true, (381171/1000000)⟩⟩, ⟨.polynomial 53, [18, 15, 53], ⟨123, true, (43341/125000)⟩⟩, ⟨.polynomial 73, [29, 59, 21], ⟨279, true, (39959/125000)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (39959/125000)⟩, ⟨123, true, (43341/125000)⟩, ⟨48, true, (381171/1000000)⟩, ⟨14, true, (210239/500000)⟩, ⟨34, true, (416013/1000000)⟩, ⟨24, true, (323913/1000000)⟩, ⟨249, true, (182337/250000)⟩, ⟨124, true, (141081/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 59, [51, 12, 23], ⟨468, true, (324143/1000000)⟩⟩, ⟨.polynomial 3, [5, 66, 10, 68, 47], ⟨36, true, (160149/1000000)⟩⟩, ⟨.polynomial 7, [3, 60, 64, 61, 44], ⟨138, true, (30919/250000)⟩⟩, ⟨.polynomial 63, [64, 22, 9, 54, 42], ⟨479, true, (8629/50000)⟩⟩, ⟨.polynomial 8, [72, 35, 68, 11, 49], ⟨129, true, (9977/100000)⟩⟩, ⟨.polynomial 74, [64, 29, 60, 36, 21], ⟨139, true, (65299/500000)⟩⟩, ⟨.polynomial 12, [12, 56, 1, 58, 43], ⟨149, true, (51201/500000)⟩⟩, ⟨.polynomial 75, [29, 12, 7, 74, 67, 73, 51], ⟨267, true, (97181/1000000)⟩⟩]
def state74 : List Endpoint := [⟨267, true, (97181/1000000)⟩, ⟨149, true, (51201/500000)⟩, ⟨139, true, (65299/500000)⟩, ⟨129, true, (9977/100000)⟩, ⟨479, true, (8629/50000)⟩, ⟨138, true, (30919/250000)⟩, ⟨36, true, (160149/1000000)⟩, ⟨468, true, (324143/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 14, [57, 17, 26, 35, 5, 33, 51], ⟨137, true, (140461/1000000)⟩⟩, ⟨.polynomial 66, [72, 41, 32, 18, 30, 65, 44], ⟨78, true, (80061/500000)⟩⟩, ⟨.polynomial 20, [75, 1, 73, 67, 35, 65, 57], ⟨567, true, (141683/1000000)⟩⟩, ⟨.polynomial 68, [44, 29, 64, 21, 13, 67, 54], ⟨347, true, (53221/500000)⟩⟩, ⟨.polynomial 69, [17, 36, 15, 72, 80, 31, 52], ⟨69, true, (105337/1000000)⟩⟩, ⟨.polynomial 29, [11, 28, 68], ⟨13, true, (190937/500000)⟩⟩, ⟨.polynomial 32, [80, 4, 26], ⟨48, true, (381173/1000000)⟩⟩, ⟨.polynomial 33, [80, 78, 4], ⟨57, true, (327683/1000000)⟩⟩]
def state75 : List Endpoint := [⟨57, true, (327683/1000000)⟩, ⟨48, true, (381173/1000000)⟩, ⟨13, true, (190937/500000)⟩, ⟨69, true, (105337/1000000)⟩, ⟨347, true, (53221/500000)⟩, ⟨567, true, (141683/1000000)⟩, ⟨78, true, (80061/500000)⟩, ⟨137, true, (140461/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨57, true, (327683/1000000)⟩, ⟨48, true, (381173/1000000)⟩, ⟨13, true, (190937/500000)⟩, ⟨69, true, (105337/1000000)⟩, ⟨347, true, (53221/500000)⟩, ⟨267, true, (97181/1000000)⟩, ⟨149, true, (51201/500000)⟩, ⟨139, true, (65299/500000)⟩, ⟨129, true, (9977/100000)⟩, ⟨479, true, (8629/50000)⟩, ⟨36, true, (160149/1000000)⟩, ⟨468, true, (324143/1000000)⟩, ⟨123, true, (43341/125000)⟩, ⟨249, true, (182337/250000)⟩, ⟨124, true, (141081/200000)⟩, ⟨58, true, (351471/500000)⟩, ⟨35, true, (725677/1000000)⟩, ⟨37, true, (216573/1000000)⟩, ⟨237, true, (155487/1000000)⟩, ⟨167, true, (21111/200000)⟩, ⟨16, true, (5149/40000)⟩, ⟨126, true, (107079/1000000)⟩, ⟨378, true, (48127/500000)⟩, ⟨679, true, (64749/500000)⟩, ⟨678, true, (25773/250000)⟩, ⟨358, true, (24851/250000)⟩, ⟨456, true, (41147/200000)⟩, ⟨356, false, (613271/1000000)⟩, ⟨17, false, (589699/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2600157292669/3921875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 14, 15, 17, 22, 23, 24, 25, 26, 27, 29, 31, 33, 34, 38, 39, 48, 50, 51, 52, 54, 57, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 74, 76, 77, 79, 80, 81, 83, 85] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 34, [44, 3, 23], ⟨79, true, (65567/200000)⟩⟩, ⟨.polynomial 71, [44, 6, 38], ⟨246, true, (283181/1000000)⟩⟩, ⟨.polynomial 72, [6, 40, 11], ⟨349, true, (186011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 43, 3, 20, 48, 10, 39], ⟨179, true, (6691/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [37, 43, 24, 14, 3, 42, 0], ⟨679, true, (129501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [37, 31, 51, 52, 6, 20], ⟨68, true, (152073/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [34, 25, 50, 26, 54, 18, 24], ⟨236, true, (29331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [37, 46, 28, 0, 20, 4, 13], ⟨469, true, (234489/1000000)⟩⟩]
def state76 : List Endpoint := [⟨469, true, (234489/1000000)⟩, ⟨236, true, (29331/200000)⟩, ⟨68, true, (152073/1000000)⟩, ⟨679, true, (129501/1000000)⟩, ⟨179, true, (6691/62500)⟩, ⟨349, true, (186011/500000)⟩, ⟨246, true, (283181/1000000)⟩, ⟨79, true, (65567/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [37, 0, 50, 6, 22, 16], ⟨126, true, (2677/25000)⟩⟩, ⟨.polynomial 45, [46, 4], ⟨249, true, (729351/1000000)⟩⟩, ⟨.polynomial 53, [3, 1, 49], ⟨123, true, (69347/200000)⟩⟩, ⟨.polynomial 66, [55, 36, 35, 27, 5, 51, 38], ⟨78, true, (160123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [45, 51, 32, 22, 0, 34, 47], ⟨678, true, (103093/1000000)⟩⟩]
def state77 : List Endpoint := [⟨678, true, (103093/1000000)⟩, ⟨78, true, (160123/1000000)⟩, ⟨123, true, (69347/200000)⟩, ⟨249, true, (729351/1000000)⟩, ⟨126, true, (2677/25000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-725677/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-190937/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-351471/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-69347/200000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-729351/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-324143/1000000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-103093/1000000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8]), (-1,[6]), ((-474641/1800000),[])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (725677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((725677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (190937/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((190937/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (351471/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((351471/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (69347/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((69347/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (729351/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((729351/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨468, true, (324143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((324143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (103093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((103093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (21111/200000)⟩) (by decide +kernel)
    change (((21111/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((189/251):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(440811/1000000)), ((31/251),(480901/1000000)), ((606787/1000000),(220/251)), ((265111/500000),(220/251)), ((265111/500000),(220/251)), ((559189/1000000),(220/251)), ((43301/200000),(93167/200000)), ((60911/200000),(110777/200000)), ((240097/500000),(156699/200000)), ((59697/200000),(83581/125000)), ((384149/500000),1), ((31/251),(225413/500000)), ((31/251),(401019/1000000)), ((400787/500000),1)]

def box0 : Box := [((31/251),(440811/1000000)), ((31/251),(480901/1000000)), ((303019/500000),(220/251)), ((65991/125000),(220/251)), ((65991/125000),(220/251)), ((559189/1000000),(220/251)), ((43301/200000),(18653/40000)), ((60813/200000),(110777/200000)), ((479509/1000000),(156699/200000)), ((296353/1000000),(83581/125000)), ((153531/200000),1), ((31/251),(56531/125000)), ((31/251),(25139/62500)), ((400787/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(303019/500000)⟩, ⟨1,0,false,(440811/1000000)⟩, ⟨1,5,true,(559189/1000000)⟩, ⟨2,11,false,(56531/125000)⟩, ⟨3,1,false,(480901/1000000)⟩, ⟨4,12,false,(25139/62500)⟩, ⟨4,13,true,(400787/500000)⟩, ⟨5,10,true,(153531/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(440811/1000000)), ((31/251),(480901/1000000)), ((606787/1000000),(220/251)), ((265097/500000),(220/251)), ((265097/500000),(220/251)), ((559189/1000000),(220/251)), ((43301/200000),(18653/40000)), ((60911/200000),(110777/200000)), ((240097/500000),(156699/200000)), ((298187/1000000),(83581/125000)), ((153531/200000),1), ((31/251),(450843/1000000)), ((31/251),(401033/1000000)), ((400787/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(265097/500000)⟩, ⟨7,9,true,(298187/1000000)⟩, ⟨8,7,true,(60911/200000)⟩, ⟨9,8,true,(240097/500000)⟩, ⟨10,4,true,(265097/500000)⟩, ⟨0,2,true,(606787/1000000)⟩, ⟨2,11,false,(450843/1000000)⟩, ⟨4,12,false,(401033/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨5,10,true,(384149/500000)⟩, ⟨6,3,true,(265111/500000)⟩, ⟨11,6,false,(93167/200000)⟩, ⟨7,9,true,(59697/200000)⟩, ⟨10,4,true,(265111/500000)⟩, ⟨2,11,false,(225413/500000)⟩, ⟨4,12,false,(401019/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppmppp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmpppm
