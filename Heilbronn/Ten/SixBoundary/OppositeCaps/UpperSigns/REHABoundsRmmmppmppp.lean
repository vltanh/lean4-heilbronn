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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpp

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmppp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 3 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2582141669/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-24840587415719/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((670943567/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14979862411/784375000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-23051/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((4583274329151/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((3745048533029/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-8002485799/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb15 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31953774617963/50200000000000))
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

def seeds : List Endpoint := [⟨136, false, (588275526039/1004000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (167451573/252004000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (32010777417963/50200000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52088108409/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (588275526039/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((588275526039/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (167451573/252004000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((167451573/252004000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (31953774617963/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31953774617963/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (32010777417963/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((32010777417963/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52088108409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52088108409/63001000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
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
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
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
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 61, 36], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [16, 61, 36], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [3, 38, 35], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [73, 65, 70, 69, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [73, 48, 71, 52, 10], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [56, 47, 54, 49, 10], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [76, 40, 72, 58, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [73, 40, 3, 43, 8], ⟨36, true, (58041/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 41, 48, 44, 9], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [74, 59, 73, 60, 27], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [72, 46, 71, 47, 25], ⟨156, true, (230777/1000000)⟩⟩, ⟨.polynomial 11, [78, 37, 67, 62, 23], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [52, 33, 44, 2, 12], ⟨147, true, (130967/1000000)⟩⟩, ⟨.polynomial 13, [74, 44, 67, 49, 12], ⟨569, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [77, 49, 74, 53, 12], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [8, 43, 74, 53, 26], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨147, true, (130967/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (230777/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨346, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 39, 4, 43, 20], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [6, 87, 50, 85, 53, 84, 18], ⟨26, true, (123163/1000000)⟩⟩, ⟨.polynomial 18, [55, 73, 51, 78, 54, 75, 15], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [84, 55, 77, 60, 83, 56, 34], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 20, [69, 40, 62, 0, 68, 41, 23], ⟨479, true, (156131/1000000)⟩⟩, ⟨.polynomial 21, [87, 42, 57, 78, 82, 53, 20], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 22, [88, 41, 6, 77, 15, 44, 31], ⟨367, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [6, 66, 11, 48, 71, 44, 29], ⟨679, true, (47159/500000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (47159/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (156131/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (123163/1000000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [65, 45, 54, 1, 61, 49, 26], ⟨567, true, (100031/1000000)⟩⟩, ⟨.polynomial 25, [40, 17, 61], ⟨56, false, (551331/1000000)⟩⟩, ⟨.polynomial 26, [41, 7, 86], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 27, [90, 87, 12], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [91, 81, 7], ⟨49, true, (342131/1000000)⟩⟩, ⟨.polynomial 29, [89, 84, 4], ⟨56, true, (286031/1000000)⟩⟩, ⟨.polynomial 30, [21, 7, 55], ⟨347, true, (75067/250000)⟩⟩, ⟨.polynomial 31, [67, 8, 6], ⟨357, true, (287349/1000000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (287349/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨49, true, (342131/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100031/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 63, 18], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 33, [65, 10, 54], ⟨136, true, (140159/500000)⟩⟩, ⟨.polynomial 34, [92, 8], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨13, true, (128637/1000000)⟩⟩, ⟨.polynomial 36, [76], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 37, [74], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [56, 88, 102, 20, 105, 44], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [57, 89, 103, 21, 34, 44], ⟨269, false, (626307/1000000)⟩⟩]
def state4 : List Endpoint := [⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨359, true, (288863/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 90, 104, 22, 11, 88], ⟨469, true, (34913/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [56, 77, 11, 33, 56], ⟨36, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [57, 78, 12, 34, 56, 52], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [58, 79, 13, 35, 7, 44], ⟨136, false, (96763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [59, 80, 14, 36, 9, 81], ⟨156, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [60, 81, 15, 37, 104, 29], ⟨568, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [61, 14, 106, 27, 62, 8], ⟨347, false, (622299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [62, 15, 107, 28, 19, 88], ⟨457, true, (21561/200000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (21561/200000)⟩, ⟨347, false, (622299/1000000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (34913/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨457, true, (21561/200000)⟩, ⟨347, false, (622299/1000000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (34913/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (156131/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨147, true, (130967/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (32010777417963/50200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 35, 36, 39, 42, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 66, 67, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 84, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 111, 112, 114, 115, 118] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [42, 0, 75, 76, 44, 37], ⟨247, false, (581569/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [6, 47, 71, 73, 19, 54, 53], ⟨457, true, (32171/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 30, 33, 68, 64, 52, 49], ⟨579, true, (15099/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [2, 52, 64, 70, 65, 53, 0], ⟨569, true, (127187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [39, 28, 64, 70, 72, 33], ⟨127, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [14, 51, 66, 0, 70, 31, 12], ⟨479, true, (48263/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 52, 67, 1, 68, 53, 2], ⟨579, true, (63127/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [15, 28, 67, 68, 86, 80, 78], ⟨17, true, (120619/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (120619/1000000)⟩, ⟨579, true, (63127/500000)⟩, ⟨479, true, (48263/250000)⟩, ⟨127, true, (1634/15625)⟩, ⟨569, true, (127187/1000000)⟩, ⟨579, true, (15099/125000)⟩, ⟨457, true, (32171/250000)⟩, ⟨247, false, (581569/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [41, 33, 22, 38, 18, 19], ⟨456, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [42, 37, 64, 25, 19, 20], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [11, 59, 32, 40, 25, 60, 3], ⟨569, true, (64153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 14, 25, 67, 89, 23], ⟨36, true, (117801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [44, 15, 26, 68, 55, 25], ⟨56, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [45, 16, 27, 69, 72, 71], ⟨346, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [33, 34, 36, 70, 71, 65, 62], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 61, 37, 70, 73, 40], ⟨147, true, (40201/250000)⟩⟩]
def state7 : List Endpoint := [⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (117801/500000)⟩, ⟨569, true, (64153/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 62, 38, 71, 31, 63, 5], ⟨579, true, (27487/200000)⟩⟩, ⟨.polynomial 38, [87, 39], ⟨35, true, (86771/125000)⟩⟩, ⟨.polynomial 39, [67, 39], ⟨249, true, (86771/125000)⟩⟩, ⟨.polynomial 40, [39, 65], ⟨135, true, (699881/1000000)⟩⟩, ⟨.polynomial 41, [8, 97, 6], ⟨34, true, (441737/1000000)⟩⟩, ⟨.polynomial 42, [97, 96, 19], ⟨45, true, (78671/250000)⟩⟩, ⟨.polynomial 43, [98, 14, 6], ⟨14, true, (374423/1000000)⟩⟩, ⟨.polynomial 44, [15, 93, 69], ⟨16, true, (306619/1000000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (306619/1000000)⟩, ⟨14, true, (374423/1000000)⟩, ⟨45, true, (78671/250000)⟩, ⟨34, true, (441737/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨579, true, (27487/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (306619/1000000)⟩, ⟨14, true, (374423/1000000)⟩, ⟨45, true, (78671/250000)⟩, ⟨34, true, (441737/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨579, true, (27487/200000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨569, true, (64153/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨479, true, (48263/250000)⟩, ⟨457, true, (32171/250000)⟩, ⟨568, true, (4221/40000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 22, 26, 28, 29, 30, 35, 36, 38, 41, 44, 47, 50, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [56, 54, 7], ⟨259, true, (64687/200000)⟩⟩, ⟨.polynomial 46, [51, 49, 12], ⟨359, true, (157153/500000)⟩⟩, ⟨.polynomial 47, [45, 10, 42], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 48, [27, 19, 43], ⟨578, true, (74639/250000)⟩⟩, ⟨.polynomial 6, [73, 31, 10, 65, 38], ⟨38, true, (24451/250000)⟩⟩, ⟨.polynomial 7, [11, 27, 26, 55, 33], ⟨36, true, (47131/200000)⟩⟩, ⟨.polynomial 9, [7, 65, 73, 66, 45], ⟨146, true, (36001/250000)⟩⟩, ⟨.polynomial 11, [75, 33, 70, 67, 44], ⟨129, true, (97783/1000000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (97783/1000000)⟩, ⟨146, true, (36001/250000)⟩, ⟨36, true, (47131/200000)⟩, ⟨38, true, (24451/250000)⟩, ⟨578, true, (74639/250000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨359, true, (157153/500000)⟩, ⟨259, true, (64687/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 12, [60, 49, 57, 1, 25], ⟨147, true, (161083/1000000)⟩⟩, ⟨.polynomial 49, [76, 66, 32, 68, 22], ⟨26, true, (169359/1000000)⟩⟩, ⟨.polynomial 50, [76, 35, 75, 1, 22], ⟨17, true, (121579/1000000)⟩⟩, ⟨.polynomial 51, [77, 7, 76, 8, 23], ⟨78, true, (41277/200000)⟩⟩, ⟨.polynomial 52, [78, 19, 77, 26, 24], ⟨79, true, (28091/250000)⟩⟩, ⟨.polynomial 15, [8, 58, 77, 64, 49], ⟨358, true, (48897/500000)⟩⟩, ⟨.polynomial 16, [19, 56, 6, 58, 44], ⟨149, true, (24453/250000)⟩⟩, ⟨.polynomial 53, [37, 81, 56, 18, 64, 82, 52], ⟨367, true, (20133/200000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (20133/200000)⟩, ⟨149, true, (24453/250000)⟩, ⟨358, true, (48897/500000)⟩, ⟨79, true, (28091/250000)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨26, true, (169359/1000000)⟩, ⟨147, true, (161083/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [17, 66, 16, 69, 83, 20, 54], ⟨146, true, (157193/1000000)⟩⟩, ⟨.polynomial 21, [23, 58, 67, 6, 40, 66, 36], ⟨157, true, (8239/40000)⟩⟩, ⟨.polynomial 23, [3, 73, 10, 61, 23, 59, 50], ⟨679, true, (94407/1000000)⟩⟩, ⟨.polynomial 24, [72, 60, 66, 3, 23, 62, 48], ⟨567, true, (101549/1000000)⟩⟩, ⟨.polynomial 54, [10, 87, 79], ⟨24, true, (355359/1000000)⟩⟩, ⟨.polynomial 55, [88, 31, 34], ⟨45, false, (75583/125000)⟩⟩, ⟨.polynomial 28, [88, 9, 36], ⟨49, true, (24901/62500)⟩⟩, ⟨.polynomial 29, [88, 85, 3], ⟨56, true, (287549/1000000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (287549/1000000)⟩, ⟨49, true, (24901/62500)⟩, ⟨45, false, (75583/125000)⟩, ⟨24, true, (355359/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (94407/1000000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [13, 86, 65], ⟨16, true, (307579/1000000)⟩⟩, ⟨.polynomial 57, [57, 84, 8], ⟨126, false, (313151/500000)⟩⟩, ⟨.polynomial 31, [76, 10, 6], ⟨357, true, (147607/500000)⟩⟩, ⟨.polynomial 33, [76, 11, 68], ⟨136, true, (57333/200000)⟩⟩, ⟨.polynomial 58, [8, 44, 68], ⟨578, true, (150037/500000)⟩⟩, ⟨.polynomial 59, [4, 46], ⟨13, true, (162113/1000000)⟩⟩, ⟨.polynomial 34, [5, 40], ⟨15, true, (32079/200000)⟩⟩, ⟨.polynomial 37, [35], ⟨345, false, (300119/1000000)⟩⟩]
def state12 : List Endpoint := [⟨345, false, (300119/1000000)⟩, ⟨15, true, (32079/200000)⟩, ⟨13, true, (162113/1000000)⟩, ⟨578, true, (150037/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩, ⟨126, false, (313151/500000)⟩, ⟨16, true, (307579/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [71, 91, 99, 22, 9, 37], ⟨469, true, (147261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [71, 83, 9, 27, 71], ⟨36, false, (247973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [72, 84, 10, 28, 4, 62], ⟨136, false, (95749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [73, 85, 11, 29, 4, 39], ⟨156, true, (123313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [74, 86, 12, 30, 100, 22], ⟨568, true, (105719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [15, 52, 102, 103, 76, 70], ⟨247, false, (575651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [73, 9, 26, 103, 76, 24], ⟨357, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [57, 80, 101, 28, 41, 86, 85], ⟨457, true, (66377/500000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (66377/500000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨247, false, (575651/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨156, true, (123313/500000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨469, true, (147261/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨457, true, (66377/500000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨247, false, (575651/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨156, true, (123313/500000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨469, true, (147261/1000000)⟩, ⟨345, false, (300119/1000000)⟩, ⟨15, true, (32079/200000)⟩, ⟨13, true, (162113/1000000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩, ⟨126, false, (313151/500000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨24, true, (355359/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (94407/1000000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩, ⟨367, true, (20133/200000)⟩, ⟨149, true, (24453/250000)⟩, ⟨358, true, (48897/500000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨359, true, (157153/500000)⟩, ⟨259, true, (64687/200000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨579, true, (27487/200000)⟩, ⟨346, true, (22627/200000)⟩, ⟨479, true, (48263/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32, 37, 38, 39, 45, 46, 47, 49, 54, 58, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [2, 49, 61, 64, 26, 50, 29], ⟨569, true, (68703/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [38, 32, 61, 64, 66, 24], ⟨127, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 49, 63, 0, 29, 23, 9], ⟨479, true, (48659/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 22, 14, 33, 77, 18, 76], ⟨26, true, (89403/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [38, 8, 15, 60, 32, 14], ⟨36, true, (122117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [39, 9, 16, 61, 49, 14], ⟨56, false, (479811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [40, 10, 17, 62, 65, 64], ⟨346, true, (11403/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [41, 11, 18, 63, 15, 40], ⟨456, false, (102133/500000)⟩⟩]
def state14 : List Endpoint := [⟨456, false, (102133/500000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨36, true, (122117/500000)⟩, ⟨26, true, (89403/500000)⟩, ⟨479, true, (48659/250000)⟩, ⟨127, true, (52381/500000)⟩, ⟨569, true, (68703/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [42, 26, 63, 20, 16, 41], ⟨457, false, (5443/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 25, 29, 65, 66, 60, 33], ⟨468, true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 57, 30, 65, 68, 29], ⟨147, true, (3307/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 58, 31, 66, 36, 59, 10], ⟨579, true, (18077/125000)⟩⟩, ⟨.polynomial 38, [79, 32], ⟨35, true, (140103/200000)⟩⟩, ⟨.polynomial 39, [62, 30], ⟨249, true, (694257/1000000)⟩⟩, ⟨.polynomial 40, [30, 61], ⟨135, true, (701399/1000000)⟩⟩, ⟨.polynomial 60, [11, 87, 79], ⟨24, true, (182403/500000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (182403/500000)⟩, ⟨135, true, (701399/1000000)⟩, ⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨579, true, (18077/125000)⟩, ⟨147, true, (3307/20000)⟩, ⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [11, 88, 9], ⟨34, true, (7051/15625)⟩⟩, ⟨.polynomial 42, [88, 87, 17], ⟨45, true, (159377/500000)⟩⟩, ⟨.polynomial 45, [80, 78, 6], ⟨259, true, (41327/125000)⟩⟩, ⟨.polynomial 61, [17, 80, 66], ⟨126, true, (145381/500000)⟩⟩, ⟨.polynomial 46, [76, 74, 19], ⟨359, true, (161703/500000)⟩⟩, ⟨.polynomial 47, [70, 11, 67], ⟨478, true, (157179/500000)⟩⟩, ⟨.polynomial 48, [38, 25, 68], ⟨578, true, (75067/250000)⟩⟩, ⟨.polynomial 6, [97, 45, 10, 89, 63], ⟨38, true, (98597/1000000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (98597/1000000)⟩, ⟨578, true, (75067/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨359, true, (161703/500000)⟩, ⟨126, true, (145381/500000)⟩, ⟨259, true, (41327/125000)⟩, ⟨45, true, (159377/500000)⟩, ⟨34, true, (7051/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [11, 35, 34, 80, 58], ⟨36, true, (24631/100000)⟩⟩, ⟨.polynomial 11, [98, 46, 93, 90, 68], ⟨129, true, (19559/200000)⟩⟩, ⟨.polynomial 50, [97, 44, 96, 15, 17], ⟨17, true, (12689/100000)⟩⟩, ⟨.polynomial 51, [98, 4, 97, 5, 18], ⟨78, true, (13127/62500)⟩⟩, ⟨.polynomial 52, [99, 16, 98, 25, 19], ⟨79, true, (11593/100000)⟩⟩, ⟨.polynomial 15, [5, 80, 98, 86, 71], ⟨358, true, (24473/250000)⟩⟩, ⟨.polynomial 16, [16, 78, 4, 80, 66], ⟨149, true, (3057/31250)⟩⟩, ⟨.polynomial 62, [11, 102, 78, 15, 29, 103, 74], ⟨267, true, (46953/500000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (11593/100000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨129, true, (19559/200000)⟩, ⟨36, true, (24631/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (11593/100000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨129, true, (19559/200000)⟩, ⟨36, true, (24631/100000)⟩, ⟨478, true, (157179/500000)⟩, ⟨359, true, (161703/500000)⟩, ⟨259, true, (41327/125000)⟩, ⟨45, true, (159377/500000)⟩, ⟨34, true, (7051/15625)⟩, ⟨24, true, (182403/500000)⟩, ⟨135, true, (701399/1000000)⟩, ⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨579, true, (18077/125000)⟩, ⟨147, true, (3307/20000)⟩, ⟨456, false, (102133/500000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨26, true, (89403/500000)⟩, ⟨479, true, (48659/250000)⟩, ⟨457, true, (66377/500000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 32, 33, 35, 37, 38, 43, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [29, 68, 46, 12, 54, 69, 42], ⟨367, true, (51313/500000)⟩⟩, ⟨.polynomial 63, [47, 59, 49, 15, 19, 56, 26], ⟨146, true, (162499/1000000)⟩⟩, ⟨.polynomial 21, [18, 48, 57, 7, 32, 56, 30], ⟨157, true, (52269/250000)⟩⟩, ⟨.polynomial 23, [4, 3, 9, 51, 18, 49, 40], ⟨679, true, (94521/1000000)⟩⟩, ⟨.polynomial 24, [62, 50, 56, 3, 18, 52, 38], ⟨567, true, (101987/1000000)⟩⟩, ⟨.polynomial 55, [74, 26, 24], ⟨45, false, (591077/1000000)⟩⟩, ⟨.polynomial 28, [74, 9, 29], ⟨49, true, (201783/500000)⟩⟩, ⟨.polynomial 29, [74, 71, 2], ⟨56, true, (287987/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (287987/1000000)⟩, ⟨49, true, (201783/500000)⟩, ⟨45, false, (591077/1000000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (94521/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨367, true, (51313/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [13, 72, 54], ⟨16, true, (31289/100000)⟩⟩, ⟨.polynomial 57, [46, 70, 7], ⟨126, false, (155249/250000)⟩⟩, ⟨.polynomial 64, [71, 10, 58], ⟨247, true, (139953/500000)⟩⟩, ⟨.polynomial 31, [66, 10, 6], ⟨357, true, (297613/1000000)⟩⟩, ⟨.polynomial 33, [66, 11, 58], ⟨136, true, (144313/500000)⟩⟩, ⟨.polynomial 58, [8, 39, 58], ⟨578, true, (150353/500000)⟩⟩, ⟨.polynomial 59, [5, 41], ⟨13, true, (166463/1000000)⟩⟩, ⟨.polynomial 34, [6, 36], ⟨15, true, (166137/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (166137/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨578, true, (150353/500000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨247, true, (139953/500000)⟩, ⟨126, false, (155249/250000)⟩, ⟨16, true, (31289/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [30], ⟨345, false, (298601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [61, 78, 86, 39, 10, 32], ⟨469, true, (147967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [61, 73, 10, 25, 61], ⟨36, false, (123877/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [62, 74, 11, 26, 4, 52], ⟨136, false, (95569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [63, 75, 12, 27, 4, 34], ⟨156, true, (62021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [64, 76, 13, 28, 87, 23], ⟨568, true, (529/5000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [16, 46, 89, 90, 66, 60], ⟨247, false, (573023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [63, 9, 27, 90, 66, 25], ⟨357, false, (140769/250000)⟩⟩]
def state20 : List Endpoint := [⟨357, false, (140769/250000)⟩, ⟨247, false, (573023/1000000)⟩, ⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨469, true, (147967/1000000)⟩, ⟨345, false, (298601/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [55, 70, 88, 29, 35, 76, 75], ⟨457, true, (33349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [2, 73, 25, 86, 35, 74, 42], ⟨569, true, (139941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [62, 49, 85, 15, 88, 32], ⟨127, true, (104867/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 73, 27, 0, 42, 28, 9], ⟨479, true, (195613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 26, 15, 48, 99, 41, 98], ⟨26, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 8, 16, 84, 45, 14], ⟨36, true, (248339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [63, 9, 17, 85, 73, 14], ⟨56, false, (477241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [64, 10, 18, 86, 89, 88], ⟨346, true, (57153/500000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨36, true, (248339/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (195613/1000000)⟩, ⟨127, true, (104867/1000000)⟩, ⟨569, true, (139941/1000000)⟩, ⟨457, true, (33349/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨36, true, (248339/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (195613/1000000)⟩, ⟨127, true, (104867/1000000)⟩, ⟨569, true, (139941/1000000)⟩, ⟨457, true, (33349/250000)⟩, ⟨357, false, (140769/250000)⟩, ⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨345, false, (298601/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (94521/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨367, true, (51313/500000)⟩, ⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨359, true, (161703/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 24, 27, 28, 29, 30, 31, 32, 33, 34, 40, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [30, 10, 15, 52, 13, 29], ⟨456, false, (101571/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [31, 21, 52, 17, 14, 30], ⟨457, false, (33971/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 20, 24, 54, 55, 49, 28], ⟨468, true, (3239/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 46, 25, 54, 57, 24], ⟨147, true, (33339/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 47, 26, 55, 31, 48, 10], ⟨579, true, (73489/500000)⟩⟩, ⟨.polynomial 38, [66, 27], ⟨35, true, (175619/250000)⟩⟩, ⟨.polynomial 39, [51, 25], ⟨249, true, (694371/1000000)⟩⟩, ⟨.polynomial 40, [25, 50], ⟨135, true, (701837/1000000)⟩⟩]
def state22 : List Endpoint := [⟨135, true, (701837/1000000)⟩, ⟨249, true, (694371/1000000)⟩, ⟨35, true, (175619/250000)⟩, ⟨579, true, (73489/500000)⟩, ⟨147, true, (33339/200000)⟩, ⟨468, true, (3239/25000)⟩, ⟨457, false, (33971/125000)⟩, ⟨456, false, (101571/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [11, 74, 66], ⟨24, true, (46063/125000)⟩⟩, ⟨.polynomial 41, [11, 75, 9], ⟨34, true, (91129/200000)⟩⟩, ⟨.polynomial 42, [75, 74, 17], ⟨45, true, (79849/250000)⟩⟩, ⟨.polynomial 45, [68, 67, 6], ⟨259, true, (166489/500000)⟩⟩, ⟨.polynomial 61, [17, 35, 55], ⟨126, true, (291773/1000000)⟩⟩, ⟨.polynomial 46, [65, 63, 19], ⟨359, true, (325941/1000000)⟩⟩, ⟨.polynomial 47, [59, 11, 56], ⟨478, true, (7889/25000)⟩⟩, ⟨.polynomial 48, [33, 24, 57], ⟨578, true, (300787/1000000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (300787/1000000)⟩, ⟨478, true, (7889/25000)⟩, ⟨359, true, (325941/1000000)⟩, ⟨126, true, (291773/1000000)⟩, ⟨259, true, (166489/500000)⟩, ⟨45, true, (79849/250000)⟩, ⟨34, true, (91129/200000)⟩, ⟨24, true, (46063/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [84, 41, 10, 76, 52], ⟨38, true, (98851/1000000)⟩⟩, ⟨.polynomial 7, [11, 32, 31, 69, 47], ⟨36, true, (49797/200000)⟩⟩, ⟨.polynomial 11, [85, 42, 80, 77, 57], ⟨129, true, (24449/250000)⟩⟩, ⟨.polynomial 50, [84, 39, 83, 15, 17], ⟨17, true, (12859/100000)⟩⟩, ⟨.polynomial 51, [85, 4, 84, 5, 18], ⟨78, true, (52729/250000)⟩⟩, ⟨.polynomial 52, [86, 16, 85, 25, 19], ⟨79, true, (23447/200000)⟩⟩, ⟨.polynomial 15, [5, 69, 85, 75, 60], ⟨358, true, (97923/1000000)⟩⟩, ⟨.polynomial 16, [16, 67, 4, 69, 55], ⟨149, true, (48919/500000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨79, true, (23447/200000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨129, true, (24449/250000)⟩, ⟨36, true, (49797/200000)⟩, ⟨38, true, (98851/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [11, 89, 67, 15, 29, 90, 63], ⟨267, true, (94501/1000000)⟩⟩, ⟨.polynomial 53, [40, 90, 68, 15, 76, 91, 64], ⟨367, true, (103409/1000000)⟩⟩, ⟨.polynomial 63, [69, 81, 71, 18, 22, 78, 34], ⟨146, true, (163849/1000000)⟩⟩, ⟨.polynomial 21, [21, 70, 79, 7, 44, 78, 39], ⟨157, true, (21003/100000)⟩⟩, ⟨.polynomial 23, [4, 3, 9, 73, 21, 71, 62], ⟨679, true, (94601/1000000)⟩⟩, ⟨.polynomial 24, [84, 72, 78, 3, 21, 74, 60], ⟨567, true, (102143/1000000)⟩⟩, ⟨.polynomial 55, [96, 31, 29], ⟨45, false, (587383/1000000)⟩⟩, ⟨.polynomial 28, [96, 9, 35], ⟨49, true, (50731/125000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (50731/125000)⟩, ⟨45, false, (587383/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (94601/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨267, true, (94501/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [96, 93, 2], ⟨56, true, (288143/1000000)⟩⟩, ⟨.polynomial 56, [13, 94, 76], ⟨16, true, (31459/100000)⟩⟩, ⟨.polynomial 57, [68, 92, 7], ⟨126, false, (309823/500000)⟩⟩, ⟨.polynomial 64, [93, 10, 80], ⟨247, true, (280501/1000000)⟩⟩, ⟨.polynomial 31, [88, 10, 6], ⟨357, true, (37319/125000)⟩⟩, ⟨.polynomial 33, [88, 11, 80], ⟨136, true, (289409/1000000)⟩⟩, ⟨.polynomial 58, [8, 47, 80], ⟨578, true, (300943/1000000)⟩⟩, ⟨.polynomial 34, [5, 40], ⟨15, true, (16783/100000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (16783/100000)⟩, ⟨578, true, (300943/1000000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨357, true, (37319/125000)⟩, ⟨247, true, (280501/1000000)⟩, ⟨126, false, (309823/500000)⟩, ⟨16, true, (31459/100000)⟩, ⟨56, true, (288143/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨15, true, (16783/100000)⟩, ⟨578, true, (300943/1000000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨357, true, (37319/125000)⟩, ⟨247, true, (280501/1000000)⟩, ⟨126, false, (309823/500000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨49, true, (50731/125000)⟩, ⟨45, false, (587383/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (94601/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨129, true, (24449/250000)⟩, ⟨36, true, (49797/200000)⟩, ⟨478, true, (7889/25000)⟩, ⟨359, true, (325941/1000000)⟩, ⟨259, true, (166489/500000)⟩, ⟨45, true, (79849/250000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (694371/1000000)⟩, ⟨35, true, (175619/250000)⟩, ⟨579, true, (73489/500000)⟩, ⟨346, true, (57153/500000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (195613/1000000)⟩, ⟨457, true, (33349/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 28, 29, 31, 32, 33, 34, 35, 40, 43, 44, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [0], ⟨13, true, (16783/100000)⟩⟩, ⟨.polynomial 37, [27], ⟨345, false, (298163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 66, 74, 33, 9, 29], ⟨469, true, (14829/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [49, 61, 9, 23, 49], ⟨36, false, (61919/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [50, 62, 10, 24, 3, 40], ⟨136, false, (59693/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [51, 63, 11, 25, 5, 31], ⟨156, true, (62133/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [52, 64, 12, 26, 75, 22], ⟨568, true, (26457/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [15, 40, 77, 78, 54, 48], ⟨247, false, (572287/1000000)⟩⟩]
def state27 : List Endpoint := [⟨247, false, (572287/1000000)⟩, ⟨568, true, (26457/250000)⟩, ⟨156, true, (62133/250000)⟩, ⟨136, false, (59693/125000)⟩, ⟨36, false, (61919/125000)⟩, ⟨469, true, (14829/100000)⟩, ⟨345, false, (298163/1000000)⟩, ⟨13, true, (16783/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [51, 9, 25, 78, 54, 24], ⟨357, false, (140547/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [43, 58, 76, 27, 33, 64, 63], ⟨457, true, (133497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [2, 61, 24, 74, 33, 62, 39], ⟨569, true, (140769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [50, 43, 73, 15, 76, 30], ⟨127, true, (104933/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 61, 26, 0, 39, 27, 9], ⟨479, true, (24489/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [50, 25, 15, 43, 87, 38, 86], ⟨26, true, (5749/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [50, 8, 16, 72, 42, 13], ⟨36, true, (249757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [51, 9, 17, 73, 61, 15], ⟨56, false, (238139/500000)⟩⟩]
def state28 : List Endpoint := [⟨56, false, (238139/500000)⟩, ⟨36, true, (249757/1000000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (24489/125000)⟩, ⟨127, true, (104933/1000000)⟩, ⟨569, true, (140769/1000000)⟩, ⟨457, true, (133497/1000000)⟩, ⟨357, false, (140547/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [52, 10, 18, 74, 77, 76], ⟨346, true, (7151/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [53, 11, 19, 75, 15, 52], ⟨456, false, (10137/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [54, 29, 75, 21, 16, 53], ⟨457, false, (54331/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 28, 32, 77, 78, 72, 40], ⟨468, true, (129817/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 69, 33, 77, 80, 32], ⟨147, true, (167063/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 70, 34, 78, 43, 71, 10], ⟨579, true, (147667/1000000)⟩⟩, ⟨.polynomial 38, [89, 35], ⟨35, true, (703259/1000000)⟩⟩, ⟨.polynomial 39, [74, 33], ⟨249, true, (694451/1000000)⟩⟩]
def state29 : List Endpoint := [⟨249, true, (694451/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨579, true, (147667/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩, ⟨457, false, (54331/200000)⟩, ⟨456, false, (10137/50000)⟩, ⟨346, true, (7151/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨249, true, (694451/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨579, true, (147667/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩, ⟨457, false, (54331/200000)⟩, ⟨456, false, (10137/50000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨36, true, (249757/1000000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (24489/125000)⟩, ⟨127, true, (104933/1000000)⟩, ⟨569, true, (140769/1000000)⟩, ⟨457, true, (133497/1000000)⟩, ⟨357, false, (140547/250000)⟩, ⟨568, true, (26457/250000)⟩, ⟨36, false, (61919/125000)⟩, ⟨13, true, (16783/100000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 26, 30, 33, 35, 38, 39, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [21, 41], ⟨135, true, (701993/1000000)⟩⟩, ⟨.polynomial 60, [11, 65, 57], ⟨24, true, (23123/62500)⟩⟩, ⟨.polynomial 41, [11, 66, 9], ⟨34, true, (457173/1000000)⟩⟩, ⟨.polynomial 42, [66, 65, 17], ⟨45, true, (319497/1000000)⟩⟩, ⟨.polynomial 45, [59, 58, 6], ⟨259, true, (333667/1000000)⟩⟩, ⟨.polynomial 61, [17, 28, 46], ⟨126, true, (146217/500000)⟩⟩, ⟨.polynomial 46, [56, 54, 19], ⟨359, true, (326769/1000000)⟩⟩, ⟨.polynomial 47, [50, 11, 47], ⟨478, true, (315817/1000000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (315817/1000000)⟩, ⟨359, true, (326769/1000000)⟩, ⟨126, true, (146217/500000)⟩, ⟨259, true, (333667/1000000)⟩, ⟨45, true, (319497/1000000)⟩, ⟨34, true, (457173/1000000)⟩, ⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [29, 24, 48], ⟨578, true, (300971/1000000)⟩⟩, ⟨.polynomial 6, [75, 34, 10, 67, 43], ⟨38, true, (12369/125000)⟩⟩, ⟨.polynomial 7, [11, 29, 28, 60, 38], ⟨36, true, (7813/31250)⟩⟩, ⟨.polynomial 11, [76, 35, 71, 68, 48], ⟨129, true, (48899/500000)⟩⟩, ⟨.polynomial 50, [75, 34, 74, 15, 17], ⟨17, true, (16137/125000)⟩⟩, ⟨.polynomial 51, [76, 4, 75, 5, 18], ⟨78, true, (105577/500000)⟩⟩, ⟨.polynomial 52, [77, 16, 76, 25, 19], ⟨79, true, (58811/500000)⟩⟩, ⟨.polynomial 15, [5, 60, 76, 66, 51], ⟨358, true, (19587/200000)⟩⟩]
def state31 : List Endpoint := [⟨358, true, (19587/200000)⟩, ⟨79, true, (58811/500000)⟩, ⟨78, true, (105577/500000)⟩, ⟨17, true, (16137/125000)⟩, ⟨129, true, (48899/500000)⟩, ⟨36, true, (7813/31250)⟩, ⟨38, true, (12369/125000)⟩, ⟨578, true, (300971/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [16, 58, 4, 60, 46], ⟨149, true, (97849/1000000)⟩⟩, ⟨.polynomial 62, [11, 80, 58, 15, 29, 81, 54], ⟨267, true, (94771/1000000)⟩⟩, ⟨.polynomial 53, [37, 81, 59, 15, 67, 82, 55], ⟨367, true, (20739/200000)⟩⟩, ⟨.polynomial 63, [60, 72, 62, 18, 22, 69, 34], ⟨146, true, (82097/500000)⟩⟩, ⟨.polynomial 21, [21, 61, 70, 7, 40, 69, 37], ⟨157, true, (3287/15625)⟩⟩, ⟨.polynomial 23, [4, 3, 9, 64, 21, 62, 53], ⟨679, true, (94641/1000000)⟩⟩, ⟨.polynomial 24, [75, 63, 69, 3, 21, 65, 51], ⟨567, true, (511/5000)⟩⟩, ⟨.polynomial 55, [87, 31, 29], ⟨45, false, (293009/500000)⟩⟩]
def state32 : List Endpoint := [⟨45, false, (293009/500000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (94641/1000000)⟩, ⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 28, [87, 9, 35], ⟨49, true, (203267/500000)⟩⟩, ⟨.polynomial 29, [87, 84, 2], ⟨56, true, (1441/5000)⟩⟩, ⟨.polynomial 56, [13, 85, 67], ⟨16, true, (39387/125000)⟩⟩, ⟨.polynomial 57, [59, 83, 7], ⟨126, false, (619301/1000000)⟩⟩, ⟨.polynomial 64, [84, 10, 71], ⟨247, true, (280771/1000000)⟩⟩, ⟨.polynomial 31, [79, 10, 6], ⟨357, true, (59779/200000)⟩⟩, ⟨.polynomial 33, [79, 11, 71], ⟨136, true, (57939/200000)⟩⟩, ⟨.polynomial 58, [8, 47, 71], ⟨578, true, (75257/250000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (75257/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨247, true, (280771/1000000)⟩, ⟨126, false, (619301/1000000)⟩, ⟨16, true, (39387/125000)⟩, ⟨56, true, (1441/5000)⟩, ⟨49, true, (203267/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [5, 40], ⟨15, true, (42099/250000)⟩⟩, ⟨.polynomial 35, [0], ⟨13, true, (42099/250000)⟩⟩, ⟨.polynomial 37, [33], ⟨345, false, (298007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [74, 91, 99, 45, 10, 35], ⟨469, true, (148393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [74, 86, 10, 25, 74], ⟨36, false, (99059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [75, 87, 11, 26, 3, 65], ⟨136, false, (477427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [76, 88, 12, 27, 5, 37], ⟨156, true, (248689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [77, 89, 13, 28, 100, 23], ⟨568, true, (52919/500000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (52919/500000)⟩, ⟨156, true, (248689/1000000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩, ⟨469, true, (148393/1000000)⟩, ⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨15, true, (42099/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [16, 54, 102, 103, 79, 73], ⟨247, false, (572013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [76, 9, 27, 103, 79, 25], ⟨357, false, (561949/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [68, 83, 101, 29, 38, 89, 88], ⟨457, true, (133513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [2, 86, 25, 99, 38, 87, 45], ⟨569, true, (17627/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [75, 55, 98, 15, 101, 32], ⟨127, true, (26241/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 86, 27, 0, 45, 28, 9], ⟨479, true, (98003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [75, 26, 15, 53, 112, 44, 111], ⟨26, true, (92271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [75, 8, 16, 97, 48, 13], ⟨36, true, (50061/200000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (98003/500000)⟩, ⟨127, true, (26241/250000)⟩, ⟨569, true, (17627/125000)⟩, ⟨457, true, (133513/1000000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨247, false, (572013/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (98003/500000)⟩, ⟨127, true, (26241/250000)⟩, ⟨569, true, (17627/125000)⟩, ⟨457, true, (133513/1000000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨156, true, (248689/1000000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩, ⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨15, true, (42099/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨56, true, (1441/5000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (94641/1000000)⟩, ⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨478, true, (315817/1000000)⟩, ⟨359, true, (326769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 22, 25, 26, 27, 28, 29, 30, 31, 32, 40, 41, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [28, 8, 14, 49, 38, 13], ⟨56, false, (118983/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [29, 9, 15, 50, 53, 52], ⟨346, true, (114457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [30, 10, 16, 51, 13, 29], ⟨456, false, (40519/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [31, 22, 51, 18, 14, 30], ⟨457, false, (135807/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 21, 25, 53, 54, 49, 29], ⟨468, true, (1039/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 46, 26, 53, 56, 25], ⟨147, true, (167171/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 47, 27, 54, 32, 48, 10], ⟨579, true, (14789/100000)⟩⟩, ⟨.polynomial 38, [65, 28], ⟨35, true, (140709/200000)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (140709/200000)⟩, ⟨579, true, (14789/100000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨468, true, (1039/8000)⟩, ⟨457, false, (135807/500000)⟩, ⟨456, false, (40519/200000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨56, false, (118983/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [51, 26], ⟨249, true, (694491/1000000)⟩⟩, ⟨.polynomial 40, [26, 50], ⟨135, true, (14041/20000)⟩⟩, ⟨.polynomial 60, [11, 73, 65], ⟨24, true, (185271/500000)⟩⟩, ⟨.polynomial 41, [11, 74, 9], ⟨34, true, (228881/500000)⟩⟩, ⟨.polynomial 45, [66, 65, 5], ⟨259, true, (33389/100000)⟩⟩, ⟨.polynomial 61, [16, 35, 54], ⟨126, true, (58547/200000)⟩⟩, ⟨.polynomial 46, [63, 61, 18], ⟨359, true, (40877/125000)⟩⟩, ⟨.polynomial 47, [58, 10, 55], ⟨478, true, (2527/8000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (2527/8000)⟩, ⟨359, true, (40877/125000)⟩, ⟨126, true, (58547/200000)⟩, ⟨259, true, (33389/100000)⟩, ⟨34, true, (228881/500000)⟩, ⟨24, true, (185271/500000)⟩, ⟨135, true, (14041/20000)⟩, ⟨249, true, (694491/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [33, 23, 56], ⟨578, true, (150519/500000)⟩⟩, ⟨.polynomial 6, [82, 41, 9, 74, 51], ⟨38, true, (98989/1000000)⟩⟩, ⟨.polynomial 7, [10, 32, 30, 67, 46], ⟨36, true, (313/1250)⟩⟩, ⟨.polynomial 11, [83, 42, 78, 75, 56], ⟨129, true, (97799/1000000)⟩⟩, ⟨.polynomial 50, [82, 39, 81, 14, 16], ⟨17, true, (32317/250000)⟩⟩, ⟨.polynomial 51, [83, 4, 82, 5, 17], ⟨78, true, (211229/1000000)⟩⟩, ⟨.polynomial 52, [84, 15, 83, 24, 18], ⟨79, true, (117749/1000000)⟩⟩, ⟨.polynomial 15, [5, 68, 83, 73, 59], ⟨358, true, (4897/50000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (4897/50000)⟩, ⟨79, true, (117749/1000000)⟩, ⟨78, true, (211229/1000000)⟩, ⟨17, true, (32317/250000)⟩, ⟨129, true, (97799/1000000)⟩, ⟨36, true, (313/1250)⟩, ⟨38, true, (98989/1000000)⟩, ⟨578, true, (150519/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 16, [15, 66, 4, 68, 54], ⟨149, true, (48927/500000)⟩⟩, ⟨.polynomial 62, [11, 87, 66, 14, 28, 88, 62], ⟨267, true, (94883/1000000)⟩⟩, ⟨.polynomial 53, [40, 88, 67, 14, 74, 89, 63], ⟨367, true, (103803/1000000)⟩⟩, ⟨.polynomial 63, [68, 79, 70, 17, 21, 76, 33], ⟨146, true, (164291/1000000)⟩⟩, ⟨.polynomial 21, [20, 69, 77, 7, 44, 76, 38], ⟨157, true, (210489/1000000)⟩⟩, ⟨.polynomial 23, [4, 3, 9, 72, 20, 70, 61], ⟨679, true, (47329/500000)⟩⟩, ⟨.polynomial 24, [82, 71, 76, 3, 20, 73, 59], ⟨567, true, (51111/500000)⟩⟩, ⟨.polynomial 55, [94, 30, 28], ⟨45, false, (585527/1000000)⟩⟩]
def state39 : List Endpoint := [⟨45, false, (585527/1000000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (47329/500000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨45, false, (585527/1000000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (47329/500000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨79, true, (117749/1000000)⟩, ⟨78, true, (211229/1000000)⟩, ⟨17, true, (32317/250000)⟩, ⟨129, true, (97799/1000000)⟩, ⟨36, true, (313/1250)⟩, ⟨478, true, (2527/8000)⟩, ⟨359, true, (40877/125000)⟩, ⟨259, true, (33389/100000)⟩, ⟨24, true, (185271/500000)⟩, ⟨135, true, (14041/20000)⟩, ⟨249, true, (694491/1000000)⟩, ⟨35, true, (140709/200000)⟩, ⟨579, true, (14789/100000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨56, false, (118983/250000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (98003/500000)⟩, ⟨457, true, (133513/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31953774617963/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 21, 22, 23, 24, 25, 30, 31, 33, 34, 37, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [61, 9, 25], ⟨49, true, (81351/200000)⟩⟩, ⟨.polynomial 29, [61, 58, 2], ⟨56, true, (144111/500000)⟩⟩, ⟨.polynomial 56, [13, 59, 44], ⟨16, true, (78817/250000)⟩⟩, ⟨.polynomial 57, [36, 57, 7], ⟨126, false, (154801/250000)⟩⟩, ⟨.polynomial 64, [58, 10, 48], ⟨247, true, (280883/1000000)⟩⟩, ⟨.polynomial 31, [54, 10, 6], ⟨357, true, (11961/40000)⟩⟩, ⟨.polynomial 33, [54, 11, 48], ⟨136, true, (289803/1000000)⟩⟩, ⟨.polynomial 58, [8, 34, 48], ⟨578, true, (15053/50000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (15053/50000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨357, true, (11961/40000)⟩, ⟨247, true, (280883/1000000)⟩, ⟨126, false, (154801/250000)⟩, ⟨16, true, (78817/250000)⟩, ⟨56, true, (144111/500000)⟩, ⟨49, true, (81351/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [5, 31], ⟨15, true, (33719/200000)⟩⟩, ⟨.polynomial 35, [0], ⟨13, true, (33719/200000)⟩⟩, ⟨.polynomial 37, [28], ⟨345, false, (5959/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 65, 73, 35, 10, 30], ⟨469, true, (37107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [51, 61, 10, 25, 51], ⟨36, false, (495273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [52, 62, 11, 26, 3, 42], ⟨136, false, (59673/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [53, 63, 12, 27, 5, 32], ⟨156, true, (248747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [54, 64, 13, 28, 74, 23], ⟨568, true, (52921/500000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (52921/500000)⟩, ⟨156, true, (248747/1000000)⟩, ⟨136, false, (59673/125000)⟩, ⟨36, false, (495273/1000000)⟩, ⟨469, true, (37107/250000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨15, true, (33719/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [16, 42, 76, 77, 56, 50], ⟨247, false, (285957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [53, 9, 27, 77, 56, 25], ⟨357, false, (280937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [1, 62, 24, 72, 34, 63, 39], ⟨569, true, (141097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [51, 44, 72, 14, 74, 31], ⟨127, true, (104977/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 62, 26, 0, 39, 27, 8], ⟨479, true, (98019/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 25, 14, 43, 85, 38, 84], ⟨26, true, (92383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 7, 15, 71, 42, 12], ⟨36, true, (62627/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [52, 8, 16, 72, 62, 14], ⟨56, false, (475803/1000000)⟩⟩]
def state42 : List Endpoint := [⟨56, false, (475803/1000000)⟩, ⟨36, true, (62627/250000)⟩, ⟨26, true, (92383/500000)⟩, ⟨479, true, (98019/500000)⟩, ⟨127, true, (104977/1000000)⟩, ⟨569, true, (141097/1000000)⟩, ⟨357, false, (280937/500000)⟩, ⟨247, false, (285957/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [53, 9, 17, 73, 76, 75], ⟨346, true, (14309/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [54, 28, 73, 19, 14, 53], ⟨457, false, (271599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 27, 31, 75, 76, 72, 40], ⟨468, true, (129889/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 69, 32, 75, 78, 31], ⟨147, true, (33441/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 70, 33, 76, 43, 71, 9], ⟨579, true, (73979/500000)⟩⟩, ⟨.polynomial 38, [86, 34], ⟨35, true, (703653/1000000)⟩⟩, ⟨.polynomial 39, [74, 32], ⟨249, true, (173627/250000)⟩⟩, ⟨.polynomial 40, [32, 73], ⟨135, true, (87759/125000)⟩⟩]
def state43 : List Endpoint := [⟨135, true, (87759/125000)⟩, ⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨579, true, (73979/500000)⟩, ⟨147, true, (33441/200000)⟩, ⟨468, true, (129889/1000000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨346, true, (14309/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨135, true, (87759/125000)⟩, ⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨579, true, (73979/500000)⟩, ⟨147, true, (33441/200000)⟩, ⟨468, true, (129889/1000000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨36, true, (62627/250000)⟩, ⟨26, true, (92383/500000)⟩, ⟨479, true, (98019/500000)⟩, ⟨127, true, (104977/1000000)⟩, ⟨357, false, (280937/500000)⟩, ⟨568, true, (52921/500000)⟩, ⟨36, false, (495273/1000000)⟩, ⟨13, true, (33719/200000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨56, true, (144111/500000)⟩, ⟨567, true, (51111/500000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 22, 25, 30, 33, 35, 38, 39, 40, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 60, [10, 57, 49], ⟨24, true, (185383/500000)⟩⟩, ⟨.polynomial 41, [10, 58, 8], ⟨34, true, (22899/50000)⟩⟩, ⟨.polynomial 61, [14, 23, 39], ⟨126, true, (14643/50000)⟩⟩, ⟨.polynomial 47, [42, 8, 39], ⟨478, true, (315889/1000000)⟩⟩, ⟨.polynomial 48, [23, 18, 40], ⟨578, true, (37633/125000)⟩⟩, ⟨.polynomial 6, [64, 28, 7, 56, 35], ⟨38, true, (99003/1000000)⟩⟩, ⟨.polynomial 7, [8, 23, 22, 50, 31], ⟨36, true, (250543/1000000)⟩⟩, ⟨.polynomial 11, [65, 29, 60, 57, 40], ⟨129, true, (489/5000)⟩⟩]
def state44 : List Endpoint := [⟨129, true, (489/5000)⟩, ⟨36, true, (250543/1000000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨578, true, (37633/125000)⟩, ⟨478, true, (315889/1000000)⟩, ⟨126, true, (14643/50000)⟩, ⟨34, true, (22899/50000)⟩, ⟨24, true, (185383/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [64, 28, 63, 12, 14], ⟨17, true, (8083/62500)⟩⟩, ⟨.polynomial 51, [65, 4, 64, 5, 15], ⟨78, true, (105627/500000)⟩⟩, ⟨.polynomial 52, [66, 13, 65, 21, 16], ⟨79, true, (117789/1000000)⟩⟩, ⟨.polynomial 15, [5, 52, 65, 56, 43], ⟨358, true, (48971/500000)⟩⟩, ⟨.polynomial 16, [13, 50, 4, 52, 39], ⟨149, true, (1529/15625)⟩⟩, ⟨.polynomial 62, [10, 69, 50, 12, 25, 70, 46], ⟨267, true, (5933/62500)⟩⟩, ⟨.polynomial 53, [31, 70, 51, 12, 57, 71, 47], ⟨367, true, (103843/1000000)⟩⟩, ⟨.polynomial 63, [52, 62, 54, 15, 19, 59, 28], ⟨146, true, (82161/500000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨267, true, (5933/62500)⟩, ⟨149, true, (1529/15625)⟩, ⟨358, true, (48971/500000)⟩, ⟨79, true, (117789/1000000)⟩, ⟨78, true, (105627/500000)⟩, ⟨17, true, (8083/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 21, [18, 53, 60, 7, 34, 59, 31], ⟨157, true, (105267/500000)⟩⟩, ⟨.polynomial 23, [4, 3, 9, 56, 18, 54, 46], ⟨679, true, (18933/200000)⟩⟩, ⟨.polynomial 24, [65, 55, 60, 3, 18, 57, 44], ⟨567, true, (102229/1000000)⟩⟩, ⟨.polynomial 28, [75, 8, 30], ⟨49, true, (406827/1000000)⟩⟩, ⟨.polynomial 29, [75, 72, 1], ⟨56, true, (288229/1000000)⟩⟩, ⟨.polynomial 56, [12, 73, 58], ⟨16, true, (4927/15625)⟩⟩, ⟨.polynomial 57, [51, 71, 6], ⟨126, false, (619173/1000000)⟩⟩, ⟨.polynomial 64, [72, 9, 62], ⟨247, true, (8779/31250)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (8779/31250)⟩, ⟨126, false, (619173/1000000)⟩, ⟨16, true, (4927/15625)⟩, ⟨56, true, (288229/1000000)⟩, ⟨49, true, (406827/1000000)⟩, ⟨567, true, (102229/1000000)⟩, ⟨679, true, (18933/200000)⟩, ⟨157, true, (105267/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 31, [68, 9, 5], ⟨357, true, (4673/15625)⟩⟩, ⟨.polynomial 33, [68, 10, 62], ⟨136, true, (289843/1000000)⟩⟩, ⟨.polynomial 58, [7, 40, 62], ⟨578, true, (301071/1000000)⟩⟩, ⟨.polynomial 34, [5, 35], ⟨15, true, (168667/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨13, true, (168667/1000000)⟩⟩, ⟨.polynomial 37, [29], ⟨345, false, (37241/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 79, 87, 40, 10, 31], ⟨469, true, (3711/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [65, 75, 10, 24, 2, 56], ⟨136, false, (477369/1000000)⟩⟩]
def state47 : List Endpoint := [⟨136, false, (477369/1000000)⟩, ⟨469, true, (3711/25000)⟩, ⟨345, false, (37241/125000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨15, true, (168667/1000000)⟩, ⟨578, true, (301071/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨357, true, (4673/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨136, false, (477369/1000000)⟩, ⟨469, true, (3711/25000)⟩, ⟨345, false, (37241/125000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨15, true, (168667/1000000)⟩, ⟨578, true, (301071/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨357, true, (4673/15625)⟩, ⟨247, true, (8779/31250)⟩, ⟨126, false, (619173/1000000)⟩, ⟨56, true, (288229/1000000)⟩, ⟨567, true, (102229/1000000)⟩, ⟨679, true, (18933/200000)⟩, ⟨157, true, (105267/500000)⟩, ⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨267, true, (5933/62500)⟩, ⟨149, true, (1529/15625)⟩, ⟨358, true, (48971/500000)⟩, ⟨78, true, (105627/500000)⟩, ⟨129, true, (489/5000)⟩, ⟨36, true, (250543/1000000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩, ⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨479, true, (98019/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 31, 32, 33, 34, 39, 43, 56, 57, 58, 59, 60, 61, 63, 65, 66, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [36, 43, 10, 21, 4, 23], ⟨156, true, (248767/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [35, 6, 20, 52, 37, 19], ⟨357, false, (70231/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [34, 29, 48, 10, 50, 22], ⟨127, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [12, 40, 19, 0, 27, 20, 4], ⟨479, true, (196049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [34, 18, 10, 30, 59, 26, 58], ⟨26, true, (46213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [34, 4, 11, 48, 30, 8], ⟨36, true, (250583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [35, 5, 12, 49, 42, 10], ⟨56, false, (95151/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [36, 6, 13, 50, 52, 51], ⟨346, true, (57239/500000)⟩⟩]
def state48 : List Endpoint := [⟨346, true, (57239/500000)⟩, ⟨56, false, (95151/200000)⟩, ⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩, ⟨479, true, (196049/1000000)⟩, ⟨127, true, (52491/500000)⟩, ⟨357, false, (70231/125000)⟩, ⟨156, true, (248767/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [37, 21, 50, 15, 10, 36], ⟨457, false, (135797/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 46, 24, 51, 53, 23], ⟨147, true, (10451/62500)⟩⟩, ⟨.polynomial 38, [59, 25], ⟨35, true, (703693/1000000)⟩⟩, ⟨.polynomial 39, [50, 23], ⟨249, true, (138903/200000)⟩⟩, ⟨.polynomial 40, [23, 49], ⟨135, true, (702079/1000000)⟩⟩, ⟨.polynomial 60, [8, 66, 60], ⟨24, true, (92713/250000)⟩⟩, ⟨.polynomial 41, [8, 67, 6], ⟨34, true, (458061/1000000)⟩⟩, ⟨.polynomial 61, [12, 31, 52], ⟨126, true, (29291/100000)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (29291/100000)⟩, ⟨34, true, (458061/1000000)⟩, ⟨24, true, (92713/250000)⟩, ⟨135, true, (702079/1000000)⟩, ⟨249, true, (138903/200000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨147, true, (10451/62500)⟩, ⟨457, false, (135797/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 7, [5, 22, 19, 59, 45], ⟨36, true, (62649/250000)⟩⟩, ⟨.polynomial 50, [69, 30, 68, 7, 8], ⟨17, true, (2587/20000)⟩⟩, ⟨.polynomial 16, [6, 56, 38, 58, 49], ⟨149, true, (97857/1000000)⟩⟩, ⟨.polynomial 62, [3, 71, 56, 5, 16, 72, 54], ⟨267, true, (18989/200000)⟩⟩, ⟨.polynomial 53, [26, 72, 57, 5, 62, 73, 55], ⟨367, true, (51929/500000)⟩⟩, ⟨.polynomial 63, [58, 66, 60, 8, 11, 64, 19], ⟨146, true, (164333/1000000)⟩⟩, ⟨.polynomial 23, [3, 2, 42, 61, 10, 59, 55], ⟨679, true, (23667/250000)⟩⟩, ⟨.polynomial 24, [68, 60, 64, 2, 10, 62, 53], ⟨567, true, (12779/125000)⟩⟩]
def state50 : List Endpoint := [⟨567, true, (12779/125000)⟩, ⟨679, true, (23667/250000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨367, true, (51929/500000)⟩, ⟨267, true, (18989/200000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨17, true, (2587/20000)⟩, ⟨36, true, (62649/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨567, true, (12779/125000)⟩, ⟨679, true, (23667/250000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨367, true, (51929/500000)⟩, ⟨267, true, (18989/200000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨17, true, (2587/20000)⟩, ⟨36, true, (62649/250000)⟩, ⟨24, true, (92713/250000)⟩, ⟨135, true, (702079/1000000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨346, true, (57239/500000)⟩, ⟨56, false, (95151/200000)⟩, ⟨479, true, (196049/1000000)⟩, ⟨129, true, (489/5000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 16, 17, 20, 44, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [35, 33, 0], ⟨56, true, (36029/125000)⟩⟩, ⟨.polynomial 56, [7, 34, 23], ⟨16, true, (6307/20000)⟩⟩, ⟨.polynomial 64, [33, 6, 26], ⟨247, true, (56189/200000)⟩⟩, ⟨.polynomial 33, [29, 6, 25], ⟨136, true, (144929/500000)⟩⟩, ⟨.polynomial 34, [2, 16], ⟨15, true, (168693/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨13, true, (168693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [27, 33, 5, 13, 1, 15], ⟨156, true, (9951/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [25, 20, 37, 4, 39, 21], ⟨127, true, (13123/125000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (13123/125000)⟩, ⟨156, true, (9951/40000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨15, true, (168693/1000000)⟩, ⟨136, true, (144929/500000)⟩, ⟨247, true, (56189/200000)⟩, ⟨16, true, (6307/20000)⟩, ⟨56, true, (36029/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [25, 10, 4, 19, 47, 16, 46], ⟨26, true, (92443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [25, 2, 5, 36, 19, 3], ⟨36, true, (250611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [26, 3, 6, 37, 39, 38], ⟨346, true, (1431/12500)⟩⟩, ⟨.polynomial 39, [35, 12], ⟨249, true, (347259/500000)⟩⟩, ⟨.polynomial 40, [12, 34], ⟨135, true, (351041/500000)⟩⟩, ⟨.polynomial 60, [4, 50, 44], ⟨24, true, (185443/500000)⟩⟩, ⟨.polynomial 41, [4, 51, 3], ⟨34, true, (458091/1000000)⟩⟩, ⟨.polynomial 61, [7, 19, 37], ⟨126, true, (292929/1000000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (292929/1000000)⟩, ⟨34, true, (458091/1000000)⟩, ⟨24, true, (185443/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨249, true, (347259/500000)⟩, ⟨346, true, (1431/12500)⟩, ⟨36, true, (250611/1000000)⟩, ⟨26, true, (92443/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨126, true, (292929/1000000)⟩, ⟨34, true, (458091/1000000)⟩, ⟨24, true, (185443/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨249, true, (347259/500000)⟩, ⟨127, true, (13123/125000)⟩, ⟨136, true, (144929/500000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨129, true, (489/5000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 8, 12, 21, 30, 31, 33, 35, 36, 38, 39, 40, 41, 42, 45, 50, 52, 53] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 62, [0, 20, 13, 2, 5, 21, 12], ⟨267, true, (11869/125000)⟩⟩, ⟨.polynomial 53, [7, 21, 14, 2, 18, 22, 13], ⟨367, true, (103863/1000000)⟩⟩, ⟨.polynomial 23, [9, 1, 10, 17, 6, 15, 13], ⟨679, true, (94669/1000000)⟩⟩, ⟨.polynomial 24, [21, 16, 19, 1, 6, 18, 13], ⟨567, true, (102233/1000000)⟩⟩, ⟨.polynomial 39, [19, 1], ⟨249, true, (694519/1000000)⟩⟩, ⟨.polynomial 40, [1, 18], ⟨135, true, (702083/1000000)⟩⟩, ⟨.polynomial 37, [0], ⟨345, false, (297917/1000000)⟩⟩]
def state53 : List Endpoint := [⟨345, false, (297917/1000000)⟩, ⟨135, true, (702083/1000000)⟩, ⟨249, true, (694519/1000000)⟩, ⟨567, true, (102233/1000000)⟩, ⟨679, true, (94669/1000000)⟩, ⟨367, true, (103863/1000000)⟩, ⟨267, true, (11869/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-694519/1000000),[])]
def factor2 : Polynomial := [((-702083/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (694519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((694519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (297917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((297917/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((559593/1000000),(220/251)), ((275183/500000),(220/251)), ((559593/1000000),(220/251)), ((275183/500000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((91919/125000),1), ((31/251),(224817/500000)), ((31/251),(9083/20000)), ((179957/250000),1)]

def box0 : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((559579/1000000),(220/251)), ((275183/500000),(220/251)), ((559579/1000000),(220/251)), ((275183/500000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((91919/125000),1), ((31/251),(224817/500000)), ((31/251),(90833/200000)), ((359903/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(449659/1000000)⟩, ⟨1,12,false,(90833/200000)⟩, ⟨2,4,true,(559579/1000000)⟩, ⟨3,3,true,(275183/500000)⟩, ⟨4,13,true,(359903/500000)⟩, ⟨5,5,true,(275183/500000)⟩, ⟨6,2,true,(559579/1000000)⟩, ⟨0,11,false,(224817/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨1,12,false,(9083/20000)⟩, ⟨2,4,true,(559593/1000000)⟩, ⟨4,13,true,(179957/250000)⟩, ⟨6,2,true,(559593/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage0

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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmpp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  exact Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmppp
