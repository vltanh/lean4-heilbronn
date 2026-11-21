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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmppp

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpppm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 3 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6482530887/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((53656353381/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-600516129361/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-23109/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2290744805219/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1870920569201/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-51229779/800000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht11 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 4 5 true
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

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨136, false, (2941325179461/5020000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨126, false, (167451573/252004000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (80022080889731/125500000000000)⟩, ⟨39, false, (1038674823/1260020000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52088108409/63001000000)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmppp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (2941325179461/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((2941325179461/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (167451573/252004000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((167451573/252004000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (79879062389731/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((79879062389731/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25949301077/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25949301077/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (80022080889731/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((80022080889731/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (1038674823/1260020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1038674823/1260020000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52088108409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52088108409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (246385334543/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((246385334543/500000000000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmppp.Stage0.terminalBox 3 4 5 false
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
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
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 69, 43], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [21, 69, 43], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [5, 45, 42], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [81, 73, 78, 77, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [81, 55, 79, 60, 12], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [64, 54, 62, 56, 12], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [84, 47, 80, 66, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [81, 47, 3, 50, 10], ⟨36, true, (58041/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 48, 55, 51, 11], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [82, 67, 81, 68, 33], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [80, 53, 79, 54, 30], ⟨156, true, (230777/1000000)⟩⟩, ⟨.polynomial 11, [86, 42, 75, 70, 27], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [59, 40, 50, 47, 15], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [60, 39, 52, 3, 14], ⟨147, true, (13097/100000)⟩⟩, ⟨.polynomial 14, [54, 42, 52, 3, 17], ⟨169, true, (51531/500000)⟩⟩, ⟨.polynomial 15, [84, 52, 77, 58, 14], ⟨569, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (102863/1000000)⟩, ⟨169, true, (51531/500000)⟩, ⟨147, true, (13097/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (230777/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨346, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 56, 68, 59, 13], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [88, 59, 85, 63, 15], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [11, 51, 85, 63, 33], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 19, [8, 97, 59, 95, 62, 94, 22], ⟨26, true, (123163/1000000)⟩⟩, ⟨.polynomial 20, [64, 83, 60, 88, 63, 85, 17], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 21, [94, 64, 87, 69, 93, 65, 41], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [79, 7, 71, 0, 78, 48, 28], ⟨479, true, (40089/250000)⟩⟩, ⟨.polynomial 23, [97, 49, 66, 88, 92, 62, 22], ⟨157, true, (196509/1000000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (196509/1000000)⟩, ⟨479, true, (40089/250000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (123163/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨236, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 49, 5, 87, 17, 51, 36], ⟨367, true, (47159/500000)⟩⟩, ⟨.polynomial 25, [12, 75, 13, 55, 81, 51, 33], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [74, 52, 61, 1, 70, 56, 30], ⟨567, true, (100031/1000000)⟩⟩, ⟨.polynomial 27, [47, 19, 70], ⟨56, false, (551331/1000000)⟩⟩, ⟨.polynomial 28, [48, 7, 96], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 29, [100, 97, 11], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 30, [101, 91, 7], ⟨49, true, (86589/250000)⟩⟩, ⟨.polynomial 31, [99, 94, 4], ⟨56, true, (286031/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (286031/1000000)⟩, ⟨49, true, (86589/250000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47159/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [15, 87, 75], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 33, [24, 8, 63], ⟨347, true, (75067/250000)⟩⟩, ⟨.polynomial 34, [77, 9, 7], ⟨357, true, (287349/1000000)⟩⟩, ⟨.polynomial 35, [78, 72, 19], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 36, [75, 11, 62], ⟨136, true, (140159/500000)⟩⟩, ⟨.polynomial 37, [103, 9], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (128637/1000000)⟩⟩, ⟨.polynomial 39, [86], ⟨145, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨357, true, (287349/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨235, true, (288863/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [84], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [65, 99, 113, 21, 116, 49], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [66, 100, 114, 22, 37, 49], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 101, 115, 23, 12, 99], ⟨469, true, (140221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [64, 87, 12, 36, 64], ⟨36, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [65, 88, 13, 37, 64, 58], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 89, 14, 38, 7, 49], ⟨136, false, (96763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [67, 90, 15, 39, 9, 91], ⟨156, true, (1921/8000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (140221/1000000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (140221/1000000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨357, true, (287349/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (40089/250000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨147, true, (13097/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (58041/250000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (80022080889731/125500000000000)⟩, ⟨39, false, (1038674823/1260020000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52088108409/63001000000)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 34, 35, 36, 39, 40, 42, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 91, 93, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 119, 120, 122, 123, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [51, 68, 16, 33, 87, 27], ⟨568, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [52, 14, 89, 27, 53, 8], ⟨347, false, (622299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 15, 90, 28, 86, 68, 59], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [53, 67, 85, 29, 20, 74, 63], ⟨457, true, (59269/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [53, 0, 92, 93, 58, 46], ⟨247, false, (145389/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [54, 1, 93, 94, 50, 66], ⟨578, false, (607251/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [25, 26, 89, 94, 99, 21, 34], ⟨237, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [9, 63, 90, 92, 24, 70, 69], ⟨457, true, (32171/250000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (32171/250000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (607251/1000000)⟩, ⟨247, false, (145389/250000)⟩, ⟨457, true, (59269/500000)⟩, ⟨179, true, (22547/200000)⟩, ⟨347, false, (622299/1000000)⟩, ⟨568, true, (4221/40000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 37, 42, 86, 82, 68, 65], ⟨579, true, (120793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 68, 82, 88, 83, 69, 0], ⟨569, true, (31797/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [50, 34, 82, 88, 90, 41], ⟨127, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 67, 84, 0, 88, 41, 15], ⟨479, true, (203583/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 68, 85, 1, 86, 69, 2], ⟨579, true, (63127/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [18, 34, 85, 86, 105, 99, 97], ⟨17, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [52, 39, 25, 46, 21, 22], ⟨456, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [53, 44, 82, 29, 22, 23], ⟨457, false, (273533/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (63127/500000)⟩, ⟨479, true, (203583/1000000)⟩, ⟨127, true, (1634/15625)⟩, ⟨569, true, (31797/250000)⟩, ⟨579, true, (120793/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [14, 75, 38, 48, 28, 76, 3], ⟨569, true, (64153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [54, 17, 28, 85, 108, 26], ⟨36, true, (117801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [55, 18, 29, 86, 69, 28], ⟨56, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [56, 19, 30, 87, 90, 89], ⟨346, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [57, 20, 31, 88, 57], ⟨156, false, (503177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [39, 41, 43, 89, 90, 82, 79], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [23, 78, 44, 89, 92, 47], ⟨147, true, (40201/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [24, 79, 45, 90, 35, 80, 6], ⟨579, true, (27487/200000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (27487/200000)⟩, ⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨156, false, (503177/1000000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (117801/500000)⟩, ⟨569, true, (64153/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (27487/200000)⟩, ⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨156, false, (503177/1000000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (117801/500000)⟩, ⟨569, true, (64153/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨479, true, (203583/1000000)⟩, ⟨457, true, (32171/250000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (607251/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨568, true, (4221/40000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 21, 23, 25, 26, 27, 32, 33, 35, 39, 40, 44, 45, 46, 47, 51, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 107, 108, 111, 112, 113, 114, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [14, 48, 16, 25, 23, 13, 70], ⟨236, true, (64513/500000)⟩⟩, ⟨.polynomial 41, [72, 28], ⟨35, true, (86771/125000)⟩⟩, ⟨.polynomial 42, [53, 28], ⟨249, true, (86973/125000)⟩⟩, ⟨.polynomial 43, [28, 52], ⟨135, true, (699881/1000000)⟩⟩, ⟨.polynomial 44, [10, 80, 8], ⟨34, true, (441737/1000000)⟩⟩, ⟨.polynomial 45, [80, 79, 17], ⟨45, true, (78671/250000)⟩⟩, ⟨.polynomial 46, [81, 16, 7], ⟨14, true, (374423/1000000)⟩⟩, ⟨.polynomial 47, [17, 78, 56], ⟨16, true, (306619/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (306619/1000000)⟩, ⟨14, true, (374423/1000000)⟩, ⟨45, true, (78671/250000)⟩, ⟨34, true, (441737/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86973/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨236, true, (64513/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [7, 74, 67], ⟨235, true, (157513/500000)⟩⟩, ⟨.polynomial 49, [74, 72, 9], ⟨259, true, (64687/200000)⟩⟩, ⟨.polynomial 50, [69, 67, 17], ⟨359, true, (157153/500000)⟩⟩, ⟨.polynomial 51, [69, 67, 26], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 52, [63, 14, 60], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 53, [38, 29, 61], ⟨578, true, (74639/250000)⟩⟩, ⟨.polynomial 6, [92, 43, 12, 84, 53], ⟨38, true, (24451/250000)⟩⟩, ⟨.polynomial 7, [13, 37, 36, 74, 48], ⟨36, true, (47131/200000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (47131/200000)⟩, ⟨38, true, (24451/250000)⟩, ⟨578, true, (74639/250000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨139, true, (59747/200000)⟩, ⟨359, true, (157153/500000)⟩, ⟨259, true, (64687/200000)⟩, ⟨235, true, (157513/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [9, 84, 92, 85, 63], ⟨146, true, (36001/250000)⟩⟩, ⟨.polynomial 11, [94, 47, 89, 86, 61], ⟨129, true, (6229/62500)⟩⟩, ⟨.polynomial 12, [79, 68, 6, 73, 51], ⟨149, true, (115731/1000000)⟩⟩, ⟨.polynomial 13, [80, 68, 77, 2, 36], ⟨147, true, (161083/1000000)⟩⟩, ⟨.polynomial 54, [96, 86, 44, 88, 29], ⟨26, true, (169359/1000000)⟩⟩, ⟨.polynomial 55, [96, 49, 95, 1, 29], ⟨17, true, (121579/1000000)⟩⟩, ⟨.polynomial 56, [97, 8, 96, 9, 30], ⟨78, true, (41277/200000)⟩⟩, ⟨.polynomial 57, [98, 23, 97, 34, 31], ⟨79, true, (14493/125000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (14493/125000)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨26, true, (169359/1000000)⟩, ⟨147, true, (161083/1000000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨129, true, (6229/62500)⟩, ⟨146, true, (36001/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [9, 77, 97, 84, 67], ⟨358, true, (48897/500000)⟩⟩, ⟨.polynomial 58, [47, 100, 74, 20, 83, 101, 69], ⟨367, true, (20133/200000)⟩⟩, ⟨.polynomial 20, [22, 97, 48, 100, 85, 4, 29], ⟨37, true, (50909/250000)⟩⟩, ⟨.polynomial 21, [20, 86, 19, 89, 103, 23, 72], ⟨146, true, (157193/1000000)⟩⟩, ⟨.polynomial 23, [26, 77, 87, 6, 52, 86, 47], ⟨157, true, (8239/40000)⟩⟩, ⟨.polynomial 25, [10, 93, 11, 80, 26, 78, 66], ⟨679, true, (2417/25000)⟩⟩, ⟨.polynomial 26, [92, 79, 85, 4, 26, 81, 64], ⟨567, true, (101549/1000000)⟩⟩, ⟨.polynomial 59, [10, 107, 99], ⟨24, true, (355359/1000000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (355359/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (2417/25000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩, ⟨37, true, (50909/250000)⟩, ⟨367, true, (20133/200000)⟩, ⟨358, true, (48897/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [108, 37, 41], ⟨45, false, (75583/125000)⟩⟩, ⟨.polynomial 30, [108, 9, 44], ⟨49, true, (412527/1000000)⟩⟩, ⟨.polynomial 31, [108, 105, 3], ⟨56, true, (287549/1000000)⟩⟩, ⟨.polynomial 61, [13, 106, 84], ⟨16, true, (307579/1000000)⟩⟩, ⟨.polynomial 62, [73, 104, 8], ⟨126, false, (313151/500000)⟩⟩, ⟨.polynomial 34, [96, 11, 6], ⟨357, true, (147607/500000)⟩⟩, ⟨.polynomial 36, [96, 12, 87], ⟨136, true, (57333/200000)⟩⟩, ⟨.polynomial 63, [8, 55, 87], ⟨578, true, (150037/500000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (150037/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩, ⟨126, false, (313151/500000)⟩, ⟨16, true, (307579/1000000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨49, true, (412527/1000000)⟩, ⟨45, false, (75583/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨578, true, (150037/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩, ⟨126, false, (313151/500000)⟩, ⟨16, true, (307579/1000000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨49, true, (412527/1000000)⟩, ⟨45, false, (75583/125000)⟩, ⟨24, true, (355359/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (2417/25000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩, ⟨37, true, (50909/250000)⟩, ⟨367, true, (20133/200000)⟩, ⟨358, true, (48897/500000)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨26, true, (169359/1000000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨129, true, (6229/62500)⟩, ⟨36, true, (47131/200000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨139, true, (59747/200000)⟩, ⟨359, true, (157153/500000)⟩, ⟨259, true, (64687/200000)⟩, ⟨235, true, (157513/500000)⟩, ⟨45, true, (78671/250000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86973/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨579, true, (27487/200000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨479, true, (203583/1000000)⟩, ⟨457, true, (32171/250000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 34, 36, 37, 38, 40, 44, 45, 51, 52, 57, 58, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [4, 36], ⟨13, true, (162113/1000000)⟩⟩, ⟨.polynomial 37, [5, 34], ⟨15, true, (32079/200000)⟩⟩, ⟨.polynomial 40, [30], ⟨345, false, (300119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 79, 87, 21, 9, 32], ⟨469, true, (149381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [57, 71, 9, 25, 57], ⟨36, false, (247973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [58, 72, 10, 26, 4, 46], ⟨136, false, (95749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [59, 73, 11, 27, 4, 34], ⟨156, true, (123313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [60, 74, 12, 28, 88, 22], ⟨568, true, (105719/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (105719/1000000)⟩, ⟨156, true, (123313/500000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨469, true, (149381/1000000)⟩, ⟨345, false, (300119/1000000)⟩, ⟨15, true, (32079/200000)⟩, ⟨13, true, (162113/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 10, 90, 21, 88, 31, 66], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [16, 44, 91, 92, 64, 55], ⟨247, false, (115129/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [59, 10, 26, 92, 96, 36, 88], ⟨237, true, (145279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [60, 11, 27, 93, 64, 26], ⟨357, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [49, 69, 91, 29, 39, 75, 74], ⟨457, true, (66377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [3, 72, 85, 89, 38, 73, 44], ⟨569, true, (137407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [58, 48, 85, 89, 91, 34], ⟨127, true, (1317/12500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 72, 87, 0, 44, 34, 11], ⟨479, true, (51881/250000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (51881/250000)⟩, ⟨127, true, (1317/12500)⟩, ⟨569, true, (137407/1000000)⟩, ⟨457, true, (66377/500000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨237, true, (145279/1000000)⟩, ⟨247, false, (115129/200000)⟩, ⟨179, true, (114829/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 28, 17, 48, 102, 24, 101], ⟨26, true, (89403/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 10, 18, 84, 47, 16], ⟨36, true, (122117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [59, 11, 19, 85, 71, 16], ⟨56, false, (479811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [60, 12, 20, 86, 89, 88], ⟨346, true, (11403/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [61, 13, 21, 87, 17, 58], ⟨456, false, (102133/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [62, 14, 22, 88, 62], ⟨156, false, (49683/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [63, 33, 88, 24, 19, 60], ⟨457, false, (5443/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 32, 37, 90, 91, 84, 45], ⟨468, true, (64179/500000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩, ⟨156, false, (49683/100000)⟩, ⟨456, false, (102133/500000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨36, true, (122117/500000)⟩, ⟨26, true, (89403/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩, ⟨156, false, (49683/100000)⟩, ⟨456, false, (102133/500000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨36, true, (122117/500000)⟩, ⟨26, true, (89403/500000)⟩, ⟨479, true, (51881/250000)⟩, ⟨127, true, (1317/12500)⟩, ⟨569, true, (137407/1000000)⟩, ⟨457, true, (66377/500000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨237, true, (145279/1000000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨13, true, (162113/1000000)⟩, ⟨136, true, (57333/200000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (2417/25000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩, ⟨367, true, (20133/200000)⟩, ⟨358, true, (48897/500000)⟩, ⟨149, true, (115731/1000000)⟩, ⟨359, true, (157153/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 23, 25, 29, 33, 34, 35, 36, 38, 39, 43, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 49, 25, 58, 61, 24], ⟨147, true, (3307/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 50, 26, 59, 29, 51, 11], ⟨579, true, (18077/125000)⟩⟩, ⟨.polynomial 41, [72, 27], ⟨35, true, (140103/200000)⟩⟩, ⟨.polynomial 42, [54, 25], ⟨249, true, (69653/100000)⟩⟩, ⟨.polynomial 43, [25, 53], ⟨135, true, (701399/1000000)⟩⟩, ⟨.polynomial 65, [12, 80, 72], ⟨24, true, (182403/500000)⟩⟩, ⟨.polynomial 44, [12, 81, 10], ⟨34, true, (7051/15625)⟩⟩, ⟨.polynomial 45, [81, 80, 18], ⟨45, true, (159377/500000)⟩⟩]
def state17 : List Endpoint := [⟨45, true, (159377/500000)⟩, ⟨34, true, (7051/15625)⟩, ⟨24, true, (182403/500000)⟩, ⟨135, true, (701399/1000000)⟩, ⟨249, true, (69653/100000)⟩, ⟨35, true, (140103/200000)⟩, ⟨579, true, (18077/125000)⟩, ⟨147, true, (3307/20000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 66, [21, 71, 64], ⟨239, true, (331279/1000000)⟩⟩, ⟨.polynomial 49, [74, 72, 7], ⟨259, true, (41327/125000)⟩⟩, ⟨.polynomial 67, [19, 74, 59], ⟨126, true, (1821/6250)⟩⟩, ⟨.polynomial 50, [70, 68, 21], ⟨359, true, (323407/1000000)⟩⟩, ⟨.polynomial 51, [70, 68, 26], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 52, [64, 13, 61], ⟨478, true, (157179/500000)⟩⟩, ⟨.polynomial 53, [35, 29, 62], ⟨578, true, (75067/250000)⟩⟩, ⟨.polynomial 6, [92, 41, 12, 84, 54], ⟨38, true, (98597/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (98597/1000000)⟩, ⟨578, true, (75067/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨359, true, (323407/1000000)⟩, ⟨126, true, (1821/6250)⟩, ⟨259, true, (41327/125000)⟩, ⟨239, true, (331279/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [13, 35, 34, 75, 49], ⟨36, true, (24631/100000)⟩⟩, ⟨.polynomial 11, [93, 44, 88, 85, 61], ⟨129, true, (12501/125000)⟩⟩, ⟨.polynomial 12, [79, 68, 5, 73, 51], ⟨149, true, (58013/500000)⟩⟩, ⟨.polynomial 55, [93, 42, 92, 18, 20], ⟨17, true, (12689/100000)⟩⟩, ⟨.polynomial 56, [94, 5, 93, 6, 21], ⟨78, true, (13127/62500)⟩⟩, ⟨.polynomial 57, [95, 19, 94, 29, 22], ⟨79, true, (60167/500000)⟩⟩, ⟨.polynomial 18, [6, 75, 94, 82, 65], ⟨358, true, (24473/250000)⟩⟩, ⟨.polynomial 68, [12, 97, 72, 17, 32, 98, 67], ⟨267, true, (47027/500000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (47027/500000)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (60167/500000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨149, true, (58013/500000)⟩, ⟨129, true, (12501/125000)⟩, ⟨36, true, (24631/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [43, 98, 73, 17, 82, 99, 68], ⟨367, true, (51313/500000)⟩⟩, ⟨.polynomial 20, [20, 95, 44, 98, 84, 5, 27], ⟨37, true, (3261/15625)⟩⟩, ⟨.polynomial 69, [75, 88, 77, 21, 25, 85, 38], ⟨146, true, (162499/1000000)⟩⟩, ⟨.polynomial 23, [24, 76, 86, 7, 47, 85, 44], ⟨157, true, (52269/250000)⟩⟩, ⟨.polynomial 25, [9, 4, 10, 79, 24, 77, 65], ⟨679, true, (48483/500000)⟩⟩, ⟨.polynomial 26, [91, 78, 84, 4, 24, 80, 63], ⟨567, true, (101987/1000000)⟩⟩, ⟨.polynomial 70, [7, 8, 102, 86, 14, 28, 75], ⟨789, true, (6459/62500)⟩⟩, ⟨.polynomial 60, [106, 36, 34], ⟨45, false, (591077/1000000)⟩⟩]
def state20 : List Endpoint := [⟨45, false, (591077/1000000)⟩, ⟨789, true, (6459/62500)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (48483/500000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨37, true, (3261/15625)⟩, ⟨367, true, (51313/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [106, 10, 40], ⟨49, true, (210429/500000)⟩⟩, ⟨.polynomial 31, [106, 103, 3], ⟨56, true, (287987/1000000)⟩⟩, ⟨.polynomial 61, [14, 104, 83], ⟨16, true, (31289/100000)⟩⟩, ⟨.polynomial 62, [72, 102, 8], ⟨126, false, (155249/250000)⟩⟩, ⟨.polynomial 71, [103, 12, 87], ⟨247, true, (140027/500000)⟩⟩, ⟨.polynomial 34, [96, 12, 7], ⟨357, true, (297613/1000000)⟩⟩, ⟨.polynomial 36, [96, 13, 87], ⟨136, true, (144313/500000)⟩⟩, ⟨.polynomial 63, [9, 54, 87], ⟨578, true, (150353/500000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (150353/500000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨247, true, (140027/500000)⟩, ⟨126, false, (155249/250000)⟩, ⟨16, true, (31289/100000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨49, true, (210429/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [5, 56], ⟨13, true, (166463/1000000)⟩⟩, ⟨.polynomial 37, [6, 46], ⟨15, true, (166137/1000000)⟩⟩, ⟨.polynomial 40, [37], ⟨345, false, (298601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [90, 110, 118, 50, 10, 39], ⟨469, true, (37651/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [89, 103, 10, 27, 89], ⟨36, false, (123877/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [90, 104, 11, 28, 4, 78], ⟨136, false, (95569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [91, 105, 12, 29, 4, 41], ⟨156, true, (62021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [92, 106, 13, 30, 119, 24], ⟨568, true, (529/5000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨469, true, (37651/250000)⟩, ⟨345, false, (298601/1000000)⟩, ⟨15, true, (166137/1000000)⟩, ⟨13, true, (166463/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨469, true, (37651/250000)⟩, ⟨345, false, (298601/1000000)⟩, ⟨15, true, (166137/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨578, true, (150353/500000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨247, true, (140027/500000)⟩, ⟨126, false, (155249/250000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨45, false, (591077/1000000)⟩, ⟨789, true, (6459/62500)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (48483/500000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨37, true, (3261/15625)⟩, ⟨367, true, (51313/500000)⟩, ⟨267, true, (47027/500000)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (60167/500000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨149, true, (58013/500000)⟩, ⟨129, true, (12501/125000)⟩, ⟨478, true, (157179/500000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨359, true, (323407/1000000)⟩, ⟨259, true, (41327/125000)⟩, ⟨239, true, (331279/1000000)⟩, ⟨45, true, (159377/500000)⟩, ⟨24, true, (182403/500000)⟩, ⟨249, true, (69653/100000)⟩, ⟨35, true, (140103/200000)⟩, ⟨579, true, (18077/125000)⟩, ⟨346, true, (11403/100000)⟩, ⟨479, true, (51881/250000)⟩, ⟨457, true, (66377/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 52, 56, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 10, 85, 20, 83, 30, 63], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [15, 42, 86, 87, 61, 52], ⟨247, false, (71627/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [56, 10, 27, 87, 60, 25], ⟨357, false, (140769/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [45, 65, 85, 29, 37, 71, 70], ⟨457, true, (33349/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [57, 19, 28, 29, 93, 85, 37], ⟨237, true, (75049/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [3, 69, 27, 84, 37, 70, 43], ⟨569, true, (69971/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [55, 46, 82, 17, 86, 34], ⟨127, true, (10559/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 69, 29, 0, 43, 34, 11], ⟨479, true, (208841/1000000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (208841/1000000)⟩, ⟨127, true, (10559/100000)⟩, ⟨569, true, (69971/500000)⟩, ⟨237, true, (75049/500000)⟩, ⟨457, true, (33349/250000)⟩, ⟨357, false, (140769/250000)⟩, ⟨247, false, (71627/125000)⟩, ⟨179, true, (115051/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 27, 17, 47, 97, 43, 96], ⟨26, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 10, 18, 81, 46, 16], ⟨36, true, (248339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [56, 11, 19, 82, 68, 16], ⟨56, false, (477241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [57, 12, 20, 83, 86, 85], ⟨346, true, (57153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [58, 13, 21, 84, 17, 55], ⟨456, false, (101571/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [59, 14, 22, 85, 59], ⟨156, false, (494869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [60, 32, 85, 24, 19, 57], ⟨457, false, (33971/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 31, 36, 87, 88, 81, 44], ⟨468, true, (3239/25000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (3239/25000)⟩, ⟨457, false, (33971/125000)⟩, ⟨156, false, (494869/1000000)⟩, ⟨456, false, (101571/500000)⟩, ⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨36, true, (248339/1000000)⟩, ⟨26, true, (22813/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 78, 37, 87, 90, 35], ⟨147, true, (33339/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 79, 38, 88, 48, 80, 11], ⟨579, true, (73489/500000)⟩⟩, ⟨.polynomial 41, [100, 39], ⟨35, true, (175619/250000)⟩⟩, ⟨.polynomial 42, [83, 36], ⟨249, true, (43551/62500)⟩⟩, ⟨.polynomial 43, [36, 82], ⟨135, true, (701837/1000000)⟩⟩, ⟨.polynomial 65, [12, 108, 100], ⟨24, true, (46063/125000)⟩⟩, ⟨.polynomial 44, [12, 109, 10], ⟨34, true, (91129/200000)⟩⟩, ⟨.polynomial 45, [109, 108, 19], ⟨45, true, (79849/250000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (79849/250000)⟩, ⟨34, true, (91129/200000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (43551/62500)⟩, ⟨35, true, (175619/250000)⟩, ⟨579, true, (73489/500000)⟩, ⟨147, true, (33339/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (79849/250000)⟩, ⟨34, true, (91129/200000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (43551/62500)⟩, ⟨35, true, (175619/250000)⟩, ⟨579, true, (73489/500000)⟩, ⟨147, true, (33339/200000)⟩, ⟨468, true, (3239/25000)⟩, ⟨457, false, (33971/125000)⟩, ⟨156, false, (494869/1000000)⟩, ⟨456, false, (101571/500000)⟩, ⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (208841/1000000)⟩, ⟨127, true, (10559/100000)⟩, ⟨569, true, (69971/500000)⟩, ⟨237, true, (75049/500000)⟩, ⟨457, true, (33349/250000)⟩, ⟨357, false, (140769/250000)⟩, ⟨247, false, (71627/125000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨568, true, (529/5000)⟩, ⟨36, false, (123877/250000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨136, true, (144313/500000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨267, true, (47027/500000)⟩, ⟨358, true, (24473/250000)⟩, ⟨17, true, (12689/100000)⟩, ⟨149, true, (58013/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 31, 33, 37, 40, 42, 46, 47, 50, 51, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [77, 32, 7], ⟨14, true, (77317/200000)⟩⟩, ⟨.polynomial 66, [19, 68, 61], ⟨239, true, (168049/500000)⟩⟩, ⟨.polynomial 49, [70, 69, 8], ⟨259, true, (166489/500000)⟩⟩, ⟨.polynomial 67, [19, 33, 56], ⟨126, true, (73161/250000)⟩⟩, ⟨.polynomial 50, [67, 65, 21], ⟨359, true, (162971/500000)⟩⟩, ⟨.polynomial 51, [67, 65, 27], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 52, [61, 14, 58], ⟨478, true, (7889/25000)⟩⟩, ⟨.polynomial 53, [35, 30, 59], ⟨578, true, (300787/1000000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (300787/1000000)⟩, ⟨478, true, (7889/25000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨359, true, (162971/500000)⟩, ⟨126, true, (73161/250000)⟩, ⟨259, true, (166489/500000)⟩, ⟨239, true, (168049/500000)⟩, ⟨14, true, (77317/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [88, 39, 13, 80, 51], ⟨38, true, (98851/1000000)⟩⟩, ⟨.polynomial 7, [14, 35, 34, 72, 47], ⟨36, true, (49797/200000)⟩⟩, ⟨.polynomial 11, [89, 43, 84, 81, 58], ⟨129, true, (25011/250000)⟩⟩, ⟨.polynomial 12, [76, 65, 5, 70, 49], ⟨149, true, (116057/1000000)⟩⟩, ⟨.polynomial 55, [89, 41, 88, 19, 21], ⟨17, true, (12859/100000)⟩⟩, ⟨.polynomial 56, [90, 5, 89, 6, 22], ⟨78, true, (52729/250000)⟩⟩, ⟨.polynomial 57, [91, 20, 90, 29, 23], ⟨79, true, (60881/500000)⟩⟩, ⟨.polynomial 18, [6, 72, 90, 79, 62], ⟨358, true, (97923/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (97923/1000000)⟩, ⟨79, true, (60881/500000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨129, true, (25011/250000)⟩, ⟨36, true, (49797/200000)⟩, ⟨38, true, (98851/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 68, [12, 93, 69, 18, 32, 94, 64], ⟨267, true, (47349/500000)⟩⟩, ⟨.polynomial 72, [39, 19, 84, 16, 6, 94, 63], ⟨127, true, (26601/250000)⟩⟩, ⟨.polynomial 58, [44, 95, 71, 19, 80, 96, 66], ⟨367, true, (103409/1000000)⟩⟩, ⟨.polynomial 20, [22, 92, 45, 95, 82, 6, 29], ⟨37, true, (210301/1000000)⟩⟩, ⟨.polynomial 69, [73, 86, 75, 23, 27, 83, 40], ⟨146, true, (163849/1000000)⟩⟩, ⟨.polynomial 23, [26, 74, 84, 8, 48, 83, 45], ⟨157, true, (21003/100000)⟩⟩, ⟨.polynomial 25, [10, 5, 11, 77, 26, 75, 63], ⟨679, true, (97089/1000000)⟩⟩, ⟨.polynomial 26, [89, 76, 82, 4, 26, 78, 62], ⟨567, true, (102143/1000000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (102143/1000000)⟩, ⟨679, true, (97089/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨37, true, (210301/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨127, true, (26601/250000)⟩, ⟨267, true, (47349/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [8, 9, 99, 84, 15, 30, 73], ⟨789, true, (12977/125000)⟩⟩, ⟨.polynomial 60, [103, 38, 36], ⟨45, false, (587383/1000000)⟩⟩, ⟨.polynomial 30, [103, 11, 41], ⟨49, true, (423603/1000000)⟩⟩, ⟨.polynomial 31, [103, 100, 3], ⟨56, true, (288143/1000000)⟩⟩, ⟨.polynomial 61, [15, 101, 81], ⟨16, true, (31459/100000)⟩⟩, ⟨.polynomial 62, [70, 99, 8], ⟨126, false, (309823/500000)⟩⟩, ⟨.polynomial 73, [12, 13, 83], ⟨126, true, (147051/500000)⟩⟩, ⟨.polynomial 34, [94, 12, 7], ⟨357, true, (37319/125000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (37319/125000)⟩, ⟨126, true, (147051/500000)⟩, ⟨126, false, (309823/500000)⟩, ⟨16, true, (31459/100000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨49, true, (423603/1000000)⟩, ⟨45, false, (587383/1000000)⟩, ⟨789, true, (12977/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [94, 13, 85], ⟨136, true, (289409/1000000)⟩⟩, ⟨.polynomial 63, [9, 56, 85], ⟨578, true, (300943/1000000)⟩⟩, ⟨.polynomial 37, [5, 47], ⟨15, true, (16783/100000)⟩⟩, ⟨.polynomial 74, [28, 56], ⟨248, true, (34701/250000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (16783/100000)⟩⟩, ⟨.polynomial 40, [40], ⟨345, false, (298163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [89, 108, 116, 52, 11, 42], ⟨469, true, (37753/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [88, 102, 11, 29, 88], ⟨36, false, (61919/125000)⟩⟩]
def state30 : List Endpoint := [⟨36, false, (61919/125000)⟩, ⟨469, true, (37753/250000)⟩, ⟨345, false, (298163/1000000)⟩, ⟨13, true, (16783/100000)⟩, ⟨248, true, (34701/250000)⟩, ⟨15, true, (16783/100000)⟩, ⟨578, true, (300943/1000000)⟩, ⟨136, true, (289409/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨36, false, (61919/125000)⟩, ⟨469, true, (37753/250000)⟩, ⟨345, false, (298163/1000000)⟩, ⟨13, true, (16783/100000)⟩, ⟨248, true, (34701/250000)⟩, ⟨15, true, (16783/100000)⟩, ⟨578, true, (300943/1000000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨357, true, (37319/125000)⟩, ⟨126, true, (147051/500000)⟩, ⟨126, false, (309823/500000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨45, false, (587383/1000000)⟩, ⟨789, true, (12977/125000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (97089/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨37, true, (210301/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨127, true, (26601/250000)⟩, ⟨267, true, (47349/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨79, true, (60881/500000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨36, true, (49797/200000)⟩, ⟨478, true, (7889/25000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨359, true, (162971/500000)⟩, ⟨259, true, (166489/500000)⟩, ⟨239, true, (168049/500000)⟩, ⟨45, true, (79849/250000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (43551/62500)⟩, ⟨35, true, (175619/250000)⟩, ⟨579, true, (73489/500000)⟩, ⟨346, true, (57153/500000)⟩, ⟨457, true, (33349/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 37, 38, 40, 42, 43, 44, 45, 46, 52, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [56, 70, 11, 27, 3, 45], ⟨136, false, (59693/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [57, 71, 12, 28, 6, 36], ⟨156, true, (62133/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [58, 72, 13, 29, 84, 24], ⟨568, true, (26457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 11, 86, 21, 84, 32, 64], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [16, 44, 87, 88, 62, 53], ⟨247, false, (14307/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [57, 11, 29, 88, 61, 27], ⟨357, false, (140547/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [47, 66, 86, 31, 39, 72, 71], ⟨457, true, (133497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [58, 20, 30, 31, 94, 86, 39], ⟨237, true, (75749/500000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (75749/500000)⟩, ⟨457, true, (133497/1000000)⟩, ⟨357, false, (140547/250000)⟩, ⟨247, false, (14307/25000)⟩, ⟨179, true, (4603/40000)⟩, ⟨568, true, (26457/250000)⟩, ⟨156, true, (62133/250000)⟩, ⟨136, false, (59693/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [3, 70, 29, 85, 39, 71, 46], ⟨569, true, (14077/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 69, 30, 29, 45, 35, 10], ⟨479, true, (104611/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [56, 27, 17, 49, 97, 44, 96], ⟨26, true, (5749/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [56, 9, 18, 81, 48, 14], ⟨36, true, (249757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [57, 10, 19, 82, 68, 17], ⟨56, false, (238139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [58, 11, 20, 83, 86, 85], ⟨346, true, (7151/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [59, 12, 21, 84, 16, 56], ⟨456, false, (10137/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [60, 13, 22, 85, 60], ⟨156, false, (247043/500000)⟩⟩]
def state32 : List Endpoint := [⟨156, false, (247043/500000)⟩, ⟨456, false, (10137/50000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨36, true, (249757/1000000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (104611/500000)⟩, ⟨569, true, (14077/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [61, 32, 85, 24, 18, 58], ⟨457, false, (54331/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 31, 36, 87, 88, 81, 45], ⟨468, true, (129817/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 78, 37, 87, 90, 35], ⟨147, true, (167063/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 79, 38, 88, 49, 80, 10], ⟨579, true, (147667/1000000)⟩⟩, ⟨.polynomial 41, [100, 39], ⟨35, true, (703259/1000000)⟩⟩, ⟨.polynomial 42, [83, 36], ⟨249, true, (696939/1000000)⟩⟩, ⟨.polynomial 43, [36, 82], ⟨135, true, (701993/1000000)⟩⟩, ⟨.polynomial 65, [12, 108, 100], ⟨24, true, (23123/62500)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (696939/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨579, true, (147667/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩, ⟨457, false, (54331/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (696939/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨579, true, (147667/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩, ⟨457, false, (54331/200000)⟩, ⟨156, false, (247043/500000)⟩, ⟨456, false, (10137/50000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨36, true, (249757/1000000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (104611/500000)⟩, ⟨569, true, (14077/100000)⟩, ⟨237, true, (75749/500000)⟩, ⟨457, true, (133497/1000000)⟩, ⟨357, false, (140547/250000)⟩, ⟨247, false, (14307/25000)⟩, ⟨179, true, (4603/40000)⟩, ⟨568, true, (26457/250000)⟩, ⟨36, false, (61919/125000)⟩, ⟨13, true, (16783/100000)⟩, ⟨248, true, (34701/250000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨126, true, (147051/500000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨127, true, (26601/250000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨17, true, (12859/100000)⟩, ⟨149, true, (116057/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 31, 33, 35, 38, 40, 44, 46, 49, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [12, 76, 10], ⟨34, true, (457173/1000000)⟩⟩, ⟨.polynomial 46, [76, 33, 6], ⟨14, true, (388653/1000000)⟩⟩, ⟨.polynomial 66, [18, 67, 60], ⟨239, true, (168749/500000)⟩⟩, ⟨.polynomial 49, [69, 68, 7], ⟨259, true, (333667/1000000)⟩⟩, ⟨.polynomial 50, [65, 63, 19], ⟨359, true, (32677/100000)⟩⟩, ⟨.polynomial 51, [65, 63, 25], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 52, [60, 12, 57], ⟨478, true, (315817/1000000)⟩⟩, ⟨.polynomial 53, [35, 28, 58], ⟨578, true, (300971/1000000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (300971/1000000)⟩, ⟨478, true, (315817/1000000)⟩, ⟨139, true, (12043/40000)⟩, ⟨359, true, (32677/100000)⟩, ⟨259, true, (333667/1000000)⟩, ⟨239, true, (168749/500000)⟩, ⟨14, true, (388653/1000000)⟩, ⟨34, true, (457173/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [78, 10, 5, 32, 47], ⟨234, true, (25479/200000)⟩⟩, ⟨.polynomial 6, [87, 40, 12, 79, 51], ⟨38, true, (12369/125000)⟩⟩, ⟨.polynomial 7, [13, 35, 33, 71, 47], ⟨36, true, (7813/31250)⟩⟩, ⟨.polynomial 11, [88, 44, 83, 80, 58], ⟨129, true, (6253/62500)⟩⟩, ⟨.polynomial 12, [75, 65, 6, 69, 49], ⟨149, true, (5803/50000)⟩⟩, ⟨.polynomial 54, [62, 22, 89, 80, 40], ⟨246, false, (158351/500000)⟩⟩, ⟨.polynomial 55, [89, 43, 88, 19, 21], ⟨17, true, (16137/125000)⟩⟩, ⟨.polynomial 56, [90, 7, 89, 8, 22], ⟨78, true, (105577/500000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (105577/500000)⟩, ⟨17, true, (16137/125000)⟩, ⟨246, false, (158351/500000)⟩, ⟨149, true, (5803/50000)⟩, ⟨129, true, (6253/62500)⟩, ⟨36, true, (7813/31250)⟩, ⟨38, true, (12369/125000)⟩, ⟨234, true, (25479/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [91, 20, 90, 30, 23], ⟨79, true, (122179/1000000)⟩⟩, ⟨.polynomial 18, [7, 73, 90, 79, 63], ⟨358, true, (19587/200000)⟩⟩, ⟨.polynomial 68, [44, 93, 70, 18, 48, 94, 65], ⟨267, true, (95159/1000000)⟩⟩, ⟨.polynomial 72, [39, 19, 84, 17, 7, 94, 64], ⟨127, true, (106853/1000000)⟩⟩, ⟨.polynomial 58, [45, 95, 72, 19, 80, 96, 67], ⟨367, true, (20739/200000)⟩⟩, ⟨.polynomial 20, [22, 92, 46, 95, 82, 6, 29], ⟨37, true, (210907/1000000)⟩⟩, ⟨.polynomial 69, [74, 86, 76, 23, 27, 83, 40], ⟨146, true, (82097/500000)⟩⟩, ⟨.polynomial 23, [26, 75, 84, 8, 50, 83, 45], ⟨157, true, (3287/15625)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨37, true, (210907/1000000)⟩, ⟨367, true, (20739/200000)⟩, ⟨127, true, (106853/1000000)⟩, ⟨267, true, (95159/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨79, true, (122179/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 25, [11, 5, 12, 78, 26, 76, 64], ⟨679, true, (24291/250000)⟩⟩, ⟨.polynomial 26, [89, 77, 82, 4, 26, 79, 63], ⟨567, true, (511/5000)⟩⟩, ⟨.polynomial 70, [8, 9, 99, 84, 16, 30, 74], ⟨789, true, (103959/1000000)⟩⟩, ⟨.polynomial 60, [103, 38, 36], ⟨45, false, (293009/500000)⟩⟩, ⟨.polynomial 30, [103, 11, 42], ⟨49, true, (424401/1000000)⟩⟩, ⟨.polynomial 31, [103, 100, 3], ⟨56, true, (1441/5000)⟩⟩, ⟨.polynomial 61, [15, 101, 82], ⟨16, true, (39387/125000)⟩⟩, ⟨.polynomial 62, [71, 99, 8], ⟨126, false, (619301/1000000)⟩⟩]
def state37 : List Endpoint := [⟨126, false, (619301/1000000)⟩, ⟨16, true, (39387/125000)⟩, ⟨56, true, (1441/5000)⟩, ⟨49, true, (424401/1000000)⟩, ⟨45, false, (293009/500000)⟩, ⟨789, true, (103959/1000000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (24291/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 73, [12, 13, 84], ⟨126, true, (73753/250000)⟩⟩, ⟨.polynomial 34, [94, 12, 7], ⟨357, true, (59779/200000)⟩⟩, ⟨.polynomial 36, [94, 13, 86], ⟨136, true, (57939/200000)⟩⟩, ⟨.polynomial 63, [9, 56, 86], ⟨578, true, (75257/250000)⟩⟩, ⟨.polynomial 37, [5, 47], ⟨15, true, (42099/250000)⟩⟩, ⟨.polynomial 74, [30, 56], ⟨248, true, (17393/125000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (42099/250000)⟩⟩, ⟨.polynomial 40, [40], ⟨345, false, (298007/1000000)⟩⟩]
def state38 : List Endpoint := [⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨248, true, (17393/125000)⟩, ⟨15, true, (42099/250000)⟩, ⟨578, true, (75257/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨126, true, (73753/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨248, true, (17393/125000)⟩, ⟨15, true, (42099/250000)⟩, ⟨578, true, (75257/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨126, true, (73753/250000)⟩, ⟨126, false, (619301/1000000)⟩, ⟨56, true, (1441/5000)⟩, ⟨49, true, (424401/1000000)⟩, ⟨45, false, (293009/500000)⟩, ⟨789, true, (103959/1000000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (24291/250000)⟩, ⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨37, true, (210907/1000000)⟩, ⟨367, true, (20739/200000)⟩, ⟨127, true, (106853/1000000)⟩, ⟨267, true, (95159/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨79, true, (122179/1000000)⟩, ⟨78, true, (105577/500000)⟩, ⟨17, true, (16137/125000)⟩, ⟨246, false, (158351/500000)⟩, ⟨149, true, (5803/50000)⟩, ⟨129, true, (6253/62500)⟩, ⟨36, true, (7813/31250)⟩, ⟨234, true, (25479/200000)⟩, ⟨478, true, (315817/1000000)⟩, ⟨139, true, (12043/40000)⟩, ⟨359, true, (32677/100000)⟩, ⟨259, true, (333667/1000000)⟩, ⟨239, true, (168749/500000)⟩, ⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (696939/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨579, true, (147667/1000000)⟩, ⟨346, true, (7151/62500)⟩, ⟨26, true, (5749/31250)⟩, ⟨457, true, (133497/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (79879062389731/125500000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 50, 53, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [59, 77, 84, 41, 10, 37], ⟨469, true, (151137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [58, 71, 10, 29, 58], ⟨36, false, (99059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [59, 72, 11, 30, 3, 48], ⟨136, false, (477427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [60, 73, 12, 31, 6, 39], ⟨156, true, (248689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [61, 74, 13, 32, 85, 25], ⟨568, true, (52919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 11, 87, 22, 85, 36, 67], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [17, 48, 88, 89, 65, 56], ⟨247, false, (286003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [60, 11, 30, 89, 64, 28], ⟨357, false, (561949/1000000)⟩⟩]
def state39 : List Endpoint := [⟨357, false, (561949/1000000)⟩, ⟨247, false, (286003/500000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨156, true, (248689/1000000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩, ⟨469, true, (151137/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 20, 30, 31, 94, 86, 42], ⟨237, true, (151901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [2, 72, 29, 86, 42, 73, 48], ⟨569, true, (141017/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 71, 30, 29, 47, 36, 9], ⟨479, true, (104671/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 27, 16, 51, 97, 46, 96], ⟨26, true, (92271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 8, 17, 82, 50, 13], ⟨36, true, (50061/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [59, 9, 18, 83, 70, 16], ⟨56, false, (118983/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [60, 10, 19, 84, 87, 86], ⟨346, true, (114457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [61, 11, 20, 85, 15, 58], ⟨456, false, (40519/200000)⟩⟩]
def state40 : List Endpoint := [⟨456, false, (40519/200000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨56, false, (118983/250000)⟩, ⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (104671/500000)⟩, ⟨569, true, (141017/1000000)⟩, ⟨237, true, (151901/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [62, 31, 85, 22, 16, 59], ⟨457, false, (135807/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 30, 35, 87, 88, 82, 47], ⟨468, true, (1039/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [15, 79, 36, 87, 47, 67, 43], ⟨247, false, (571899/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 80, 37, 88, 91, 35], ⟨147, true, (167171/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 81, 38, 89, 52, 82, 10], ⟨579, true, (14789/100000)⟩⟩, ⟨.polynomial 41, [100, 39], ⟨35, true, (140709/200000)⟩⟩, ⟨.polynomial 42, [85, 36], ⟨249, true, (348507/500000)⟩⟩, ⟨.polynomial 43, [36, 84], ⟨135, true, (14041/20000)⟩⟩]
def state41 : List Endpoint := [⟨135, true, (14041/20000)⟩, ⟨249, true, (348507/500000)⟩, ⟨35, true, (140709/200000)⟩, ⟨579, true, (14789/100000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨247, false, (571899/1000000)⟩, ⟨468, true, (1039/8000)⟩, ⟨457, false, (135807/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨135, true, (14041/20000)⟩, ⟨249, true, (348507/500000)⟩, ⟨35, true, (140709/200000)⟩, ⟨579, true, (14789/100000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨247, false, (571899/1000000)⟩, ⟨468, true, (1039/8000)⟩, ⟨457, false, (135807/500000)⟩, ⟨456, false, (40519/200000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨56, false, (118983/250000)⟩, ⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (104671/500000)⟩, ⟨569, true, (141017/1000000)⟩, ⟨237, true, (151901/1000000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨36, false, (99059/200000)⟩, ⟨13, true, (42099/250000)⟩, ⟨248, true, (17393/125000)⟩, ⟨136, true, (57939/200000)⟩, ⟨126, true, (73753/250000)⟩, ⟨56, true, (1441/5000)⟩, ⟨567, true, (511/5000)⟩, ⟨157, true, (3287/15625)⟩, ⟨127, true, (106853/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨17, true, (16137/125000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 25, 26, 29, 31, 33, 37, 39, 43, 45, 48, 51, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 65, [12, 70, 64], ⟨24, true, (185271/500000)⟩⟩, ⟨.polynomial 44, [12, 71, 10], ⟨34, true, (228881/500000)⟩⟩, ⟨.polynomial 46, [71, 31, 6], ⟨14, true, (389267/1000000)⟩⟩, ⟨.polynomial 66, [18, 64, 57], ⟨239, true, (337901/1000000)⟩⟩, ⟨.polynomial 49, [66, 65, 7], ⟨259, true, (33389/100000)⟩⟩, ⟨.polynomial 50, [62, 60, 19], ⟨359, true, (327017/1000000)⟩⟩, ⟨.polynomial 51, [62, 60, 23], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 52, [57, 13, 54], ⟨478, true, (2527/8000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (2527/8000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨359, true, (327017/1000000)⟩, ⟨259, true, (33389/100000)⟩, ⟨239, true, (337901/1000000)⟩, ⟨14, true, (389267/1000000)⟩, ⟨34, true, (228881/500000)⟩, ⟨24, true, (185271/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [33, 26, 55], ⟨578, true, (150519/500000)⟩⟩, ⟨.polynomial 75, [74, 10, 5, 30, 45], ⟨234, true, (63799/500000)⟩⟩, ⟨.polynomial 6, [82, 38, 12, 75, 48], ⟨38, true, (98989/1000000)⟩⟩, ⟨.polynomial 7, [13, 33, 31, 68, 45], ⟨36, true, (313/1250)⟩⟩, ⟨.polynomial 12, [71, 61, 5, 65, 46], ⟨149, true, (116061/1000000)⟩⟩, ⟨.polynomial 54, [58, 21, 83, 76, 37], ⟨246, false, (316391/1000000)⟩⟩, ⟨.polynomial 55, [83, 40, 82, 18, 21], ⟨17, true, (32317/250000)⟩⟩, ⟨.polynomial 56, [84, 6, 83, 7, 22], ⟨78, true, (211229/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (211229/1000000)⟩, ⟨17, true, (32317/250000)⟩, ⟨246, false, (316391/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨36, true, (313/1250)⟩, ⟨38, true, (98989/1000000)⟩, ⟨234, true, (63799/500000)⟩, ⟨578, true, (150519/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [85, 19, 84, 29, 23], ⟨79, true, (24463/200000)⟩⟩, ⟨.polynomial 18, [6, 69, 84, 75, 59], ⟨358, true, (4897/50000)⟩⟩, ⟨.polynomial 68, [41, 87, 66, 17, 45, 88, 61], ⟨267, true, (47699/500000)⟩⟩, ⟨.polynomial 72, [36, 18, 80, 16, 49, 88, 60], ⟨127, true, (26751/250000)⟩⟩, ⟨.polynomial 58, [42, 89, 68, 18, 76, 90, 63], ⟨367, true, (103803/1000000)⟩⟩, ⟨.polynomial 69, [69, 81, 71, 21, 25, 78, 37], ⟨146, true, (164291/1000000)⟩⟩, ⟨.polynomial 23, [24, 70, 79, 7, 46, 78, 41], ⟨157, true, (210489/1000000)⟩⟩, ⟨.polynomial 25, [10, 4, 53, 73, 24, 71, 60], ⟨679, true, (24301/250000)⟩⟩]
def state44 : List Endpoint := [⟨679, true, (24301/250000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨127, true, (26751/250000)⟩, ⟨267, true, (47699/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨79, true, (24463/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [84, 72, 77, 3, 24, 74, 59], ⟨567, true, (51111/500000)⟩⟩, ⟨.polynomial 70, [7, 8, 92, 79, 14, 28, 69], ⟨789, true, (52003/500000)⟩⟩, ⟨.polynomial 30, [95, 9, 39], ⟨49, true, (424657/1000000)⟩⟩, ⟨.polynomial 31, [95, 93, 2], ⟨56, true, (144111/500000)⟩⟩, ⟨.polynomial 61, [13, 94, 76], ⟨16, true, (78817/250000)⟩⟩, ⟨.polynomial 62, [66, 93, 7], ⟨126, false, (154801/250000)⟩⟩, ⟨.polynomial 73, [10, 11, 78], ⟨126, true, (147701/500000)⟩⟩, ⟨.polynomial 34, [88, 10, 6], ⟨357, true, (11961/40000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (11961/40000)⟩, ⟨126, true, (147701/500000)⟩, ⟨126, false, (154801/250000)⟩, ⟨16, true, (78817/250000)⟩, ⟨56, true, (144111/500000)⟩, ⟨49, true, (424657/1000000)⟩, ⟨789, true, (52003/500000)⟩, ⟨567, true, (51111/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [88, 11, 80], ⟨136, true, (289803/1000000)⟩⟩, ⟨.polynomial 63, [8, 51, 80], ⟨578, true, (15053/50000)⟩⟩, ⟨.polynomial 37, [5, 44], ⟨15, true, (33719/200000)⟩⟩, ⟨.polynomial 74, [27, 40], ⟨248, true, (139287/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (33719/200000)⟩⟩, ⟨.polynomial 40, [37], ⟨345, false, (5959/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [84, 102, 108, 50, 11, 39], ⟨469, true, (151181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [83, 96, 11, 27, 83], ⟨36, false, (495273/1000000)⟩⟩]
def state46 : List Endpoint := [⟨36, false, (495273/1000000)⟩, ⟨469, true, (151181/1000000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨248, true, (139287/1000000)⟩, ⟨15, true, (33719/200000)⟩, ⟨578, true, (15053/50000)⟩, ⟨136, true, (289803/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [84, 97, 12, 28, 3, 74], ⟨136, false, (59673/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [85, 98, 13, 29, 6, 41], ⟨156, true, (248747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [86, 99, 14, 30, 109, 24], ⟨568, true, (52921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [83, 9, 27, 111, 87, 25], ⟨357, false, (280937/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [83, 18, 27, 28, 116, 109, 40], ⟨237, true, (152019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [50, 95, 26, 109, 40, 96, 48], ⟨569, true, (70549/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 94, 27, 26, 47, 33, 7], ⟨479, true, (41877/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [82, 25, 14, 56, 119, 46, 118], ⟨26, true, (92383/500000)⟩⟩]
def state47 : List Endpoint := [⟨26, true, (92383/500000)⟩, ⟨479, true, (41877/200000)⟩, ⟨569, true, (70549/500000)⟩, ⟨237, true, (152019/1000000)⟩, ⟨357, false, (280937/500000)⟩, ⟨568, true, (52921/500000)⟩, ⟨156, true, (248747/1000000)⟩, ⟨136, false, (59673/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨26, true, (92383/500000)⟩, ⟨479, true, (41877/200000)⟩, ⟨569, true, (70549/500000)⟩, ⟨237, true, (152019/1000000)⟩, ⟨357, false, (280937/500000)⟩, ⟨568, true, (52921/500000)⟩, ⟨156, true, (248747/1000000)⟩, ⟨136, false, (59673/125000)⟩, ⟨36, false, (495273/1000000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨248, true, (139287/1000000)⟩, ⟨15, true, (33719/200000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨357, true, (11961/40000)⟩, ⟨126, true, (147701/500000)⟩, ⟨56, true, (144111/500000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (24301/250000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨127, true, (26751/250000)⟩, ⟨358, true, (4897/50000)⟩, ⟨17, true, (32317/250000)⟩, ⟨246, false, (316391/1000000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨234, true, (63799/500000)⟩, ⟨478, true, (2527/8000)⟩, ⟨359, true, (327017/1000000)⟩, ⟨35, true, (140709/200000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨26, false, (246385334543/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 20, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 38, 40, 42, 50, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 6, 13, 59, 30, 10], ⟨36, true, (62627/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [37, 7, 14, 60, 47, 13], ⟨56, false, (475803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [38, 8, 15, 61, 64, 63], ⟨346, true, (14309/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [39, 9, 16, 62, 12, 36], ⟨456, false, (10127/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [40, 23, 62, 18, 13, 37], ⟨457, false, (271599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 22, 26, 64, 65, 59, 33], ⟨468, true, (129889/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [13, 56, 27, 64, 33, 45, 31], ⟨247, false, (571771/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 57, 28, 65, 68, 27], ⟨147, true, (33441/200000)⟩⟩]
def state48 : List Endpoint := [⟨147, true, (33441/200000)⟩, ⟨247, false, (571771/1000000)⟩, ⟨468, true, (129889/1000000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨456, false, (10127/50000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨36, true, (62627/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 58, 29, 66, 37, 59, 10], ⟨579, true, (147959/1000000)⟩⟩, ⟨.polynomial 41, [77, 30], ⟨35, true, (703653/1000000)⟩⟩, ⟨.polynomial 42, [62, 28], ⟨249, true, (348527/500000)⟩⟩, ⟨.polynomial 43, [28, 61], ⟨135, true, (87759/125000)⟩⟩, ⟨.polynomial 65, [12, 84, 78], ⟨24, true, (185383/500000)⟩⟩, ⟨.polynomial 44, [12, 85, 10], ⟨34, true, (22899/50000)⟩⟩, ⟨.polynomial 46, [85, 38, 6], ⟨14, true, (389473/1000000)⟩⟩, ⟨.polynomial 66, [18, 78, 71], ⟨239, true, (338019/1000000)⟩⟩]
def state49 : List Endpoint := [⟨239, true, (338019/1000000)⟩, ⟨14, true, (389473/1000000)⟩, ⟨34, true, (22899/50000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩, ⟨249, true, (348527/500000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨579, true, (147959/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [80, 79, 7], ⟨259, true, (333959/1000000)⟩⟩, ⟨.polynomial 50, [76, 74, 19], ⟨359, true, (163549/500000)⟩⟩, ⟨.polynomial 52, [70, 12, 67], ⟨478, true, (315889/1000000)⟩⟩, ⟨.polynomial 53, [36, 24, 68], ⟨578, true, (37633/125000)⟩⟩, ⟨.polynomial 75, [87, 9, 4, 31, 58], ⟨234, true, (31919/250000)⟩⟩, ⟨.polynomial 6, [95, 44, 11, 88, 61], ⟨38, true, (99003/1000000)⟩⟩, ⟨.polynomial 7, [12, 35, 32, 81, 58], ⟨36, true, (250543/1000000)⟩⟩, ⟨.polynomial 54, [70, 19, 95, 88, 39], ⟨246, false, (316273/1000000)⟩⟩]
def state50 : List Endpoint := [⟨246, false, (316273/1000000)⟩, ⟨36, true, (250543/1000000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨234, true, (31919/250000)⟩, ⟨578, true, (37633/125000)⟩, ⟨478, true, (315889/1000000)⟩, ⟨359, true, (163549/500000)⟩, ⟨259, true, (333959/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [95, 43, 94, 16, 19], ⟨17, true, (8083/62500)⟩⟩, ⟨.polynomial 56, [96, 5, 95, 6, 20], ⟨78, true, (105627/500000)⟩⟩, ⟨.polynomial 57, [97, 17, 96, 27, 21], ⟨79, true, (3059/25000)⟩⟩, ⟨.polynomial 18, [5, 81, 96, 87, 71], ⟨358, true, (48971/500000)⟩⟩, ⟨.polynomial 68, [43, 99, 78, 15, 50, 100, 73], ⟨267, true, (23873/250000)⟩⟩, ⟨.polynomial 72, [60, 16, 92, 14, 61, 100, 72], ⟨127, true, (53529/500000)⟩⟩, ⟨.polynomial 58, [43, 101, 80, 16, 88, 102, 75], ⟨367, true, (103843/1000000)⟩⟩, ⟨.polynomial 69, [81, 93, 83, 19, 23, 90, 35], ⟨146, true, (82161/500000)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨127, true, (53529/500000)⟩, ⟨267, true, (23873/250000)⟩, ⟨358, true, (48971/500000)⟩, ⟨79, true, (3059/25000)⟩, ⟨78, true, (105627/500000)⟩, ⟨17, true, (8083/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨127, true, (53529/500000)⟩, ⟨267, true, (23873/250000)⟩, ⟨358, true, (48971/500000)⟩, ⟨79, true, (3059/25000)⟩, ⟨78, true, (105627/500000)⟩, ⟨17, true, (8083/62500)⟩, ⟨246, false, (316273/1000000)⟩, ⟨36, true, (250543/1000000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨234, true, (31919/250000)⟩, ⟨478, true, (315889/1000000)⟩, ⟨359, true, (163549/500000)⟩, ⟨259, true, (333959/1000000)⟩, ⟨239, true, (338019/1000000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩, ⟨249, true, (348527/500000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨579, true, (147959/1000000)⟩, ⟨247, false, (571771/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨26, true, (92383/500000)⟩, ⟨479, true, (41877/200000)⟩, ⟨568, true, (52921/500000)⟩, ⟨36, false, (495273/1000000)⟩, ⟨56, true, (144111/500000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 29, 30, 32, 33, 37, 40, 48, 58, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [19, 47, 56, 7, 28, 55, 27], ⟨157, true, (105267/500000)⟩⟩, ⟨.polynomial 25, [30, 4, 32, 50, 19, 48, 38], ⟨679, true, (4861/50000)⟩⟩, ⟨.polynomial 26, [61, 49, 54, 3, 19, 51, 38], ⟨567, true, (102229/1000000)⟩⟩, ⟨.polynomial 70, [7, 8, 68, 56, 13, 23, 47], ⟨789, true, (104021/1000000)⟩⟩, ⟨.polynomial 30, [71, 9, 29], ⟨49, true, (84949/200000)⟩⟩, ⟨.polynomial 31, [71, 69, 2], ⟨56, true, (288229/1000000)⟩⟩, ⟨.polynomial 61, [13, 70, 53], ⟨16, true, (4927/15625)⟩⟩, ⟨.polynomial 62, [44, 69, 7], ⟨126, false, (619173/1000000)⟩⟩]
def state52 : List Endpoint := [⟨126, false, (619173/1000000)⟩, ⟨16, true, (4927/15625)⟩, ⟨56, true, (288229/1000000)⟩, ⟨49, true, (84949/200000)⟩, ⟨789, true, (104021/1000000)⟩, ⟨567, true, (102229/1000000)⟩, ⟨679, true, (4861/50000)⟩, ⟨157, true, (105267/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 73, [10, 11, 55], ⟨126, true, (5911/20000)⟩⟩, ⟨.polynomial 34, [65, 10, 6], ⟨357, true, (4673/15625)⟩⟩, ⟨.polynomial 36, [65, 11, 57], ⟨136, true, (289843/1000000)⟩⟩, ⟨.polynomial 63, [8, 37, 57], ⟨578, true, (301071/1000000)⟩⟩, ⟨.polynomial 37, [5, 35], ⟨15, true, (168667/1000000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (168667/1000000)⟩⟩, ⟨.polynomial 40, [31], ⟨345, false, (37241/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 77, 83, 39, 10, 33], ⟨469, true, (75599/500000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (75599/500000)⟩, ⟨345, false, (37241/125000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨15, true, (168667/1000000)⟩, ⟨578, true, (301071/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨357, true, (4673/15625)⟩, ⟨126, true, (5911/20000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [60, 72, 10, 25, 60], ⟨36, false, (247633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [61, 73, 11, 26, 3, 52], ⟨136, false, (477369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [62, 74, 12, 27, 5, 35], ⟨156, true, (248767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [63, 75, 13, 28, 84, 23], ⟨568, true, (26461/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [60, 8, 26, 86, 64, 24], ⟨357, false, (70231/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 17, 26, 27, 91, 84, 36], ⟨237, true, (76027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [43, 71, 25, 84, 36, 72, 42], ⟨569, true, (141131/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 70, 26, 25, 41, 52, 7], ⟨479, true, (209401/1000000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (209401/1000000)⟩, ⟨569, true, (141131/1000000)⟩, ⟨237, true, (76027/500000)⟩, ⟨357, false, (70231/125000)⟩, ⟨568, true, (26461/250000)⟩, ⟨156, true, (248767/1000000)⟩, ⟨136, false, (477369/1000000)⟩, ⟨36, false, (247633/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 24, 13, 46, 94, 40, 93], ⟨26, true, (46213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 6, 14, 81, 44, 11], ⟨36, true, (250583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [61, 7, 15, 82, 70, 13], ⟨56, false, (95151/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [62, 8, 16, 83, 86, 85], ⟨346, true, (57239/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [63, 27, 83, 18, 13, 60], ⟨457, false, (135797/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 26, 30, 85, 86, 80, 41], ⟨468, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [12, 77, 31, 85, 41, 67, 38], ⟨247, false, (571723/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 78, 32, 86, 89, 31], ⟨147, true, (10451/62500)⟩⟩]
def state55 : List Endpoint := [⟨147, true, (10451/62500)⟩, ⟨247, false, (571723/1000000)⟩, ⟨468, true, (129893/1000000)⟩, ⟨457, false, (135797/500000)⟩, ⟨346, true, (57239/500000)⟩, ⟨56, false, (95151/200000)⟩, ⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨147, true, (10451/62500)⟩, ⟨247, false, (571723/1000000)⟩, ⟨468, true, (129893/1000000)⟩, ⟨457, false, (135797/500000)⟩, ⟨346, true, (57239/500000)⟩, ⟨56, false, (95151/200000)⟩, ⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩, ⟨479, true, (209401/1000000)⟩, ⟨569, true, (141131/1000000)⟩, ⟨237, true, (76027/500000)⟩, ⟨357, false, (70231/125000)⟩, ⟨568, true, (26461/250000)⟩, ⟨136, false, (477369/1000000)⟩, ⟨36, false, (247633/500000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨126, true, (5911/20000)⟩, ⟨56, true, (288229/1000000)⟩, ⟨567, true, (102229/1000000)⟩, ⟨679, true, (4861/50000)⟩, ⟨157, true, (105267/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨127, true, (53529/500000)⟩, ⟨358, true, (48971/500000)⟩, ⟨17, true, (8083/62500)⟩, ⟨359, true, (163549/500000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25949301077/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 21, 23, 26, 29, 30, 31, 33, 34, 36, 39, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 45, 22, 53, 26, 46, 9], ⟨579, true, (147983/1000000)⟩⟩, ⟨.polynomial 41, [63, 23], ⟨35, true, (703693/1000000)⟩⟩, ⟨.polynomial 42, [49, 22], ⟨249, true, (69707/100000)⟩⟩, ⟨.polynomial 43, [22, 48], ⟨135, true, (702079/1000000)⟩⟩, ⟨.polynomial 65, [11, 70, 64], ⟨24, true, (92713/250000)⟩⟩, ⟨.polynomial 44, [11, 71, 9], ⟨34, true, (458061/1000000)⟩⟩, ⟨.polynomial 46, [71, 31, 6], ⟨14, true, (48693/125000)⟩⟩, ⟨.polynomial 66, [17, 65, 58], ⟨239, true, (169027/500000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (169027/500000)⟩, ⟨14, true, (48693/125000)⟩, ⟨34, true, (458061/1000000)⟩, ⟨24, true, (92713/250000)⟩, ⟨135, true, (702079/1000000)⟩, ⟨249, true, (69707/100000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨579, true, (147983/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [67, 66, 7], ⟨259, true, (333983/1000000)⟩⟩, ⟨.polynomial 50, [63, 61, 18], ⟨359, true, (327131/1000000)⟩⟩, ⟨.polynomial 52, [57, 12, 54], ⟨478, true, (315893/1000000)⟩⟩, ⟨.polynomial 53, [30, 23, 55], ⟨578, true, (301073/1000000)⟩⟩, ⟨.polynomial 6, [80, 36, 10, 73, 48], ⟨38, true, (1547/15625)⟩⟩, ⟨.polynomial 7, [11, 29, 28, 67, 46], ⟨36, true, (62649/250000)⟩⟩, ⟨.polynomial 55, [79, 35, 78, 14, 17], ⟨17, true, (2587/20000)⟩⟩, ⟨.polynomial 56, [80, 3, 79, 4, 18], ⟨78, true, (211263/1000000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (211263/1000000)⟩, ⟨17, true, (2587/20000)⟩, ⟨36, true, (62649/250000)⟩, ⟨38, true, (1547/15625)⟩, ⟨578, true, (301073/1000000)⟩, ⟨478, true, (315893/1000000)⟩, ⟨359, true, (327131/1000000)⟩, ⟨259, true, (333983/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 57, [81, 15, 80, 24, 19], ⟨79, true, (15297/125000)⟩⟩, ⟨.polynomial 68, [34, 82, 62, 12, 40, 83, 58], ⟨267, true, (11941/125000)⟩⟩, ⟨.polynomial 72, [46, 13, 76, 11, 47, 83, 57], ⟨127, true, (53539/500000)⟩⟩, ⟨.polynomial 58, [35, 84, 64, 13, 72, 85, 60], ⟨367, true, (51929/500000)⟩⟩, ⟨.polynomial 69, [65, 77, 67, 16, 20, 74, 31], ⟨146, true, (164333/1000000)⟩⟩, ⟨.polynomial 23, [19, 66, 75, 6, 39, 74, 35], ⟨157, true, (4211/20000)⟩⟩, ⟨.polynomial 25, [49, 4, 51, 69, 19, 67, 57], ⟨679, true, (97227/1000000)⟩⟩, ⟨.polynomial 26, [80, 68, 73, 3, 19, 70, 57], ⟨567, true, (12779/125000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (12779/125000)⟩, ⟨679, true, (97227/1000000)⟩, ⟨157, true, (4211/20000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨367, true, (51929/500000)⟩, ⟨127, true, (53539/500000)⟩, ⟨267, true, (11941/125000)⟩, ⟨79, true, (15297/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 70, [48, 7, 87, 75, 11, 23, 66], ⟨789, true, (104027/1000000)⟩⟩, ⟨.polynomial 30, [90, 8, 33], ⟨49, true, (424777/1000000)⟩⟩, ⟨.polynomial 31, [90, 88, 2], ⟨56, true, (36029/125000)⟩⟩, ⟨.polynomial 61, [12, 89, 72], ⟨16, true, (6307/20000)⟩⟩, ⟨.polynomial 62, [63, 88, 7], ⟨126, false, (309581/500000)⟩⟩, ⟨.polynomial 73, [10, 11, 74], ⟨126, true, (147803/500000)⟩⟩, ⟨.polynomial 34, [84, 10, 6], ⟨357, true, (29909/100000)⟩⟩, ⟨.polynomial 36, [84, 11, 76], ⟨136, true, (144929/500000)⟩⟩]
def state59 : List Endpoint := [⟨136, true, (144929/500000)⟩, ⟨357, true, (29909/100000)⟩, ⟨126, true, (147803/500000)⟩, ⟨126, false, (309581/500000)⟩, ⟨16, true, (6307/20000)⟩, ⟨56, true, (36029/125000)⟩, ⟨49, true, (424777/1000000)⟩, ⟨789, true, (104027/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [8, 44, 76], ⟨578, true, (75269/250000)⟩⟩, ⟨.polynomial 37, [5, 38], ⟨15, true, (168693/1000000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (168693/1000000)⟩⟩, ⟨.polynomial 40, [31], ⟨345, false, (297921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [79, 96, 102, 43, 10, 33], ⟨469, true, (30241/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [79, 91, 10, 23, 2, 70], ⟨136, false, (477363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [80, 92, 11, 24, 4, 34], ⟨156, true, (9951/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [77, 6, 23, 103, 81, 63], ⟨357, false, (561839/1000000)⟩⟩]
def state60 : List Endpoint := [⟨357, false, (561839/1000000)⟩, ⟨156, true, (9951/40000)⟩, ⟨136, false, (477363/1000000)⟩, ⟨469, true, (30241/200000)⟩, ⟨345, false, (297921/1000000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨15, true, (168693/1000000)⟩, ⟨578, true, (75269/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨357, false, (561839/1000000)⟩, ⟨156, true, (9951/40000)⟩, ⟨136, false, (477363/1000000)⟩, ⟨469, true, (30241/200000)⟩, ⟨345, false, (297921/1000000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨578, true, (75269/250000)⟩, ⟨136, true, (144929/500000)⟩, ⟨357, true, (29909/100000)⟩, ⟨126, true, (147803/500000)⟩, ⟨126, false, (309581/500000)⟩, ⟨789, true, (104027/1000000)⟩, ⟨567, true, (12779/125000)⟩, ⟨679, true, (97227/1000000)⟩, ⟨157, true, (4211/20000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨367, true, (51929/500000)⟩, ⟨127, true, (53539/500000)⟩, ⟨267, true, (11941/125000)⟩, ⟨79, true, (15297/125000)⟩, ⟨78, true, (211263/1000000)⟩, ⟨478, true, (315893/1000000)⟩, ⟨359, true, (327131/1000000)⟩, ⟨259, true, (333983/1000000)⟩, ⟨239, true, (169027/500000)⟩, ⟨24, true, (92713/250000)⟩, ⟨249, true, (69707/100000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨579, true, (147983/1000000)⟩, ⟨247, false, (571723/1000000)⟩, ⟨346, true, (57239/500000)⟩, ⟨358, true, (48971/500000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 35, 37, 38, 39, 41, 44, 64, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [41, 11, 19, 20, 67, 60, 24], ⟨237, true, (30413/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [30, 49, 19, 60, 24, 50, 29], ⟨569, true, (141143/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [12, 48, 20, 19, 28, 34, 5], ⟨479, true, (3272/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [41, 18, 10, 33, 70, 28, 69], ⟨26, true, (92443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [41, 5, 11, 58, 31, 9], ⟨36, true, (250611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [42, 6, 12, 59, 62, 61], ⟨346, true, (1431/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [43, 20, 59, 14, 10, 40], ⟨457, false, (33949/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [7, 19, 23, 61, 62, 57, 28], ⟨468, true, (64947/500000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (64947/500000)⟩, ⟨457, false, (33949/125000)⟩, ⟨346, true, (1431/12500)⟩, ⟨36, true, (250611/1000000)⟩, ⟨26, true, (92443/500000)⟩, ⟨479, true, (3272/15625)⟩, ⟨569, true, (141143/1000000)⟩, ⟨237, true, (30413/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 54, 24, 61, 30, 55, 6], ⟨579, true, (18499/125000)⟩⟩, ⟨.polynomial 41, [70, 25], ⟨35, true, (175927/250000)⟩⟩, ⟨.polynomial 42, [58, 23], ⟨249, true, (697077/1000000)⟩⟩, ⟨.polynomial 43, [23, 57], ⟨135, true, (351041/500000)⟩⟩, ⟨.polynomial 65, [8, 77, 71], ⟨24, true, (185443/500000)⟩⟩, ⟨.polynomial 44, [8, 78, 7], ⟨34, true, (458091/1000000)⟩⟩, ⟨.polynomial 66, [13, 72, 66], ⟨239, true, (67613/200000)⟩⟩, ⟨.polynomial 52, [63, 7, 60], ⟨478, true, (157947/500000)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (157947/500000)⟩, ⟨239, true, (67613/200000)⟩, ⟨34, true, (458091/1000000)⟩, ⟨24, true, (185443/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨249, true, (697077/1000000)⟩, ⟨35, true, (175927/250000)⟩, ⟨579, true, (18499/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨478, true, (157947/500000)⟩, ⟨239, true, (67613/200000)⟩, ⟨34, true, (458091/1000000)⟩, ⟨24, true, (185443/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨249, true, (697077/1000000)⟩, ⟨35, true, (175927/250000)⟩, ⟨579, true, (18499/125000)⟩, ⟨457, false, (33949/125000)⟩, ⟨479, true, (3272/15625)⟩, ⟨578, true, (75269/250000)⟩, ⟨136, true, (144929/500000)⟩, ⟨126, true, (147803/500000)⟩, ⟨127, true, (53539/500000)⟩, ⟨358, true, (48971/500000)⟩, ⟨149, true, (116061/1000000)⟩, ⟨129, true, (6253/62500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 22, 23, 25, 33, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 6, [43, 14, 6, 38, 22], ⟨38, true, (9901/100000)⟩⟩, ⟨.polynomial 56, [42, 11, 41, 1, 9], ⟨78, true, (105633/500000)⟩⟩, ⟨.polynomial 57, [43, 9, 42, 11, 10], ⟨79, true, (61191/500000)⟩⟩, ⟨.polynomial 18, [2, 33, 42, 37, 27], ⟨358, true, (97943/1000000)⟩⟩, ⟨.polynomial 68, [16, 45, 31, 7, 17, 46, 29], ⟨267, true, (47771/500000)⟩⟩, ⟨.polynomial 58, [16, 46, 32, 7, 38, 47, 30], ⟨367, true, (103863/1000000)⟩⟩, ⟨.polynomial 25, [21, 1, 22, 35, 11, 33, 27], ⟨679, true, (97229/1000000)⟩⟩, ⟨.polynomial 26, [43, 34, 38, 1, 11, 36, 27], ⟨567, true, (102233/1000000)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (102233/1000000)⟩, ⟨679, true, (97229/1000000)⟩, ⟨367, true, (103863/1000000)⟩, ⟨267, true, (47771/500000)⟩, ⟨358, true, (97943/1000000)⟩, ⟨79, true, (61191/500000)⟩, ⟨78, true, (105633/500000)⟩, ⟨38, true, (9901/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 70, [4, 5, 47, 40, 7, 15, 34], ⟨789, true, (104029/1000000)⟩⟩, ⟨.polynomial 40, [13], ⟨345, false, (148959/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [33, 1, 7, 8, 53, 48, 11], ⟨237, true, (152069/1000000)⟩⟩, ⟨.polynomial 42, [40, 4], ⟨249, true, (697079/1000000)⟩⟩, ⟨.polynomial 43, [4, 39], ⟨135, true, (702083/1000000)⟩⟩, ⟨.polynomial 66, [2, 50, 45], ⟨239, true, (338069/1000000)⟩⟩, ⟨.polynomial 76, [4, 32, 48, 45, 49], ⟨458, false, (30669/100000)⟩⟩, ⟨.polynomial 77, [34, 32, 51, 43, 2], ⟨459, false, (311827/1000000)⟩⟩]
def state64 : List Endpoint := [⟨459, false, (311827/1000000)⟩, ⟨458, false, (30669/100000)⟩, ⟨239, true, (338069/1000000)⟩, ⟨135, true, (702083/1000000)⟩, ⟨249, true, (697079/1000000)⟩, ⟨237, true, (152069/1000000)⟩, ⟨345, false, (148959/500000)⟩, ⟨789, true, (104029/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-338069/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-697079/1000000),[])]
def factor2 : Polynomial := [(1,[10]), ((-78631/100000),[])]
def factor3 : Polynomial := [(1,[13]), ((-781173/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (338069/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((338069/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (697079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((697079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (30669/100000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((30669/100000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (311827/1000000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((311827/1000000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]

def terminalBox : Box := [((31/251),(473989/1000000)), ((31/251),(269213/500000)), ((559593/1000000),(220/251)), ((275183/500000),(220/251)), ((559593/1000000),(220/251)), ((275183/500000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((78631/100000),1), ((31/251),(224817/500000)), ((31/251),(449499/1000000)), ((781173/1000000),1)]

def cutGroup0 : List Cut := [⟨0,1,false,(269213/500000)⟩, ⟨1,12,false,(449499/1000000)⟩, ⟨1,13,true,(722319/1000000)⟩, ⟨2,10,true,(78631/100000)⟩, ⟨3,13,true,(781173/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmppp.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmppp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS
  exact Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpppm
