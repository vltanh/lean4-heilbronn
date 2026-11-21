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

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpppmmpp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) true] ++ base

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
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: Bracket.fact (6,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (6,8,9) true hPRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (79408215811207/125500000000000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19689759073889/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (19736518698889/31375000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨25, false, (86004631397963/125500000000000)⟩, ⟨24, false, (84461187897963/125500000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2335124320721/6275000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (79408215811207/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((79408215811207/125500000000000))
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,9) true (6480141461/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((6480141461/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpppmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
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
def rel : Relation := Relation.plucker ⟨2,4,7,8,9⟩
def clause : Clause := [[(-1,[247, 289]), (-1,[248, 279]), (1,[249, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [[(1,[237, 49]), (-1,[379, 24]), (-1,[279, 34]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 5 2 7 8 9
def clause : Clause := [[(-1,[278, 459]), (-1,[789, 245]), (1,[289, 457]), (-1,[279, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (-1,[689]), (-1,[679]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (8,4,5,9,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,5,7,8,9⟩
def clause : Clause := [[(1,[457, 489]), (-1,[458, 479]), (-1,[459, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C124

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.1
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 76, 46], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [7, 53, 22], ⟨278, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [6, 48, 47], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [90, 80, 87, 85, 22], ⟨13, true, (53401/500000)⟩⟩, ⟨.polynomial 4, [91, 78, 89, 85, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [79, 74, 78, 75, 15], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [93, 67, 90, 71, 26], ⟨123, true, (108753/1000000)⟩⟩, ⟨.polynomial 7, [93, 60, 91, 64, 15], ⟨29, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103239/1000000)⟩, ⟨123, true, (108753/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (53401/500000)⟩, ⟨156, false, (100899/200000)⟩, ⟨278, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 60, 67, 61, 15], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [68, 60, 67, 61, 16], ⟨278, true, (230777/1000000)⟩⟩, ⟨.polynomial 10, [92, 55, 6, 56, 14], ⟨36, true, (232241/1000000)⟩⟩, ⟨.polynomial 11, [4, 59, 75, 60, 14], ⟨234, true, (59369/500000)⟩⟩, ⟨.polynomial 12, [62, 57, 61, 58, 16], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [63, 56, 61, 60, 18], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [2, 49, 75, 62, 19], ⟨248, true, (13929/125000)⟩⟩, ⟨.polynomial 15, [0, 51, 72, 52, 24], ⟨489, true, (59679/500000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (59679/500000)⟩, ⟨248, true, (13929/125000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (59369/500000)⟩, ⟨36, true, (232241/1000000)⟩, ⟨278, true, (230777/1000000)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 62, 92, 63, 33], ⟨156, true, (231863/1000000)⟩⟩, ⟨.polynomial 17, [66, 48, 59, 55, 21], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 18, [67, 44, 62, 53, 21], ⟨147, true, (1799/12500)⟩⟩, ⟨.polynomial 19, [95, 60, 86, 65, 18], ⟨569, true, (102863/1000000)⟩⟩, ⟨.polynomial 20, [76, 65, 74, 66, 17], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 21, [76, 42, 73, 50, 19], ⟨579, true, (102863/1000000)⟩⟩, ⟨.polynomial 22, [17, 61, 88, 86, 28], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 23, [93, 45, 89, 50, 23], ⟨68, true, (35753/250000)⟩⟩]
def state2 : List Endpoint := [⟨68, true, (35753/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨147, true, (1799/12500)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (231863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 49, 93, 75, 34], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 25, [17, 46, 91, 77, 31], ⟨79, true, (53249/500000)⟩⟩, ⟨.polynomial 26, [83, 47, 78, 10, 32], ⟨479, true, (116787/500000)⟩⟩, ⟨.polynomial 27, [10, 114, 72, 112, 73, 111, 31], ⟨26, true, (61639/500000)⟩⟩, ⟨.polynomial 28, [68, 114, 80, 111, 91, 106, 41], ⟨237, true, (105123/1000000)⟩⟩, ⟨.polynomial 29, [76, 97, 74, 104, 75, 100, 26], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 30, [110, 76, 102, 80, 109, 77, 47], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 31, [90, 70, 4, 95, 83, 79, 38], ⟨378, true, (6173/50000)⟩⟩]
def state3 : List Endpoint := [⟨378, true, (6173/50000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨237, true, (105123/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨479, true, (116787/500000)⟩, ⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨378, true, (6173/50000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨237, true, (105123/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨479, true, (116787/500000)⟩, ⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨68, true, (35753/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨147, true, (1799/12500)⟩, ⟨149, true, (2259/20000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (232241/1000000)⟩, ⟨278, true, (230777/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨278, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (19736518698889/31375000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 23, 24, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 92, 93, 94, 96, 98, 100, 101, 103, 104, 106, 107, 108, 110, 111, 114, 116, 119] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [18, 53, 41, 72, 66, 54, 29], ⟨457, true, (123163/1000000)⟩⟩, ⟨.polynomial 33, [42, 71, 66, 53, 67, 52, 23], ⟨469, true, (196509/1000000)⟩⟩, ⟨.polynomial 34, [86, 49, 62, 79, 83, 61, 25], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 35, [63, 79, 84, 61, 20, 52, 42], ⟨169, true, (123319/1000000)⟩⟩, ⟨.polynomial 36, [25, 47, 69, 79, 24, 48, 36], ⟨267, true, (11943/125000)⟩⟩, ⟨.polynomial 37, [89, 49, 20, 80, 14, 53, 39], ⟨367, true, (2423/25000)⟩⟩, ⟨.polynomial 38, [20, 1, 13, 58, 75, 53, 37], ⟨679, true, (3039/31250)⟩⟩, ⟨.polynomial 39, [71, 54, 62, 1, 68, 59, 35], ⟨567, true, (50199/500000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (50199/500000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (2423/25000)⟩, ⟨267, true, (11943/125000)⟩, ⟨169, true, (123319/1000000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨469, true, (196509/1000000)⟩, ⟨457, true, (123163/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [12, 91, 78], ⟨24, true, (154639/500000)⟩⟩, ⟨.polynomial 41, [48, 26, 69], ⟨56, false, (275627/500000)⟩⟩, ⟨.polynomial 42, [49, 12, 90], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 43, [93, 91, 10], ⟨45, true, (309163/1000000)⟩⟩, ⟨.polynomial 44, [95, 20, 63], ⟨48, true, (82253/250000)⟩⟩, ⟨.polynomial 45, [93, 88, 5], ⟨56, true, (143199/500000)⟩⟩, ⟨.polynomial 46, [25, 82, 74], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 47, [18, 81, 71], ⟨239, true, (291123/1000000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (291123/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (143199/500000)⟩, ⟨48, true, (82253/250000)⟩, ⟨45, true, (309163/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (275627/500000)⟩, ⟨24, true, (154639/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [86, 11, 68], ⟨247, true, (35193/125000)⟩⟩, ⟨.polynomial 49, [87, 47, 15], ⟨269, false, (293493/500000)⟩⟩, ⟨.polynomial 50, [48, 84, 23], ⟨247, false, (549921/1000000)⟩⟩, ⟨.polynomial 51, [86, 85, 29], ⟨259, true, (288863/1000000)⟩⟩, ⟨.polynomial 52, [38, 86, 49], ⟨789, false, (276359/500000)⟩⟩, ⟨.polynomial 53, [37, 15, 73], ⟨347, true, (30287/100000)⟩⟩, ⟨.polynomial 54, [82, 79, 34], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 55, [82, 17, 70], ⟨136, true, (7073/25000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (7073/25000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (30287/100000)⟩, ⟨789, false, (276359/500000)⟩, ⟨259, true, (288863/1000000)⟩, ⟨247, false, (549921/1000000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (35193/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [83, 24, 69], ⟨138, true, (15473/50000)⟩⟩, ⟨.polynomial 57, [71, 21, 67], ⟨189, true, (309319/1000000)⟩⟩, ⟨.polynomial 58, [70, 19, 68], ⟨789, true, (17703/62500)⟩⟩, ⟨.polynomial 59, [105, 17], ⟨15, true, (64329/500000)⟩⟩, ⟨.polynomial 60, [78, 9], ⟨248, true, (129021/1000000)⟩⟩, ⟨.polynomial 61, [79, 8], ⟨489, true, (64129/500000)⟩⟩, ⟨.polynomial 62, [2], ⟨13, true, (64329/500000)⟩⟩, ⟨.polynomial 63, [94], ⟨145, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (64329/500000)⟩, ⟨489, true, (64129/500000)⟩, ⟨248, true, (129021/1000000)⟩, ⟨15, true, (64329/500000)⟩, ⟨789, true, (17703/62500)⟩, ⟨189, true, (309319/1000000)⟩, ⟨138, true, (15473/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [93], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [72, 93, 19, 50, 72], ⟨36, false, (497097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [73, 94, 20, 51, 3, 61], ⟨136, false, (96689/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [74, 95, 21, 52, 7, 96], ⟨156, true, (120209/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [75, 96, 22, 53, 115, 51], ⟨568, true, (110543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [75, 36, 117, 119, 24, 116], ⟨78, true, (151243/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [28, 30, 113, 118, 124, 23, 49], ⟨237, true, (127707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 2, 47, 25, 115, 88, 13], ⟨169, true, (163683/1000000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (163683/1000000)⟩, ⟨237, true, (127707/1000000)⟩, ⟨78, true, (151243/1000000)⟩, ⟨568, true, (110543/1000000)⟩, ⟨156, true, (120209/500000)⟩, ⟨136, false, (96689/200000)⟩, ⟨36, false, (497097/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨169, true, (163683/1000000)⟩, ⟨237, true, (127707/1000000)⟩, ⟨78, true, (151243/1000000)⟩, ⟨568, true, (110543/1000000)⟩, ⟨156, true, (120209/500000)⟩, ⟨136, false, (96689/200000)⟩, ⟨36, false, (497097/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (64329/500000)⟩, ⟨489, true, (64129/500000)⟩, ⟨248, true, (129021/1000000)⟩, ⟨15, true, (64329/500000)⟩, ⟨789, true, (17703/62500)⟩, ⟨138, true, (15473/50000)⟩, ⟨136, true, (7073/25000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (30287/100000)⟩, ⟨259, true, (288863/1000000)⟩, ⟨247, false, (549921/1000000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (35193/125000)⟩, ⟨239, true, (291123/1000000)⟩, ⟨56, true, (143199/500000)⟩, ⟨45, true, (309163/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨24, true, (154639/500000)⟩, ⟨567, true, (50199/500000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (2423/25000)⟩, ⟨267, true, (11943/125000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨479, true, (116787/500000)⟩, ⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨147, true, (1799/12500)⟩, ⟨346, true, (2259/20000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 34, 35, 37, 41, 45, 46, 47, 53, 56, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 84, 85, 86, 87, 89, 90, 92, 93, 94, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [48, 13, 34, 2, 24, 65, 64], ⟨457, true, (32571/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 37, 39, 22, 81, 71, 15], ⟨378, true, (16253/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 38, 40, 23, 20, 66, 63], ⟨579, true, (3129/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [22, 66, 33, 81, 21, 67, 0], ⟨569, true, (65781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [50, 37, 78, 25, 83, 39], ⟨127, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [51, 38, 79, 26, 16, 78], ⟨278, true, (236613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [52, 39, 80, 27, 51, 16], ⟨789, false, (244171/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [27, 35, 81, 37, 97, 91, 90], ⟨17, true, (122469/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (122469/1000000)⟩, ⟨789, false, (244171/500000)⟩, ⟨278, true, (236613/1000000)⟩, ⟨127, true, (21569/200000)⟩, ⟨569, true, (65781/500000)⟩, ⟨579, true, (3129/25000)⟩, ⟨378, true, (16253/100000)⟩, ⟨457, true, (32571/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [53, 21, 82, 2, 47, 89], ⟨79, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [54, 22, 83, 3, 20, 55], ⟨247, false, (486557/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [55, 23, 84, 4, 87, 20], ⟨479, true, (237881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 43, 26, 48, 102, 37, 101], ⟨26, true, (162811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [56, 44, 27, 49, 19, 20], ⟨456, false, (51807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [57, 49, 81, 30, 20, 21], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [57, 18, 29, 83, 103, 23], ⟨36, true, (7427/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [58, 19, 30, 84, 69, 27], ⟨56, false, (486923/1000000)⟩⟩]
def state10 : List Endpoint := [⟨56, false, (486923/1000000)⟩, ⟨36, true, (7427/31250)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51807/250000)⟩, ⟨26, true, (162811/1000000)⟩, ⟨479, true, (237881/1000000)⟩, ⟨247, false, (486557/1000000)⟩, ⟨79, true, (106999/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [59, 20, 31, 85, 88, 87], ⟨346, true, (56751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [42, 44, 46, 86, 87, 82, 79], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [23, 78, 47, 86, 89, 50], ⟨147, true, (160927/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [24, 79, 48, 87, 35, 80, 15], ⟨579, true, (8631/62500)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 0,8, false⟩, [13, 76, 48, 77, 22, 101], ⟨68, true, (20121/125000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 2,3, false⟩, [14, 77, 49, 78, 22, 101, 43], ⟨236, true, (6867/50000)⟩⟩, ⟨.polynomial 65, [104, 51], ⟨35, true, (69677/100000)⟩⟩, ⟨.polynomial 66, [86, 51], ⟨249, true, (348549/500000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (348549/500000)⟩, ⟨35, true, (69677/100000)⟩, ⟨236, true, (6867/50000)⟩, ⟨68, true, (20121/125000)⟩, ⟨579, true, (8631/62500)⟩, ⟨147, true, (160927/1000000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨346, true, (56751/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨249, true, (348549/500000)⟩, ⟨35, true, (69677/100000)⟩, ⟨236, true, (6867/50000)⟩, ⟨68, true, (20121/125000)⟩, ⟨579, true, (8631/62500)⟩, ⟨147, true, (160927/1000000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨346, true, (56751/500000)⟩, ⟨56, false, (486923/1000000)⟩, ⟨36, true, (7427/31250)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51807/250000)⟩, ⟨26, true, (162811/1000000)⟩, ⟨479, true, (237881/1000000)⟩, ⟨247, false, (486557/1000000)⟩, ⟨79, true, (106999/1000000)⟩, ⟨17, true, (122469/1000000)⟩, ⟨278, true, (236613/1000000)⟩, ⟨127, true, (21569/200000)⟩, ⟨569, true, (65781/500000)⟩, ⟨378, true, (16253/100000)⟩, ⟨457, true, (32571/200000)⟩, ⟨169, true, (163683/1000000)⟩, ⟨78, true, (151243/1000000)⟩, ⟨568, true, (110543/1000000)⟩, ⟨156, true, (120209/500000)⟩, ⟨136, false, (96689/200000)⟩, ⟨36, false, (497097/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (17703/62500)⟩, ⟨136, true, (7073/25000)⟩, ⟨247, true, (35193/125000)⟩, ⟨56, true, (143199/500000)⟩, ⟨567, true, (50199/500000)⟩, ⟨267, true, (11943/125000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 32, 37, 39, 45, 47, 51, 54, 55, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [34, 54], ⟨289, true, (347697/500000)⟩⟩, ⟨.polynomial 68, [34, 58], ⟨135, true, (87531/125000)⟩⟩, ⟨.polynomial 69, [14, 83, 74], ⟨24, true, (348811/1000000)⟩⟩, ⟨.polynomial 70, [12, 84, 10], ⟨34, true, (222083/500000)⟩⟩, ⟨.polynomial 71, [84, 83, 25], ⟨45, true, (69771/200000)⟩⟩, ⟨.polynomial 72, [86, 8, 11], ⟨48, true, (376437/1000000)⟩⟩, ⟨.polynomial 73, [86, 21, 19], ⟨49, true, (10947/25000)⟩⟩, ⟨.polynomial 74, [23, 30, 62], ⟨18, true, (45839/125000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (45839/125000)⟩, ⟨49, true, (10947/25000)⟩, ⟨48, true, (376437/1000000)⟩, ⟨45, true, (69771/200000)⟩, ⟨34, true, (222083/500000)⟩, ⟨24, true, (348811/1000000)⟩, ⟨135, true, (87531/125000)⟩, ⟨289, true, (347697/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 75, [10, 79, 73], ⟨235, true, (16167/50000)⟩⟩, ⟨.polynomial 76, [79, 78, 13], ⟨259, true, (5064/15625)⟩⟩, ⟨.polynomial 77, [28, 27, 65], ⟨128, true, (218729/500000)⟩⟩, ⟨.polynomial 78, [76, 74, 30], ⟨359, true, (158781/500000)⟩⟩, ⟨.polynomial 79, [76, 32, 67], ⟨138, true, (34853/100000)⟩⟩, ⟨.polynomial 80, [72, 19, 67], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 81, [39, 38, 70], ⟨158, true, (443961/1000000)⟩⟩, ⟨.polynomial 82, [48, 39, 69], ⟨578, true, (303941/1000000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (303941/1000000)⟩, ⟨158, true, (443961/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨138, true, (34853/100000)⟩, ⟨359, true, (158781/500000)⟩, ⟨128, true, (218729/500000)⟩, ⟨259, true, (5064/15625)⟩, ⟨235, true, (16167/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 83, [72, 38, 69], ⟨189, true, (349683/1000000)⟩⟩, ⟨.polynomial 7, [14, 53, 99, 17, 61], ⟨29, true, (116347/1000000)⟩⟩, ⟨.polynomial 13, [86, 5, 84, 16, 59], ⟨358, true, (12341/100000)⟩⟩, ⟨.polynomial 84, [92, 78, 91, 24, 33], ⟨146, true, (163409/1000000)⟩⟩, ⟨.polynomial 85, [81, 33, 80, 6, 30], ⟨489, true, (46439/250000)⟩⟩, ⟨.polynomial 86, [53, 2, 99, 86, 72], ⟨568, true, (113961/1000000)⟩⟩, ⟨.polynomial 87, [89, 79, 86, 2, 48], ⟨147, true, (164939/1000000)⟩⟩, ⟨.polynomial 88, [104, 94, 55, 95, 34], ⟨26, true, (85133/500000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (85133/500000)⟩, ⟨147, true, (164939/1000000)⟩, ⟨568, true, (113961/1000000)⟩, ⟨489, true, (46439/250000)⟩, ⟨146, true, (163409/1000000)⟩, ⟨358, true, (12341/100000)⟩, ⟨29, true, (116347/1000000)⟩, ⟨189, true, (349683/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 89, [104, 94, 103, 55, 34], ⟨27, true, (127343/1000000)⟩⟩, ⟨.polynomial 90, [105, 60, 104, 2, 35], ⟨17, true, (12289/100000)⟩⟩, ⟨.polynomial 91, [106, 10, 105, 12, 36], ⟨78, true, (26027/125000)⟩⟩, ⟨.polynomial 92, [107, 31, 106, 40, 37], ⟨79, true, (12783/100000)⟩⟩, ⟨.polynomial 24, [10, 11, 105, 27, 73], ⟨129, true, (120201/1000000)⟩⟩, ⟨.polynomial 26, [29, 58, 98, 8, 71], ⟨479, true, (244983/1000000)⟩⟩, ⟨.polynomial 93, [59, 27, 29, 110, 99, 24, 78], ⟨278, true, (241207/1000000)⟩⟩, ⟨.polynomial 94, [61, 111, 88, 27, 95, 112, 81], ⟨367, true, (101287/1000000)⟩⟩]
def state15 : List Endpoint := [⟨367, true, (101287/1000000)⟩, ⟨278, true, (241207/1000000)⟩, ⟨479, true, (244983/1000000)⟩, ⟨129, true, (120201/1000000)⟩, ⟨79, true, (12783/100000)⟩, ⟨78, true, (26027/125000)⟩, ⟨17, true, (12289/100000)⟩, ⟨27, true, (127343/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 95, [86, 25, 61, 113, 85, 112, 81], ⟨679, true, (100551/1000000)⟩⟩, ⟨.polynomial 96, [25, 102, 16, 8, 110, 2, 78], ⟨127, true, (115307/1000000)⟩⟩, ⟨.polynomial 34, [35, 91, 99, 8, 66, 98, 61], ⟨157, true, (12933/62500)⟩⟩, ⟨.polynomial 97, [36, 91, 100, 27, 67, 22, 72], ⟨36, true, (60421/250000)⟩⟩, ⟨.polynomial 98, [68, 91, 112, 21, 115, 92, 82], ⟨567, true, (101691/1000000)⟩⟩, ⟨.polynomial 99, [109, 92, 96, 26, 68, 93, 75], ⟨267, true, (1567/15625)⟩⟩, ⟨.polynomial 100, [33, 92, 117, 44, 118, 16, 48], ⟨68, true, (99497/500000)⟩⟩, ⟨.polynomial 40, [15, 120, 111], ⟨24, true, (178133/500000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (178133/500000)⟩, ⟨68, true, (99497/500000)⟩, ⟨267, true, (1567/15625)⟩, ⟨567, true, (101691/1000000)⟩, ⟨36, true, (60421/250000)⟩, ⟨157, true, (12933/62500)⟩, ⟨127, true, (115307/1000000)⟩, ⟨679, true, (100551/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨24, true, (178133/500000)⟩, ⟨68, true, (99497/500000)⟩, ⟨267, true, (1567/15625)⟩, ⟨567, true, (101691/1000000)⟩, ⟨36, true, (60421/250000)⟩, ⟨157, true, (12933/62500)⟩, ⟨127, true, (115307/1000000)⟩, ⟨679, true, (100551/1000000)⟩, ⟨367, true, (101287/1000000)⟩, ⟨479, true, (244983/1000000)⟩, ⟨129, true, (120201/1000000)⟩, ⟨79, true, (12783/100000)⟩, ⟨78, true, (26027/125000)⟩, ⟨17, true, (12289/100000)⟩, ⟨147, true, (164939/1000000)⟩, ⟨568, true, (113961/1000000)⟩, ⟨489, true, (46439/250000)⟩, ⟨146, true, (163409/1000000)⟩, ⟨358, true, (12341/100000)⟩, ⟨189, true, (349683/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨138, true, (34853/100000)⟩, ⟨359, true, (158781/500000)⟩, ⟨259, true, (5064/15625)⟩, ⟨235, true, (16167/50000)⟩, ⟨45, true, (69771/200000)⟩, ⟨135, true, (87531/125000)⟩, ⟨289, true, (347697/500000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (69677/100000)⟩, ⟨579, true, (8631/62500)⟩, ⟨346, true, (56751/500000)⟩, ⟨56, false, (486923/1000000)⟩, ⟨247, false, (486557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 26, 27, 28, 30, 31, 35, 38, 39, 40, 41, 44, 47, 48, 54, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [77, 74, 3], ⟨56, true, (287691/1000000)⟩⟩, ⟨.polynomial 101, [14, 75, 56], ⟨16, true, (30889/100000)⟩⟩, ⟨.polynomial 102, [15, 14, 55], ⟨18, true, (212053/500000)⟩⟩, ⟨.polynomial 103, [77, 14, 10], ⟨69, true, (321381/1000000)⟩⟩, ⟨.polynomial 48, [74, 6, 61], ⟨247, true, (17893/62500)⟩⟩, ⟨.polynomial 104, [11, 7, 60], ⟨126, true, (61719/200000)⟩⟩, ⟨.polynomial 105, [69, 14, 9], ⟨357, true, (147989/500000)⟩⟩, ⟨.polynomial 55, [69, 15, 62], ⟨136, true, (287287/1000000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (287287/1000000)⟩, ⟨357, true, (147989/500000)⟩, ⟨126, true, (61719/200000)⟩, ⟨247, true, (17893/62500)⟩, ⟨69, true, (321381/1000000)⟩, ⟨18, true, (212053/500000)⟩, ⟨16, true, (30889/100000)⟩, ⟨56, true, (287691/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 106, [11, 23, 60], ⟨578, true, (77163/250000)⟩⟩, ⟨.polynomial 58, [61, 16, 60], ⟨789, true, (286551/1000000)⟩⟩, ⟨.polynomial 107, [7, 47], ⟨13, true, (163447/1000000)⟩⟩, ⟨.polynomial 59, [9, 43], ⟨15, true, (32373/200000)⟩⟩, ⟨.polynomial 60, [32, 45], ⟨248, true, (32351/200000)⟩⟩, ⟨.polynomial 64, [39], ⟨345, false, (37469/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 77, 13, 18, 63], ⟨36, false, (123951/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [64, 78, 14, 19, 4, 53], ⟨136, false, (478461/1000000)⟩⟩]
def state18 : List Endpoint := [⟨136, false, (478461/1000000)⟩, ⟨36, false, (123951/250000)⟩, ⟨345, false, (37469/125000)⟩, ⟨248, true, (32351/200000)⟩, ⟨15, true, (32373/200000)⟩, ⟨13, true, (163447/1000000)⟩, ⟨789, true, (286551/1000000)⟩, ⟨578, true, (77163/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [65, 79, 15, 20, 4, 42], ⟨156, true, (30877/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [66, 80, 16, 21, 93, 35], ⟨568, true, (114143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 0, 19, 17, 93, 74, 37], ⟨169, true, (709/4000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 10, 31, 96, 100, 43, 91], ⟨237, true, (73859/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [65, 11, 32, 97, 69, 38], ⟨357, false, (70273/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 72, 17, 22, 46, 80, 79], ⟨456, true, (120147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 12, 33, 34, 47, 81, 80], ⟨457, true, (88323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 40, 17, 93, 95, 87, 44], ⟨368, true, (7507/62500)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (7507/62500)⟩, ⟨457, true, (88323/500000)⟩, ⟨456, true, (120147/1000000)⟩, ⟨357, false, (70273/125000)⟩, ⟨237, true, (73859/500000)⟩, ⟨169, true, (709/4000)⟩, ⟨568, true, (114143/1000000)⟩, ⟨156, true, (30877/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 38, 30, 19, 96, 88, 45], ⟨378, true, (176463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [58, 82, 27, 95, 96, 39], ⟨146, true, (10261/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [59, 83, 28, 96, 49, 84, 56], ⟨569, true, (145791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [68, 36, 94, 22, 14, 54], ⟨278, true, (122149/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [68, 18, 95, 0, 108, 25, 103], ⟨17, true, (128131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [69, 19, 96, 1, 16, 70], ⟨247, false, (479781/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [70, 20, 97, 2, 58, 46], ⟨479, true, (24761/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [70, 5, 23, 62, 112, 31, 111], ⟨26, true, (17929/100000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (17929/100000)⟩, ⟨479, true, (24761/100000)⟩, ⟨247, false, (479781/1000000)⟩, ⟨17, true, (128131/1000000)⟩, ⟨278, true, (122149/500000)⟩, ⟨569, true, (145791/1000000)⟩, ⟨146, true, (10261/62500)⟩, ⟨378, true, (176463/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [70, 15, 24, 95, 61, 21], ⟨36, true, (245721/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [71, 16, 25, 96, 82, 21], ⟨56, false, (479033/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [72, 17, 26, 97, 100, 99], ⟨346, true, (114117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [73, 40, 97, 28, 21, 69], ⟨457, false, (272057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [15, 39, 44, 99, 100, 95, 56], ⟨468, true, (32161/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 92, 45, 99, 102, 11], ⟨147, true, (83403/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [22, 93, 46, 100, 60, 94, 11], ⟨579, true, (146909/1000000)⟩⟩, ⟨.polynomial 65, [113, 47], ⟨35, true, (701137/1000000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (701137/1000000)⟩, ⟨579, true, (146909/1000000)⟩, ⟨147, true, (83403/500000)⟩, ⟨468, true, (32161/250000)⟩, ⟨457, false, (272057/1000000)⟩, ⟨346, true, (114117/1000000)⟩, ⟨56, false, (479033/1000000)⟩, ⟨36, true, (245721/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨35, true, (701137/1000000)⟩, ⟨579, true, (146909/1000000)⟩, ⟨147, true, (83403/500000)⟩, ⟨468, true, (32161/250000)⟩, ⟨457, false, (272057/1000000)⟩, ⟨346, true, (114117/1000000)⟩, ⟨56, false, (479033/1000000)⟩, ⟨36, true, (245721/1000000)⟩, ⟨26, true, (17929/100000)⟩, ⟨479, true, (24761/100000)⟩, ⟨247, false, (479781/1000000)⟩, ⟨17, true, (128131/1000000)⟩, ⟨278, true, (122149/500000)⟩, ⟨569, true, (145791/1000000)⟩, ⟨146, true, (10261/62500)⟩, ⟨378, true, (176463/1000000)⟩, ⟨368, true, (7507/62500)⟩, ⟨457, true, (88323/500000)⟩, ⟨456, true, (120147/1000000)⟩, ⟨237, true, (73859/500000)⟩, ⟨169, true, (709/4000)⟩, ⟨568, true, (114143/1000000)⟩, ⟨156, true, (30877/125000)⟩, ⟨136, false, (478461/1000000)⟩, ⟨36, false, (123951/250000)⟩, ⟨345, false, (37469/125000)⟩, ⟨13, true, (163447/1000000)⟩, ⟨789, true, (286551/1000000)⟩, ⟨136, true, (287287/1000000)⟩, ⟨247, true, (17893/62500)⟩, ⟨56, true, (287691/1000000)⟩, ⟨68, true, (99497/500000)⟩, ⟨267, true, (1567/15625)⟩, ⟨567, true, (101691/1000000)⟩, ⟨127, true, (115307/1000000)⟩, ⟨679, true, (100551/1000000)⟩, ⟨129, true, (120201/1000000)⟩, ⟨79, true, (12783/100000)⟩, ⟨78, true, (26027/125000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25900903257/31500500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 35, 39, 41, 42, 43, 46, 47, 50, 51, 52, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [62, 35], ⟨249, true, (700401/1000000)⟩⟩, ⟨.polynomial 67, [33, 58], ⟨289, true, (350069/500000)⟩⟩, ⟨.polynomial 68, [35, 62], ⟨135, true, (701541/1000000)⟩⟩, ⟨.polynomial 69, [11, 86, 78], ⟨24, true, (36529/100000)⟩⟩, ⟨.polynomial 70, [11, 87, 9], ⟨34, true, (226419/500000)⟩⟩, ⟨.polynomial 71, [87, 86, 22], ⟨45, true, (181323/500000)⟩⟩, ⟨.polynomial 108, [88, 17, 8], ⟨14, true, (387937/1000000)⟩⟩, ⟨.polynomial 72, [90, 38, 10], ⟨48, true, (210319/500000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (210319/500000)⟩, ⟨14, true, (387937/1000000)⟩, ⟨45, true, (181323/500000)⟩, ⟨34, true, (226419/500000)⟩, ⟨24, true, (36529/100000)⟩, ⟨135, true, (701541/1000000)⟩, ⟨289, true, (350069/500000)⟩, ⟨249, true, (700401/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [90, 45, 17], ⟨49, true, (11711/25000)⟩⟩, ⟨.polynomial 109, [20, 88, 69], ⟨16, true, (314131/1000000)⟩⟩, ⟨.polynomial 74, [21, 48, 68], ⟨18, true, (429347/1000000)⟩⟩, ⟨.polynomial 110, [30, 83, 76], ⟨239, true, (166859/500000)⟩⟩, ⟨.polynomial 76, [85, 84, 13], ⟨259, true, (332909/1000000)⟩⟩, ⟨.polynomial 77, [47, 25, 71], ⟨128, true, (90521/200000)⟩⟩, ⟨.polynomial 78, [82, 80, 27], ⟨359, true, (331791/1000000)⟩⟩, ⟨.polynomial 79, [82, 30, 73], ⟨138, true, (362463/1000000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (362463/1000000)⟩, ⟨359, true, (331791/1000000)⟩, ⟨128, true, (90521/200000)⟩, ⟨259, true, (332909/1000000)⟩, ⟨239, true, (166859/500000)⟩, ⟨18, true, (429347/1000000)⟩, ⟨16, true, (314131/1000000)⟩, ⟨49, true, (11711/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 111, [30, 19, 75], ⟨148, true, (19291/50000)⟩⟩, ⟨.polynomial 80, [79, 20, 74], ⟨478, true, (78661/250000)⟩⟩, ⟨.polynomial 81, [40, 39, 77], ⟨158, true, (454159/1000000)⟩⟩, ⟨.polynomial 82, [52, 40, 76], ⟨578, true, (154417/500000)⟩⟩, ⟨.polynomial 83, [79, 40, 76], ⟨189, true, (1453/4000)⟩⟩, ⟨.polynomial 7, [17, 57, 105, 20, 68], ⟨29, true, (124411/1000000)⟩⟩, ⟨.polynomial 10, [22, 50, 48, 90, 65], ⟨36, true, (15447/62500)⟩⟩, ⟨.polynomial 13, [94, 7, 92, 20, 67], ⟨358, true, (125511/1000000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (125511/1000000)⟩, ⟨36, true, (15447/62500)⟩, ⟨29, true, (124411/1000000)⟩, ⟨189, true, (1453/4000)⟩, ⟨578, true, (154417/500000)⟩, ⟨158, true, (454159/1000000)⟩, ⟨478, true, (78661/250000)⟩, ⟨148, true, (19291/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 84, [100, 86, 99, 26, 34], ⟨146, true, (166857/1000000)⟩⟩, ⟨.polynomial 85, [89, 34, 88, 7, 29], ⟨489, true, (961/5000)⟩⟩, ⟨.polynomial 112, [26, 90, 20, 2, 76], ⟨345, true, (126323/1000000)⟩⟩, ⟨.polynomial 87, [97, 87, 94, 2, 50], ⟨147, true, (167327/1000000)⟩⟩, ⟨.polynomial 89, [110, 101, 109, 57, 32], ⟨27, true, (25931/200000)⟩⟩, ⟨.polynomial 91, [111, 9, 110, 11, 33], ⟨78, true, (213129/1000000)⟩⟩, ⟨.polynomial 92, [112, 31, 111, 39, 34], ⟨79, true, (67431/500000)⟩⟩, ⟨.polynomial 24, [9, 10, 111, 29, 79], ⟨129, true, (15731/125000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (15731/125000)⟩, ⟨79, true, (67431/500000)⟩, ⟨78, true, (213129/1000000)⟩, ⟨27, true, (25931/200000)⟩, ⟨147, true, (167327/1000000)⟩, ⟨345, true, (126323/1000000)⟩, ⟨489, true, (961/5000)⟩, ⟨146, true, (166857/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [31, 59, 104, 6, 77], ⟨479, true, (124687/500000)⟩⟩, ⟨.polynomial 93, [60, 29, 31, 115, 105, 25, 84], ⟨278, true, (253877/1000000)⟩⟩, ⟨.polynomial 113, [31, 117, 62, 28, 102, 27, 89], ⟨156, true, (249933/1000000)⟩⟩, ⟨.polynomial 94, [63, 117, 95, 30, 102, 118, 88], ⟨367, true, (102897/1000000)⟩⟩, ⟨.polynomial 95, [93, 27, 63, 119, 92, 118, 88], ⟨679, true, (104733/1000000)⟩⟩, ⟨.polynomial 96, [26, 109, 16, 8, 117, 3, 85], ⟨127, true, (63113/500000)⟩⟩, ⟨.polynomial 114, [32, 54, 102, 15, 30, 106, 88], ⟨346, true, (120551/1000000)⟩⟩, ⟨.polynomial 115, [22, 107, 23, 57, 108, 4, 83], ⟨568, true, (117141/1000000)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (117141/1000000)⟩, ⟨346, true, (120551/1000000)⟩, ⟨127, true, (63113/500000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨367, true, (102897/1000000)⟩, ⟨156, true, (249933/1000000)⟩, ⟨278, true, (253877/1000000)⟩, ⟨479, true, (124687/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨568, true, (117141/1000000)⟩, ⟨346, true, (120551/1000000)⟩, ⟨127, true, (63113/500000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨367, true, (102897/1000000)⟩, ⟨156, true, (249933/1000000)⟩, ⟨278, true, (253877/1000000)⟩, ⟨479, true, (124687/500000)⟩, ⟨129, true, (15731/125000)⟩, ⟨79, true, (67431/500000)⟩, ⟨78, true, (213129/1000000)⟩, ⟨147, true, (167327/1000000)⟩, ⟨345, true, (126323/1000000)⟩, ⟨489, true, (961/5000)⟩, ⟨146, true, (166857/1000000)⟩, ⟨358, true, (125511/1000000)⟩, ⟨29, true, (124411/1000000)⟩, ⟨189, true, (1453/4000)⟩, ⟨158, true, (454159/1000000)⟩, ⟨478, true, (78661/250000)⟩, ⟨138, true, (362463/1000000)⟩, ⟨359, true, (331791/1000000)⟩, ⟨128, true, (90521/200000)⟩, ⟨259, true, (332909/1000000)⟩, ⟨239, true, (166859/500000)⟩, ⟨18, true, (429347/1000000)⟩, ⟨16, true, (314131/1000000)⟩, ⟨45, true, (181323/500000)⟩, ⟨24, true, (36529/100000)⟩, ⟨135, true, (701541/1000000)⟩, ⟨249, true, (700401/1000000)⟩, ⟨35, true, (701137/1000000)⟩, ⟨579, true, (146909/1000000)⟩, ⟨468, true, (32161/250000)⟩, ⟨457, false, (272057/1000000)⟩, ⟨56, false, (479033/1000000)⟩, ⟨247, false, (479781/1000000)⟩, ⟨17, true, (128131/1000000)⟩, ⟨36, false, (123951/250000)⟩, ⟨345, false, (37469/125000)⟩, ⟨247, true, (17893/62500)⟩, ⟨56, true, (287691/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (31562836616707/50200000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 34, 36, 37, 39, 40, 41, 43, 44, 46, 50, 51, 64, 65, 69, 70, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [31, 61, 69, 37, 41, 68, 38], ⟨157, true, (26189/125000)⟩⟩, ⟨.polynomial 97, [32, 61, 70, 26, 42, 21, 44], ⟨36, true, (50937/200000)⟩⟩, ⟨.polynomial 98, [43, 61, 81, 20, 83, 62, 53], ⟨567, true, (10311/100000)⟩⟩, ⟨.polynomial 99, [78, 62, 66, 25, 43, 63, 47], ⟨267, true, (20549/200000)⟩⟩, ⟨.polynomial 100, [31, 62, 85, 37, 86, 4, 38], ⟨68, true, (103993/500000)⟩⟩, ⟨.polynomial 116, [61, 32, 44], ⟨34, false, (813601/1000000)⟩⟩, ⟨.polynomial 117, [4, 89, 7], ⟨34, true, (117059/250000)⟩⟩, ⟨.polynomial 45, [88, 86, 4], ⟨56, true, (28911/100000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (28911/100000)⟩, ⟨34, true, (117059/250000)⟩, ⟨34, false, (813601/1000000)⟩, ⟨68, true, (103993/500000)⟩, ⟨267, true, (20549/200000)⟩, ⟨567, true, (10311/100000)⟩, ⟨36, true, (50937/200000)⟩, ⟨157, true, (26189/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 102, [45, 18, 67], ⟨18, true, (21713/50000)⟩⟩, ⟨.polynomial 103, [88, 18, 12], ⟨69, true, (66519/200000)⟩⟩, ⟨.polynomial 48, [85, 6, 73], ⟨247, true, (57749/200000)⟩⟩, ⟨.polynomial 104, [13, 7, 72], ⟨126, true, (321971/1000000)⟩⟩, ⟨.polynomial 118, [14, 18, 71], ⟨128, true, (473103/1000000)⟩⟩, ⟨.polynomial 105, [82, 17, 10], ⟨357, true, (299007/1000000)⟩⟩, ⟨.polynomial 55, [82, 18, 75], ⟨136, true, (288897/1000000)⟩⟩, ⟨.polynomial 119, [20, 15, 75], ⟨158, true, (230037/500000)⟩⟩]
def state28 : List Endpoint := [⟨158, true, (230037/500000)⟩, ⟨136, true, (288897/1000000)⟩, ⟨357, true, (299007/1000000)⟩, ⟨128, true, (473103/1000000)⟩, ⟨126, true, (321971/1000000)⟩, ⟨247, true, (57749/200000)⟩, ⟨69, true, (66519/200000)⟩, ⟨18, true, (21713/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 106, [13, 16, 74], ⟨578, true, (313251/1000000)⟩⟩, ⟨.polynomial 58, [75, 20, 74], ⟨789, true, (290733/1000000)⟩⟩, ⟨.polynomial 107, [9, 63], ⟨13, true, (167361/1000000)⟩⟩, ⟨.polynomial 59, [45, 54], ⟨15, true, (33407/200000)⟩⟩, ⟨.polynomial 60, [39, 56], ⟨248, true, (167077/1000000)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (873677/1000000)⟩⟩, ⟨.polynomial 64, [51], ⟨345, false, (298459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [79, 92, 15, 21, 79], ⟨36, false, (98877/200000)⟩⟩]
def state29 : List Endpoint := [⟨36, false, (98877/200000)⟩, ⟨345, false, (298459/1000000)⟩, ⟨135, false, (873677/1000000)⟩, ⟨248, true, (167077/1000000)⟩, ⟨15, true, (33407/200000)⟩, ⟨13, true, (167361/1000000)⟩, ⟨789, true, (290733/1000000)⟩, ⟨578, true, (313251/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [80, 93, 16, 22, 5, 2], ⟨136, false, (237519/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 25, 20, 17, 105, 87, 42], ⟨169, true, (182141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [78, 9, 36, 107, 82, 41], ⟨357, false, (69631/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [77, 84, 17, 22, 43, 74], ⟨269, false, (140577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 85, 18, 23, 55, 93, 92], ⟨456, true, (12161/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [79, 11, 38, 39, 114, 106, 53], ⟨237, true, (151533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [80, 12, 39, 40, 57, 95, 94], ⟨457, true, (182441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 45, 19, 106, 108, 101, 51], ⟨368, true, (121591/1000000)⟩⟩]
def state30 : List Endpoint := [⟨368, true, (121591/1000000)⟩, ⟨457, true, (182441/1000000)⟩, ⟨237, true, (151533/1000000)⟩, ⟨456, true, (12161/100000)⟩, ⟨269, false, (140577/250000)⟩, ⟨357, false, (69631/125000)⟩, ⟨169, true, (182141/1000000)⟩, ⟨136, false, (237519/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [81, 43, 34, 21, 109, 102, 52], ⟨378, true, (181769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [69, 96, 29, 108, 109, 44], ⟨146, true, (83479/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [70, 97, 30, 109, 57, 98, 66], ⟨569, true, (149953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [83, 42, 107, 24, 82, 48], ⟨789, false, (118589/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 39, 108, 32, 120, 62, 116], ⟨17, true, (32393/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [84, 19, 109, 43, 16, 85], ⟨247, false, (237517/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [85, 20, 110, 44, 68, 51], ⟨479, true, (63179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [85, 5, 24, 40, 124, 67, 123], ⟨26, true, (45687/250000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (45687/250000)⟩, ⟨479, true, (63179/250000)⟩, ⟨247, false, (237517/500000)⟩, ⟨17, true, (32393/250000)⟩, ⟨789, false, (118589/250000)⟩, ⟨569, true, (149953/1000000)⟩, ⟨146, true, (83479/500000)⟩, ⟨378, true, (181769/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨26, true, (45687/250000)⟩, ⟨479, true, (63179/250000)⟩, ⟨247, false, (237517/500000)⟩, ⟨17, true, (32393/250000)⟩, ⟨789, false, (118589/250000)⟩, ⟨569, true, (149953/1000000)⟩, ⟨146, true, (83479/500000)⟩, ⟨378, true, (181769/1000000)⟩, ⟨368, true, (121591/1000000)⟩, ⟨457, true, (182441/1000000)⟩, ⟨237, true, (151533/1000000)⟩, ⟨456, true, (12161/100000)⟩, ⟨357, false, (69631/125000)⟩, ⟨169, true, (182141/1000000)⟩, ⟨136, false, (237519/500000)⟩, ⟨36, false, (98877/200000)⟩, ⟨345, false, (298459/1000000)⟩, ⟨135, false, (873677/1000000)⟩, ⟨15, true, (33407/200000)⟩, ⟨789, true, (290733/1000000)⟩, ⟨578, true, (313251/1000000)⟩, ⟨158, true, (230037/500000)⟩, ⟨136, true, (288897/1000000)⟩, ⟨357, true, (299007/1000000)⟩, ⟨128, true, (473103/1000000)⟩, ⟨247, true, (57749/200000)⟩, ⟨56, true, (28911/100000)⟩, ⟨34, true, (117059/250000)⟩, ⟨34, false, (813601/1000000)⟩, ⟨68, true, (103993/500000)⟩, ⟨267, true, (20549/200000)⟩, ⟨567, true, (10311/100000)⟩, ⟨36, true, (50937/200000)⟩, ⟨157, true, (26189/125000)⟩, ⟨679, true, (104733/1000000)⟩, ⟨367, true, (102897/1000000)⟩, ⟨156, true, (249933/1000000)⟩, ⟨129, true, (15731/125000)⟩, ⟨79, true, (67431/500000)⟩, ⟨78, true, (213129/1000000)⟩, ⟨345, true, (126323/1000000)⟩, ⟨478, true, (78661/250000)⟩, ⟨359, true, (331791/1000000)⟩, ⟨239, true, (166859/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 45, 48, 49, 50, 52, 59, 61, 64, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [17, 36, 22, 70, 57, 18], ⟨56, false, (237793/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [18, 34, 70, 24, 17, 45], ⟨457, false, (271619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 33, 37, 72, 73, 68, 43], ⟨468, true, (130003/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 65, 38, 72, 75, 9], ⟨147, true, (168553/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 66, 39, 73, 46, 67, 9], ⟨579, true, (75449/500000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 2,3, false⟩, [9, 63, 39, 64, 15, 83, 48], ⟨236, true, (151669/1000000)⟩⟩, ⟨.polynomial 65, [86, 41], ⟨35, true, (702747/1000000)⟩⟩, ⟨.polynomial 66, [71, 41], ⟨249, true, (704583/1000000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (704583/1000000)⟩, ⟨35, true, (702747/1000000)⟩, ⟨236, true, (151669/1000000)⟩, ⟨579, true, (75449/500000)⟩, ⟨147, true, (168553/1000000)⟩, ⟨468, true, (130003/1000000)⟩, ⟨457, false, (271619/1000000)⟩, ⟨56, false, (237793/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [38, 67], ⟨289, true, (140519/200000)⟩⟩, ⟨.polynomial 68, [40, 71], ⟨135, true, (8787/12500)⟩⟩, ⟨.polynomial 69, [10, 94, 86], ⟨24, true, (92187/250000)⟩⟩, ⟨.polynomial 71, [94, 93, 20], ⟨45, true, (368441/1000000)⟩⟩, ⟨.polynomial 108, [95, 15, 8], ⟨14, true, (3129/8000)⟩⟩, ⟨.polynomial 72, [97, 42, 10], ⟨48, true, (430989/1000000)⟩⟩, ⟨.polynomial 73, [97, 52, 15], ⟨49, true, (240289/500000)⟩⟩, ⟨.polynomial 74, [18, 54, 75], ⟨18, true, (435701/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (435701/1000000)⟩, ⟨49, true, (240289/500000)⟩, ⟨48, true, (430989/1000000)⟩, ⟨14, true, (3129/8000)⟩, ⟨45, true, (368441/1000000)⟩, ⟨24, true, (92187/250000)⟩, ⟨135, true, (8787/12500)⟩, ⟨289, true, (140519/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [10, 91, 86], ⟨235, true, (337669/1000000)⟩⟩, ⟨.polynomial 76, [91, 90, 12], ⟨259, true, (168449/500000)⟩⟩, ⟨.polynomial 78, [88, 86, 23], ⟨359, true, (335953/1000000)⟩⟩, ⟨.polynomial 79, [88, 26, 79], ⟨138, true, (367769/1000000)⟩⟩, ⟨.polynomial 111, [26, 17, 81], ⟨148, true, (389961/1000000)⟩⟩, ⟨.polynomial 80, [85, 18, 80], ⟨478, true, (316003/1000000)⟩⟩, ⟨.polynomial 83, [83, 35, 80], ⟨189, true, (368141/1000000)⟩⟩, ⟨.polynomial 7, [12, 60, 108, 15, 73], ⟨29, true, (15963/125000)⟩⟩]
def state34 : List Endpoint := [⟨29, true, (15963/125000)⟩, ⟨189, true, (368141/1000000)⟩, ⟨478, true, (316003/1000000)⟩, ⟨148, true, (389961/1000000)⟩, ⟨138, true, (367769/1000000)⟩, ⟨359, true, (335953/1000000)⟩, ⟨259, true, (168449/500000)⟩, ⟨235, true, (337669/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [64, 4, 95, 14, 71], ⟨358, true, (127591/1000000)⟩⟩, ⟨.polynomial 84, [102, 89, 101, 21, 27], ⟨146, true, (84433/500000)⟩⟩, ⟨.polynomial 85, [92, 27, 91, 4, 24], ⟨489, true, (48681/250000)⟩⟩, ⟨.polynomial 112, [20, 93, 15, 2, 80], ⟨345, true, (64099/500000)⟩⟩, ⟨.polynomial 87, [100, 90, 97, 2, 42], ⟨147, true, (84463/500000)⟩⟩, ⟨.polynomial 89, [112, 103, 111, 54, 27], ⟨27, true, (65353/500000)⟩⟩, ⟨.polynomial 90, [113, 63, 112, 1, 28], ⟨17, true, (129573/1000000)⟩⟩, ⟨.polynomial 91, [114, 51, 113, 9, 29], ⟨78, true, (215451/1000000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (215451/1000000)⟩, ⟨17, true, (129573/1000000)⟩, ⟨27, true, (65353/500000)⟩, ⟨147, true, (84463/500000)⟩, ⟨345, true, (64099/500000)⟩, ⟨489, true, (48681/250000)⟩, ⟨146, true, (84433/500000)⟩, ⟨358, true, (127591/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [115, 27, 114, 33, 30], ⟨79, true, (138193/1000000)⟩⟩, ⟨.polynomial 93, [52, 22, 24, 116, 106, 19, 87], ⟨278, true, (258403/1000000)⟩⟩, ⟨.polynomial 113, [24, 118, 56, 22, 104, 21, 62], ⟨156, true, (15993/62500)⟩⟩, ⟨.polynomial 94, [57, 118, 97, 62, 104, 119, 91], ⟨367, true, (52499/500000)⟩⟩, ⟨.polynomial 95, [95, 21, 55, 120, 94, 119, 91], ⟨679, true, (106749/1000000)⟩⟩, ⟨.polynomial 96, [21, 110, 14, 7, 118, 3, 88], ⟨127, true, (64273/500000)⟩⟩, ⟨.polynomial 114, [26, 46, 104, 70, 24, 108, 91], ⟨346, true, (15483/125000)⟩⟩, ⟨.polynomial 115, [18, 109, 19, 50, 110, 4, 86], ⟨568, true, (119553/1000000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (119553/1000000)⟩, ⟨346, true, (15483/125000)⟩, ⟨127, true, (64273/500000)⟩, ⟨679, true, (106749/1000000)⟩, ⟨367, true, (52499/500000)⟩, ⟨156, true, (15993/62500)⟩, ⟨278, true, (258403/1000000)⟩, ⟨79, true, (138193/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨568, true, (119553/1000000)⟩, ⟨346, true, (15483/125000)⟩, ⟨127, true, (64273/500000)⟩, ⟨679, true, (106749/1000000)⟩, ⟨367, true, (52499/500000)⟩, ⟨156, true, (15993/62500)⟩, ⟨278, true, (258403/1000000)⟩, ⟨79, true, (138193/1000000)⟩, ⟨78, true, (215451/1000000)⟩, ⟨17, true, (129573/1000000)⟩, ⟨147, true, (84463/500000)⟩, ⟨345, true, (64099/500000)⟩, ⟨489, true, (48681/250000)⟩, ⟨146, true, (84433/500000)⟩, ⟨358, true, (127591/1000000)⟩, ⟨29, true, (15963/125000)⟩, ⟨189, true, (368141/1000000)⟩, ⟨478, true, (316003/1000000)⟩, ⟨138, true, (367769/1000000)⟩, ⟨359, true, (335953/1000000)⟩, ⟨259, true, (168449/500000)⟩, ⟨235, true, (337669/1000000)⟩, ⟨18, true, (435701/1000000)⟩, ⟨45, true, (368441/1000000)⟩, ⟨24, true, (92187/250000)⟩, ⟨135, true, (8787/12500)⟩, ⟨249, true, (704583/1000000)⟩, ⟨35, true, (702747/1000000)⟩, ⟨579, true, (75449/500000)⟩, ⟨468, true, (130003/1000000)⟩, ⟨457, false, (271619/1000000)⟩, ⟨56, false, (237793/500000)⟩, ⟨247, false, (237517/500000)⟩, ⟨136, false, (237519/500000)⟩, ⟨36, false, (98877/200000)⟩, ⟨345, false, (298459/1000000)⟩, ⟨158, true, (230037/500000)⟩, ⟨128, true, (473103/1000000)⟩, ⟨247, true, (57749/200000)⟩, ⟨56, true, (28911/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 29, 30, 32, 33, 35, 37, 38, 39, 42, 54, 55, 56, 61, 64, 65, 66, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [27, 58, 66, 9, 39, 65, 34], ⟨157, true, (42191/200000)⟩⟩, ⟨.polynomial 97, [28, 58, 67, 23, 40, 19, 42], ⟨36, true, (258077/1000000)⟩⟩, ⟨.polynomial 98, [41, 58, 78, 38, 80, 59, 50], ⟨567, true, (6501/62500)⟩⟩, ⟨.polynomial 99, [75, 59, 63, 40, 41, 60, 45], ⟨267, true, (5279/50000)⟩⟩, ⟨.polynomial 100, [27, 59, 82, 33, 83, 4, 34], ⟨68, true, (52899/250000)⟩⟩, ⟨.polynomial 116, [58, 28, 40], ⟨34, false, (806513/1000000)⟩⟩, ⟨.polynomial 117, [4, 86, 7], ⟨34, true, (474941/1000000)⟩⟩, ⟨.polynomial 45, [85, 83, 4], ⟨56, true, (9063/31250)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (9063/31250)⟩, ⟨34, true, (474941/1000000)⟩, ⟨34, false, (806513/1000000)⟩, ⟨68, true, (52899/250000)⟩, ⟨267, true, (5279/50000)⟩, ⟨567, true, (6501/62500)⟩, ⟨36, true, (258077/1000000)⟩, ⟨157, true, (42191/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 101, [17, 84, 66], ⟨16, true, (315573/1000000)⟩⟩, ⟨.polynomial 103, [85, 16, 12], ⟨69, true, (168971/500000)⟩⟩, ⟨.polynomial 48, [82, 6, 70], ⟨247, true, (14579/50000)⟩⟩, ⟨.polynomial 104, [13, 7, 69], ⟨126, true, (163563/500000)⟩⟩, ⟨.polynomial 118, [14, 18, 68], ⟨128, true, (479949/1000000)⟩⟩, ⟨.polynomial 105, [79, 17, 10], ⟨357, true, (151007/500000)⟩⟩, ⟨.polynomial 55, [79, 18, 72], ⟨136, true, (145499/500000)⟩⟩, ⟨.polynomial 119, [20, 15, 72], ⟨158, true, (468441/1000000)⟩⟩]
def state38 : List Endpoint := [⟨158, true, (468441/1000000)⟩, ⟨136, true, (145499/500000)⟩, ⟨357, true, (151007/500000)⟩, ⟨128, true, (479949/1000000)⟩, ⟨126, true, (163563/500000)⟩, ⟨247, true, (14579/50000)⟩, ⟨69, true, (168971/500000)⟩, ⟨16, true, (315573/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 106, [13, 16, 71], ⟨578, true, (316569/1000000)⟩⟩, ⟨.polynomial 58, [72, 20, 71], ⟨789, true, (292749/1000000)⟩⟩, ⟨.polynomial 120, [9, 51], ⟨13, true, (84517/500000)⟩⟩, ⟨.polynomial 59, [10, 50], ⟨15, true, (33773/200000)⟩⟩, ⟨.polynomial 60, [37, 52], ⟨248, true, (33853/200000)⟩⟩, ⟨.polynomial 64, [32], ⟨135, false, (435901/500000)⟩⟩, ⟨.polynomial 64, [47], ⟨345, false, (3713/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [76, 89, 15, 21, 76], ⟨36, false, (493479/1000000)⟩⟩]
def state39 : List Endpoint := [⟨36, false, (493479/1000000)⟩, ⟨345, false, (3713/12500)⟩, ⟨135, false, (435901/500000)⟩, ⟨248, true, (33853/200000)⟩, ⟨15, true, (33773/200000)⟩, ⟨13, true, (84517/500000)⟩, ⟨789, true, (292749/1000000)⟩, ⟨578, true, (316569/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 90, 16, 22, 5, 2], ⟨136, false, (236451/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [74, 25, 20, 17, 102, 84, 41], ⟨169, true, (184039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 9, 34, 104, 108, 47, 100], ⟨237, true, (76571/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [76, 10, 35, 105, 80, 41], ⟨357, false, (277253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [75, 82, 18, 23, 43, 72], ⟨269, false, (558349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [76, 11, 36, 37, 52, 91, 90], ⟨457, true, (184997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 43, 18, 102, 104, 97, 48], ⟨368, true, (61077/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 41, 33, 20, 105, 98, 49], ⟨378, true, (92203/500000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (92203/500000)⟩, ⟨368, true, (61077/500000)⟩, ⟨457, true, (184997/1000000)⟩, ⟨269, false, (558349/1000000)⟩, ⟨357, false, (277253/500000)⟩, ⟨237, true, (76571/500000)⟩, ⟨169, true, (184039/1000000)⟩, ⟨136, false, (236451/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [64, 92, 28, 104, 105, 42], ⟨146, true, (168939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [65, 93, 29, 105, 53, 94, 61], ⟨569, true, (38021/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 37, 103, 30, 115, 25, 111], ⟨17, true, (16259/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [79, 17, 104, 41, 14, 80], ⟨247, false, (236393/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [80, 18, 105, 42, 62, 48], ⟨479, true, (255991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [80, 4, 22, 38, 119, 61, 118], ⟨26, true, (46137/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [16, 43, 23, 104, 91, 18], ⟨56, false, (14763/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [17, 38, 104, 25, 16, 79], ⟨457, false, (27119/100000)⟩⟩]
def state41 : List Endpoint := [⟨457, false, (27119/100000)⟩, ⟨56, false, (14763/31250)⟩, ⟨26, true, (46137/250000)⟩, ⟨479, true, (255991/1000000)⟩, ⟨247, false, (236393/500000)⟩, ⟨17, true, (16259/125000)⟩, ⟨569, true, (38021/250000)⟩, ⟨146, true, (168939/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨457, false, (27119/100000)⟩, ⟨56, false, (14763/31250)⟩, ⟨26, true, (46137/250000)⟩, ⟨479, true, (255991/1000000)⟩, ⟨247, false, (236393/500000)⟩, ⟨17, true, (16259/125000)⟩, ⟨569, true, (38021/250000)⟩, ⟨146, true, (168939/1000000)⟩, ⟨378, true, (92203/500000)⟩, ⟨368, true, (61077/500000)⟩, ⟨457, true, (184997/1000000)⟩, ⟨357, false, (277253/500000)⟩, ⟨237, true, (76571/500000)⟩, ⟨169, true, (184039/1000000)⟩, ⟨136, false, (236451/500000)⟩, ⟨36, false, (493479/1000000)⟩, ⟨345, false, (3713/12500)⟩, ⟨789, true, (292749/1000000)⟩, ⟨578, true, (316569/1000000)⟩, ⟨158, true, (468441/1000000)⟩, ⟨136, true, (145499/500000)⟩, ⟨128, true, (479949/1000000)⟩, ⟨247, true, (14579/50000)⟩, ⟨56, true, (9063/31250)⟩, ⟨34, true, (474941/1000000)⟩, ⟨34, false, (806513/1000000)⟩, ⟨68, true, (52899/250000)⟩, ⟨267, true, (5279/50000)⟩, ⟨567, true, (6501/62500)⟩, ⟨36, true, (258077/1000000)⟩, ⟨157, true, (42191/200000)⟩, ⟨679, true, (106749/1000000)⟩, ⟨367, true, (52499/500000)⟩, ⟨79, true, (138193/1000000)⟩, ⟨78, true, (215451/1000000)⟩, ⟨345, true, (64099/500000)⟩, ⟨478, true, (316003/1000000)⟩, ⟨359, true, (335953/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 47, 48, 51, 57, 59, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 28, 32, 64, 65, 60, 36], ⟨468, true, (130401/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 57, 33, 64, 67, 8], ⟨147, true, (169703/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 58, 34, 65, 39, 59, 8], ⟨579, true, (76199/500000)⟩⟩, ⟨.polynomial 65, [77, 35], ⟨35, true, (44053/62500)⟩⟩, ⟨.polynomial 66, [62, 35], ⟨249, true, (706599/1000000)⟩⟩, ⟨.polynomial 67, [32, 58], ⟨289, true, (70543/100000)⟩⟩, ⟨.polynomial 68, [34, 62], ⟨135, true, (351933/500000)⟩⟩, ⟨.polynomial 69, [9, 85, 77], ⟨24, true, (92637/250000)⟩⟩]
def state42 : List Endpoint := [⟨24, true, (92637/250000)⟩, ⟨135, true, (351933/500000)⟩, ⟨289, true, (70543/100000)⟩, ⟨249, true, (706599/1000000)⟩, ⟨35, true, (44053/62500)⟩, ⟨579, true, (76199/500000)⟩, ⟨147, true, (169703/1000000)⟩, ⟨468, true, (130401/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 71, [85, 84, 18], ⟨45, true, (370997/1000000)⟩⟩, ⟨.polynomial 108, [86, 14, 7], ⟨14, true, (15711/40000)⟩⟩, ⟨.polynomial 72, [88, 36, 9], ⟨48, true, (434997/1000000)⟩⟩, ⟨.polynomial 73, [88, 44, 14], ⟨49, true, (30449/62500)⟩⟩, ⟨.polynomial 74, [17, 46, 66], ⟨18, true, (438523/1000000)⟩⟩, ⟨.polynomial 110, [25, 80, 74], ⟨239, true, (169571/500000)⟩⟩, ⟨.polynomial 76, [82, 81, 11], ⟨259, true, (169199/500000)⟩⟩, ⟨.polynomial 78, [79, 77, 21], ⟨359, true, (84521/250000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (84521/250000)⟩, ⟨259, true, (169199/500000)⟩, ⟨239, true, (169571/500000)⟩, ⟨18, true, (438523/1000000)⟩, ⟨49, true, (30449/62500)⟩, ⟨48, true, (434997/1000000)⟩, ⟨14, true, (15711/40000)⟩, ⟨45, true, (370997/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [79, 24, 70], ⟨138, true, (185203/500000)⟩⟩, ⟨.polynomial 80, [75, 16, 70], ⟨478, true, (316401/1000000)⟩⟩, ⟨.polynomial 83, [73, 31, 70], ⟨189, true, (370039/1000000)⟩⟩, ⟨.polynomial 13, [54, 2, 84, 12, 60], ⟨358, true, (128859/1000000)⟩⟩, ⟨.polynomial 84, [91, 78, 90, 18, 24], ⟨146, true, (33979/200000)⟩⟩, ⟨.polynomial 85, [81, 24, 80, 3, 21], ⟨489, true, (49073/250000)⟩⟩, ⟨.polynomial 112, [18, 82, 13, 2, 69], ⟨345, true, (12933/100000)⟩⟩, ⟨.polynomial 87, [89, 79, 86, 2, 37], ⟨147, true, (169891/1000000)⟩⟩]
def state44 : List Endpoint := [⟨147, true, (169891/1000000)⟩, ⟨345, true, (12933/100000)⟩, ⟨489, true, (49073/250000)⟩, ⟨146, true, (33979/200000)⟩, ⟨358, true, (128859/1000000)⟩, ⟨189, true, (370039/1000000)⟩, ⟨478, true, (316401/1000000)⟩, ⟨138, true, (185203/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 89, [101, 92, 100, 46, 24], ⟨27, true, (26377/200000)⟩⟩, ⟨.polynomial 90, [102, 55, 101, 1, 25], ⟨17, true, (32651/250000)⟩⟩, ⟨.polynomial 91, [103, 44, 102, 8, 26], ⟨78, true, (108533/500000)⟩⟩, ⟨.polynomial 92, [104, 24, 103, 30, 27], ⟨79, true, (2801/20000)⟩⟩, ⟨.polynomial 93, [45, 20, 22, 105, 95, 17, 76], ⟨278, true, (3259/12500)⟩⟩, ⟨.polynomial 113, [22, 107, 49, 20, 93, 19, 54], ⟨156, true, (130157/500000)⟩⟩, ⟨.polynomial 121, [94, 19, 39, 21, 10, 108, 55], ⟨568, true, (121209/1000000)⟩⟩, ⟨.polynomial 94, [51, 108, 87, 55, 94, 109, 81], ⟨367, true, (21217/200000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (21217/200000)⟩, ⟨568, true, (121209/1000000)⟩, ⟨156, true, (130157/500000)⟩, ⟨278, true, (3259/12500)⟩, ⟨79, true, (2801/20000)⟩, ⟨78, true, (108533/500000)⟩, ⟨17, true, (32651/250000)⟩, ⟨27, true, (26377/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 95, [85, 20, 49, 110, 84, 109, 81], ⟨679, true, (53907/500000)⟩⟩, ⟨.polynomial 96, [20, 100, 14, 8, 108, 4, 78], ⟨127, true, (8117/62500)⟩⟩, ⟨.polynomial 114, [25, 43, 94, 63, 23, 98, 81], ⟨346, true, (62621/500000)⟩⟩, ⟨.polynomial 34, [31, 91, 99, 9, 58, 98, 50], ⟨157, true, (212103/1000000)⟩⟩, ⟨.polynomial 97, [32, 91, 100, 23, 59, 19, 75], ⟨36, true, (259969/1000000)⟩⟩, ⟨.polynomial 98, [60, 91, 111, 56, 113, 92, 83], ⟨567, true, (105161/1000000)⟩⟩, ⟨.polynomial 99, [108, 92, 96, 59, 60, 93, 78], ⟨267, true, (13347/125000)⟩⟩, ⟨.polynomial 100, [30, 92, 115, 38, 116, 8, 39], ⟨68, true, (26689/125000)⟩⟩]
def state46 : List Endpoint := [⟨68, true, (26689/125000)⟩, ⟨267, true, (13347/125000)⟩, ⟨567, true, (105161/1000000)⟩, ⟨36, true, (259969/1000000)⟩, ⟨157, true, (212103/1000000)⟩, ⟨346, true, (62621/500000)⟩, ⟨127, true, (8117/62500)⟩, ⟨679, true, (53907/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨68, true, (26689/125000)⟩, ⟨267, true, (13347/125000)⟩, ⟨567, true, (105161/1000000)⟩, ⟨36, true, (259969/1000000)⟩, ⟨157, true, (212103/1000000)⟩, ⟨346, true, (62621/500000)⟩, ⟨127, true, (8117/62500)⟩, ⟨679, true, (53907/500000)⟩, ⟨367, true, (21217/200000)⟩, ⟨568, true, (121209/1000000)⟩, ⟨156, true, (130157/500000)⟩, ⟨278, true, (3259/12500)⟩, ⟨79, true, (2801/20000)⟩, ⟨78, true, (108533/500000)⟩, ⟨17, true, (32651/250000)⟩, ⟨147, true, (169891/1000000)⟩, ⟨345, true, (12933/100000)⟩, ⟨489, true, (49073/250000)⟩, ⟨146, true, (33979/200000)⟩, ⟨358, true, (128859/1000000)⟩, ⟨189, true, (370039/1000000)⟩, ⟨478, true, (316401/1000000)⟩, ⟨138, true, (185203/500000)⟩, ⟨359, true, (84521/250000)⟩, ⟨259, true, (169199/500000)⟩, ⟨239, true, (169571/500000)⟩, ⟨45, true, (370997/1000000)⟩, ⟨24, true, (92637/250000)⟩, ⟨135, true, (351933/500000)⟩, ⟨249, true, (706599/1000000)⟩, ⟨579, true, (76199/500000)⟩, ⟨56, false, (14763/31250)⟩, ⟨247, false, (236393/500000)⟩, ⟨345, false, (3713/12500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 32, 33, 35, 37, 41, 44, 56, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 116, [47, 26, 33], ⟨34, false, (401269/500000)⟩⟩, ⟨.polynomial 117, [4, 75, 6], ⟨34, true, (478211/1000000)⟩⟩, ⟨.polynomial 45, [74, 72, 4], ⟨56, true, (291161/1000000)⟩⟩, ⟨.polynomial 101, [17, 73, 55], ⟨16, true, (79151/250000)⟩⟩, ⟨.polynomial 102, [18, 17, 54], ⟨18, true, (44067/100000)⟩⟩, ⟨.polynomial 48, [71, 6, 59], ⟨247, true, (36597/125000)⟩⟩, ⟨.polynomial 104, [12, 7, 58], ⟨126, true, (20603/62500)⟩⟩, ⟨.polynomial 118, [13, 18, 57], ⟨128, true, (60449/125000)⟩⟩]
def state47 : List Endpoint := [⟨128, true, (60449/125000)⟩, ⟨126, true, (20603/62500)⟩, ⟨247, true, (36597/125000)⟩, ⟨18, true, (44067/100000)⟩, ⟨16, true, (79151/250000)⟩, ⟨56, true, (291161/1000000)⟩, ⟨34, true, (478211/1000000)⟩, ⟨34, false, (401269/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 105, [68, 16, 10], ⟨357, true, (152123/500000)⟩⟩, ⟨.polynomial 55, [68, 17, 61], ⟨136, true, (58417/200000)⟩⟩, ⟨.polynomial 119, [20, 19, 61], ⟨158, true, (474523/1000000)⟩⟩, ⟨.polynomial 106, [13, 20, 60], ⟨578, true, (31937/100000)⟩⟩, ⟨.polynomial 58, [61, 19, 60], ⟨789, true, (146907/500000)⟩⟩, ⟨.polynomial 59, [9, 44], ⟨15, true, (170397/1000000)⟩⟩, ⟨.polynomial 60, [35, 46], ⟨248, true, (85087/500000)⟩⟩, ⟨.polynomial 62, [1], ⟨13, true, (170397/1000000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (170397/1000000)⟩, ⟨248, true, (85087/500000)⟩, ⟨15, true, (170397/1000000)⟩, ⟨789, true, (146907/500000)⟩, ⟨578, true, (31937/100000)⟩, ⟨158, true, (474523/1000000)⟩, ⟨136, true, (58417/200000)⟩, ⟨357, true, (152123/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [32], ⟨135, false, (87067/100000)⟩⟩, ⟨.polynomial 64, [45], ⟨345, false, (148067/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 78, 15, 21, 65], ⟨36, false, (246167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 79, 16, 22, 3, 2], ⟨136, false, (235491/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 29, 20, 17, 91, 73, 40], ⟨169, true, (185029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [64, 9, 34, 93, 68, 40], ⟨357, false, (138189/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 9, 34, 35, 98, 90, 47], ⟨237, true, (153957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [64, 10, 35, 36, 49, 79, 78], ⟨457, true, (46547/250000)⟩⟩]
def state49 : List Endpoint := [⟨457, true, (46547/250000)⟩, ⟨237, true, (153957/1000000)⟩, ⟨357, false, (138189/250000)⟩, ⟨169, true, (185029/1000000)⟩, ⟨136, false, (235491/500000)⟩, ⟨36, false, (246167/500000)⟩, ⟨345, false, (148067/500000)⟩, ⟨135, false, (87067/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 42, 17, 90, 92, 85, 46], ⟨368, true, (61217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 40, 31, 19, 93, 86, 47], ⟨378, true, (92831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [58, 80, 27, 92, 93, 41], ⟨146, true, (42483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [59, 81, 28, 93, 51, 82, 57], ⟨569, true, (30591/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [66, 15, 91, 39, 13, 67], ⟨247, false, (58953/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [67, 16, 92, 40, 58, 46], ⟨479, true, (25769/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [67, 3, 20, 35, 106, 57, 105], ⟨26, true, (18549/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [14, 41, 21, 91, 78, 17], ⟨56, false, (470633/1000000)⟩⟩]
def state50 : List Endpoint := [⟨56, false, (470633/1000000)⟩, ⟨26, true, (18549/100000)⟩, ⟨479, true, (25769/100000)⟩, ⟨247, false, (58953/125000)⟩, ⟨569, true, (30591/200000)⟩, ⟨146, true, (42483/250000)⟩, ⟨378, true, (92831/500000)⟩, ⟨368, true, (61217/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 42, 22, 92, 14, 66], ⟨456, false, (50099/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [16, 37, 92, 24, 15, 67], ⟨457, false, (4233/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 36, 42, 94, 95, 90, 55], ⟨468, true, (65293/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 87, 43, 94, 97, 8], ⟨147, true, (170591/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 88, 44, 95, 59, 89, 8], ⟨579, true, (9577/62500)⟩⟩, ⟨.polynomial 65, [107, 45], ⟨35, true, (141187/200000)⟩⟩, ⟨.polynomial 66, [92, 45], ⟨249, true, (44229/62500)⟩⟩, ⟨.polynomial 67, [40, 88], ⟨289, true, (353313/500000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (353313/500000)⟩, ⟨249, true, (44229/62500)⟩, ⟨35, true, (141187/200000)⟩, ⟨579, true, (9577/62500)⟩, ⟨147, true, (170591/1000000)⟩, ⟨468, true, (65293/500000)⟩, ⟨457, false, (4233/15625)⟩, ⟨456, false, (50099/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨289, true, (353313/500000)⟩, ⟨249, true, (44229/62500)⟩, ⟨35, true, (141187/200000)⟩, ⟨579, true, (9577/62500)⟩, ⟨147, true, (170591/1000000)⟩, ⟨468, true, (65293/500000)⟩, ⟨457, false, (4233/15625)⟩, ⟨456, false, (50099/250000)⟩, ⟨56, false, (470633/1000000)⟩, ⟨26, true, (18549/100000)⟩, ⟨479, true, (25769/100000)⟩, ⟨247, false, (58953/125000)⟩, ⟨569, true, (30591/200000)⟩, ⟨378, true, (92831/500000)⟩, ⟨368, true, (61217/500000)⟩, ⟨457, true, (46547/250000)⟩, ⟨237, true, (153957/1000000)⟩, ⟨169, true, (185029/1000000)⟩, ⟨136, false, (235491/500000)⟩, ⟨36, false, (246167/500000)⟩, ⟨345, false, (148067/500000)⟩, ⟨789, true, (146907/500000)⟩, ⟨578, true, (31937/100000)⟩, ⟨158, true, (474523/1000000)⟩, ⟨136, true, (58417/200000)⟩, ⟨128, true, (60449/125000)⟩, ⟨247, true, (36597/125000)⟩, ⟨18, true, (44067/100000)⟩, ⟨56, true, (291161/1000000)⟩, ⟨34, true, (478211/1000000)⟩, ⟨34, false, (401269/500000)⟩, ⟨68, true, (26689/125000)⟩, ⟨567, true, (105161/1000000)⟩, ⟨36, true, (259969/1000000)⟩, ⟨157, true, (212103/1000000)⟩, ⟨79, true, (2801/20000)⟩, ⟨17, true, (32651/250000)⟩, ⟨345, true, (12933/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 27, 28, 29, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 44, 52, 54, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [32, 56], ⟨135, true, (705011/1000000)⟩⟩, ⟨.polynomial 69, [10, 79, 71], ⟨24, true, (37149/100000)⟩⟩, ⟨.polynomial 71, [79, 78, 17], ⟨45, true, (93047/250000)⟩⟩, ⟨.polynomial 108, [80, 39, 7], ⟨14, true, (78839/200000)⟩⟩, ⟨.polynomial 72, [82, 35, 9], ⟨48, true, (218549/500000)⟩⟩, ⟨.polynomial 73, [82, 40, 15], ⟨49, true, (24537/50000)⟩⟩, ⟨.polynomial 110, [22, 73, 67], ⟨239, true, (339957/1000000)⟩⟩, ⟨.polynomial 76, [75, 74, 10], ⟨259, true, (10601/31250)⟩⟩]
def state52 : List Endpoint := [⟨259, true, (10601/31250)⟩, ⟨239, true, (339957/1000000)⟩, ⟨49, true, (24537/50000)⟩, ⟨48, true, (218549/500000)⟩, ⟨14, true, (78839/200000)⟩, ⟨45, true, (93047/250000)⟩, ⟨24, true, (37149/100000)⟩, ⟨135, true, (705011/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [72, 70, 20], ⟨359, true, (67791/200000)⟩⟩, ⟨.polynomial 79, [72, 22, 63], ⟨138, true, (185831/500000)⟩⟩, ⟨.polynomial 80, [68, 15, 63], ⟨478, true, (158293/500000)⟩⟩, ⟨.polynomial 83, [66, 28, 63], ⟨189, true, (371029/1000000)⟩⟩, ⟨.polynomial 13, [49, 2, 77, 11, 53], ⟨358, true, (25929/200000)⟩⟩, ⟨.polynomial 84, [84, 71, 83, 17, 24], ⟨146, true, (170489/1000000)⟩⟩, ⟨.polynomial 85, [74, 24, 73, 3, 20], ⟨489, true, (9857/50000)⟩⟩, ⟨.polynomial 112, [17, 75, 12, 2, 62], ⟨345, true, (64977/500000)⟩⟩]
def state53 : List Endpoint := [⟨345, true, (64977/500000)⟩, ⟨489, true, (9857/50000)⟩, ⟨146, true, (170489/1000000)⟩, ⟨358, true, (25929/200000)⟩, ⟨189, true, (371029/1000000)⟩, ⟨478, true, (158293/500000)⟩, ⟨138, true, (185831/500000)⟩, ⟨359, true, (67791/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 87, [82, 72, 79, 2, 34], ⟨147, true, (170701/1000000)⟩⟩, ⟨.polynomial 89, [94, 85, 93, 43, 23], ⟨27, true, (132431/1000000)⟩⟩, ⟨.polynomial 90, [95, 52, 94, 1, 24], ⟨17, true, (13141/100000)⟩⟩, ⟨.polynomial 91, [96, 41, 95, 8, 25], ⟨78, true, (109157/500000)⟩⟩, ⟨.polynomial 92, [97, 23, 96, 30, 26], ⟨79, true, (141063/1000000)⟩⟩, ⟨.polynomial 93, [42, 19, 21, 98, 88, 16, 69], ⟨278, true, (261909/1000000)⟩⟩, ⟨.polynomial 113, [21, 100, 46, 19, 86, 18, 52], ⟨156, true, (262837/1000000)⟩⟩, ⟨.polynomial 121, [87, 18, 37, 20, 10, 101, 53], ⟨568, true, (24491/200000)⟩⟩]
def state54 : List Endpoint := [⟨568, true, (24491/200000)⟩, ⟨156, true, (262837/1000000)⟩, ⟨278, true, (261909/1000000)⟩, ⟨79, true, (141063/1000000)⟩, ⟨78, true, (109157/500000)⟩, ⟨17, true, (13141/100000)⟩, ⟨27, true, (132431/1000000)⟩, ⟨147, true, (170701/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 94, [48, 101, 80, 53, 87, 102, 74], ⟨367, true, (106623/1000000)⟩⟩, ⟨.polynomial 95, [78, 19, 46, 103, 77, 102, 74], ⟨679, true, (3387/31250)⟩⟩, ⟨.polynomial 96, [53, 93, 14, 8, 101, 4, 71], ⟨127, true, (65303/500000)⟩⟩, ⟨.polynomial 114, [24, 41, 87, 60, 22, 91, 74], ⟨346, true, (125951/1000000)⟩⟩, ⟨.polynomial 34, [30, 84, 92, 9, 56, 91, 47], ⟨157, true, (21317/100000)⟩⟩, ⟨.polynomial 97, [31, 84, 93, 56, 57, 19, 68], ⟨36, true, (16331/62500)⟩⟩, ⟨.polynomial 98, [58, 84, 104, 53, 106, 85, 76], ⟨567, true, (53027/500000)⟩⟩, ⟨.polynomial 99, [101, 85, 89, 56, 57, 86, 71], ⟨267, true, (107373/1000000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (107373/1000000)⟩, ⟨567, true, (53027/500000)⟩, ⟨36, true, (16331/62500)⟩, ⟨157, true, (21317/100000)⟩, ⟨346, true, (125951/1000000)⟩, ⟨127, true, (65303/500000)⟩, ⟨679, true, (3387/31250)⟩, ⟨367, true, (106623/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨267, true, (107373/1000000)⟩, ⟨567, true, (53027/500000)⟩, ⟨36, true, (16331/62500)⟩, ⟨157, true, (21317/100000)⟩, ⟨346, true, (125951/1000000)⟩, ⟨127, true, (65303/500000)⟩, ⟨679, true, (3387/31250)⟩, ⟨367, true, (106623/1000000)⟩, ⟨568, true, (24491/200000)⟩, ⟨156, true, (262837/1000000)⟩, ⟨278, true, (261909/1000000)⟩, ⟨79, true, (141063/1000000)⟩, ⟨78, true, (109157/500000)⟩, ⟨17, true, (13141/100000)⟩, ⟨147, true, (170701/1000000)⟩, ⟨345, true, (64977/500000)⟩, ⟨489, true, (9857/50000)⟩, ⟨146, true, (170489/1000000)⟩, ⟨358, true, (25929/200000)⟩, ⟨189, true, (371029/1000000)⟩, ⟨478, true, (158293/500000)⟩, ⟨138, true, (185831/500000)⟩, ⟨359, true, (67791/200000)⟩, ⟨259, true, (10601/31250)⟩, ⟨239, true, (339957/1000000)⟩, ⟨45, true, (93047/250000)⟩, ⟨24, true, (37149/100000)⟩, ⟨135, true, (705011/1000000)⟩, ⟨249, true, (44229/62500)⟩, ⟨579, true, (9577/62500)⟩, ⟨468, true, (65293/500000)⟩, ⟨457, false, (4233/15625)⟩, ⟨456, false, (50099/250000)⟩, ⟨56, false, (470633/1000000)⟩, ⟨247, false, (58953/125000)⟩, ⟨345, false, (148067/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 33, 35, 37, 38, 39, 40, 43, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [25, 51, 74, 30, 75, 8, 31], ⟨68, true, (214631/1000000)⟩⟩, ⟨.polynomial 116, [50, 26, 36], ⟨34, false, (800441/1000000)⟩⟩, ⟨.polynomial 117, [4, 78, 6], ⟨34, true, (480247/1000000)⟩⟩, ⟨.polynomial 122, [79, 36, 35], ⟨45, false, (578029/1000000)⟩⟩, ⟨.polynomial 123, [79, 17, 18], ⟨14, true, (395111/1000000)⟩⟩, ⟨.polynomial 45, [79, 77, 6], ⟨56, true, (146027/500000)⟩⟩, ⟨.polynomial 102, [19, 18, 58], ⟨18, true, (110681/250000)⟩⟩, ⟨.polynomial 48, [75, 7, 63], ⟨247, true, (293373/1000000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (293373/1000000)⟩, ⟨18, true, (110681/250000)⟩, ⟨56, true, (146027/500000)⟩, ⟨14, true, (395111/1000000)⟩, ⟨45, false, (578029/1000000)⟩, ⟨34, true, (480247/1000000)⟩, ⟨34, false, (800441/1000000)⟩, ⟨68, true, (214631/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 104, [13, 8, 62], ⟨126, true, (330979/1000000)⟩⟩, ⟨.polynomial 118, [14, 19, 61], ⟨128, true, (97103/200000)⟩⟩, ⟨.polynomial 105, [72, 17, 11], ⟨357, true, (305677/1000000)⟩⟩, ⟨.polynomial 55, [72, 18, 65], ⟨136, true, (292623/1000000)⟩⟩, ⟨.polynomial 119, [21, 20, 65], ⟨158, true, (119573/250000)⟩⟩, ⟨.polynomial 106, [14, 21, 64], ⟨578, true, (321509/1000000)⟩⟩, ⟨.polynomial 58, [65, 20, 64], ⟨789, true, (18399/62500)⟩⟩, ⟨.polynomial 124, [10, 11], ⟨15, true, (8593/50000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (8593/50000)⟩, ⟨789, true, (18399/62500)⟩, ⟨578, true, (321509/1000000)⟩, ⟨158, true, (119573/250000)⟩, ⟨136, true, (292623/1000000)⟩, ⟨357, true, (305677/1000000)⟩, ⟨128, true, (97103/200000)⟩, ⟨126, true, (330979/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 60, [36, 50], ⟨248, true, (170633/1000000)⟩⟩, ⟨.polynomial 62, [1], ⟨13, true, (8593/50000)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (435023/500000)⟩⟩, ⟨.polynomial 64, [46], ⟨345, false, (294989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [69, 82, 14, 22, 69], ⟨36, false, (491441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [70, 83, 15, 23, 3, 2], ⟨136, false, (46959/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 30, 21, 16, 95, 77, 41], ⟨169, true, (185641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [68, 9, 35, 97, 72, 41], ⟨357, false, (22057/40000)⟩⟩]
def state58 : List Endpoint := [⟨357, false, (22057/40000)⟩, ⟨169, true, (185641/1000000)⟩, ⟨136, false, (46959/100000)⟩, ⟨36, false, (491441/1000000)⟩, ⟨345, false, (294989/1000000)⟩, ⟨135, false, (435023/500000)⟩, ⟨13, true, (8593/50000)⟩, ⟨248, true, (170633/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [67, 9, 35, 36, 102, 94, 48], ⟨237, true, (154511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 10, 36, 37, 50, 83, 82], ⟨457, true, (186769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 43, 17, 94, 96, 89, 47], ⟨368, true, (122567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 41, 32, 19, 97, 90, 48], ⟨378, true, (186271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [62, 84, 28, 96, 97, 42], ⟨146, true, (170511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [63, 85, 29, 97, 52, 86, 58], ⟨569, true, (153431/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [70, 15, 95, 40, 13, 71], ⟨247, false, (235503/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [71, 16, 96, 41, 59, 47], ⟨479, true, (258597/1000000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (258597/1000000)⟩, ⟨247, false, (235503/500000)⟩, ⟨569, true, (153431/1000000)⟩, ⟨146, true, (170511/1000000)⟩, ⟨378, true, (186271/1000000)⟩, ⟨368, true, (122567/1000000)⟩, ⟨457, true, (186769/1000000)⟩, ⟨237, true, (154511/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [71, 3, 20, 36, 110, 58, 109], ⟨26, true, (7439/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [14, 42, 21, 95, 82, 17], ⟨56, false, (469643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 43, 22, 96, 14, 70], ⟨456, false, (199757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [16, 38, 96, 24, 15, 71], ⟨457, false, (135297/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 37, 43, 98, 99, 94, 56], ⟨468, true, (32677/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 91, 44, 98, 101, 8], ⟨147, true, (42803/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 92, 45, 99, 60, 93, 8], ⟨579, true, (76839/500000)⟩⟩, ⟨.polynomial 65, [111, 46], ⟨35, true, (706473/1000000)⟩⟩]
def state60 : List Endpoint := [⟨35, true, (706473/1000000)⟩, ⟨579, true, (76839/500000)⟩, ⟨147, true, (42803/250000)⟩, ⟨468, true, (32677/250000)⟩, ⟨457, false, (135297/500000)⟩, ⟨456, false, (199757/1000000)⟩, ⟨56, false, (469643/1000000)⟩, ⟨26, true, (7439/40000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨35, true, (706473/1000000)⟩, ⟨579, true, (76839/500000)⟩, ⟨147, true, (42803/250000)⟩, ⟨468, true, (32677/250000)⟩, ⟨457, false, (135297/500000)⟩, ⟨456, false, (199757/1000000)⟩, ⟨56, false, (469643/1000000)⟩, ⟨26, true, (7439/40000)⟩, ⟨479, true, (258597/1000000)⟩, ⟨247, false, (235503/500000)⟩, ⟨569, true, (153431/1000000)⟩, ⟨378, true, (186271/1000000)⟩, ⟨368, true, (122567/1000000)⟩, ⟨457, true, (186769/1000000)⟩, ⟨237, true, (154511/1000000)⟩, ⟨169, true, (185641/1000000)⟩, ⟨136, false, (46959/100000)⟩, ⟨36, false, (491441/1000000)⟩, ⟨345, false, (294989/1000000)⟩, ⟨789, true, (18399/62500)⟩, ⟨578, true, (321509/1000000)⟩, ⟨158, true, (119573/250000)⟩, ⟨136, true, (292623/1000000)⟩, ⟨128, true, (97103/200000)⟩, ⟨247, true, (293373/1000000)⟩, ⟨18, true, (110681/250000)⟩, ⟨56, true, (146027/500000)⟩, ⟨34, true, (480247/1000000)⟩, ⟨34, false, (800441/1000000)⟩, ⟨68, true, (214631/1000000)⟩, ⟨267, true, (107373/1000000)⟩, ⟨567, true, (53027/500000)⟩, ⟨36, true, (16331/62500)⟩, ⟨157, true, (21317/100000)⟩, ⟨679, true, (3387/31250)⟩, ⟨79, true, (141063/1000000)⟩, ⟨17, true, (13141/100000)⟩, ⟨345, true, (64977/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 25, 26, 27, 28, 30, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 46, 51, 53, 55, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [58, 34], ⟨249, true, (354117/500000)⟩⟩, ⟨.polynomial 67, [31, 54], ⟨289, true, (707223/1000000)⟩⟩, ⟨.polynomial 68, [33, 58], ⟨135, true, (44119/62500)⟩⟩, ⟨.polynomial 69, [10, 81, 73], ⟨24, true, (14879/40000)⟩⟩, ⟨.polynomial 71, [81, 80, 17], ⟨45, true, (372769/1000000)⟩⟩, ⟨.polynomial 108, [82, 41, 7], ⟨14, true, (197811/500000)⟩⟩, ⟨.polynomial 72, [84, 35, 9], ⟨48, true, (438339/1000000)⟩⟩, ⟨.polynomial 73, [84, 42, 15], ⟨49, true, (24633/50000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (24633/50000)⟩, ⟨48, true, (438339/1000000)⟩, ⟨14, true, (197811/500000)⟩, ⟨45, true, (372769/1000000)⟩, ⟨24, true, (14879/40000)⟩, ⟨135, true, (44119/62500)⟩, ⟨289, true, (707223/1000000)⟩, ⟨249, true, (354117/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 110, [22, 75, 69], ⟨239, true, (340511/1000000)⟩⟩, ⟨.polynomial 76, [77, 76, 10], ⟨259, true, (169839/500000)⟩⟩, ⟨.polynomial 78, [74, 72, 20], ⟨359, true, (339431/1000000)⟩⟩, ⟨.polynomial 79, [74, 22, 65], ⟨138, true, (372271/1000000)⟩⟩, ⟨.polynomial 80, [70, 15, 65], ⟨478, true, (79177/250000)⟩⟩, ⟨.polynomial 83, [68, 28, 65], ⟨189, true, (371641/1000000)⟩⟩, ⟨.polynomial 13, [51, 2, 79, 11, 55], ⟨358, true, (65047/500000)⟩⟩, ⟨.polynomial 84, [86, 73, 85, 17, 24], ⟨146, true, (34167/200000)⟩⟩]
def state62 : List Endpoint := [⟨146, true, (34167/200000)⟩, ⟨358, true, (65047/500000)⟩, ⟨189, true, (371641/1000000)⟩, ⟨478, true, (79177/250000)⟩, ⟨138, true, (372271/1000000)⟩, ⟨359, true, (339431/1000000)⟩, ⟨259, true, (169839/500000)⟩, ⟨239, true, (340511/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 85, [76, 24, 75, 3, 20], ⟨489, true, (7909/40000)⟩⟩, ⟨.polynomial 112, [17, 77, 12, 2, 64], ⟨345, true, (8143/62500)⟩⟩, ⟨.polynomial 87, [84, 74, 81, 2, 34], ⟨147, true, (42819/250000)⟩⟩, ⟨.polynomial 89, [96, 87, 95, 43, 23], ⟨27, true, (132791/1000000)⟩⟩, ⟨.polynomial 90, [97, 53, 96, 1, 24], ⟨17, true, (132129/1000000)⟩⟩, ⟨.polynomial 91, [98, 41, 97, 8, 25], ⟨78, true, (219347/1000000)⟩⟩, ⟨.polynomial 92, [99, 23, 98, 30, 26], ⟨79, true, (70847/500000)⟩⟩, ⟨.polynomial 93, [42, 19, 21, 100, 90, 16, 71], ⟨278, true, (262547/1000000)⟩⟩]
def state63 : List Endpoint := [⟨278, true, (262547/1000000)⟩, ⟨79, true, (70847/500000)⟩, ⟨78, true, (219347/1000000)⟩, ⟨17, true, (132129/1000000)⟩, ⟨27, true, (132791/1000000)⟩, ⟨147, true, (42819/250000)⟩, ⟨345, true, (8143/62500)⟩, ⟨489, true, (7909/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 113, [21, 102, 46, 19, 88, 18, 52], ⟨156, true, (264257/1000000)⟩⟩, ⟨.polynomial 121, [89, 18, 37, 20, 10, 103, 53], ⟨568, true, (123123/1000000)⟩⟩, ⟨.polynomial 94, [48, 103, 82, 53, 89, 104, 76], ⟨367, true, (106941/1000000)⟩⟩, ⟨.polynomial 95, [80, 19, 46, 105, 79, 104, 76], ⟨679, true, (27173/250000)⟩⟩, ⟨.polynomial 96, [53, 95, 14, 8, 103, 4, 73], ⟨127, true, (2049/15625)⟩⟩, ⟨.polynomial 114, [24, 41, 89, 61, 22, 93, 76], ⟨346, true, (126361/1000000)⟩⟩, ⟨.polynomial 34, [30, 86, 94, 9, 56, 93, 47], ⟨157, true, (53491/250000)⟩⟩, ⟨.polynomial 97, [31, 86, 95, 56, 57, 19, 70], ⟨36, true, (262209/1000000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (262209/1000000)⟩, ⟨157, true, (53491/250000)⟩, ⟨346, true, (126361/1000000)⟩, ⟨127, true, (2049/15625)⟩, ⟨679, true, (27173/250000)⟩, ⟨367, true, (106941/1000000)⟩, ⟨568, true, (123123/1000000)⟩, ⟨156, true, (264257/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨36, true, (262209/1000000)⟩, ⟨157, true, (53491/250000)⟩, ⟨346, true, (126361/1000000)⟩, ⟨127, true, (2049/15625)⟩, ⟨679, true, (27173/250000)⟩, ⟨367, true, (106941/1000000)⟩, ⟨568, true, (123123/1000000)⟩, ⟨156, true, (264257/1000000)⟩, ⟨278, true, (262547/1000000)⟩, ⟨79, true, (70847/500000)⟩, ⟨78, true, (219347/1000000)⟩, ⟨17, true, (132129/1000000)⟩, ⟨147, true, (42819/250000)⟩, ⟨345, true, (8143/62500)⟩, ⟨489, true, (7909/40000)⟩, ⟨146, true, (34167/200000)⟩, ⟨358, true, (65047/500000)⟩, ⟨189, true, (371641/1000000)⟩, ⟨478, true, (79177/250000)⟩, ⟨138, true, (372271/1000000)⟩, ⟨359, true, (339431/1000000)⟩, ⟨259, true, (169839/500000)⟩, ⟨239, true, (340511/1000000)⟩, ⟨45, true, (372769/1000000)⟩, ⟨24, true, (14879/40000)⟩, ⟨135, true, (44119/62500)⟩, ⟨249, true, (354117/500000)⟩, ⟨579, true, (76839/500000)⟩, ⟨468, true, (32677/250000)⟩, ⟨457, false, (135297/500000)⟩, ⟨456, false, (199757/1000000)⟩, ⟨56, false, (469643/1000000)⟩, ⟨247, false, (235503/500000)⟩, ⟨345, false, (294989/1000000)⟩, ⟨158, true, (119573/250000)⟩, ⟨128, true, (97103/200000)⟩, ⟨247, true, (293373/1000000)⟩, ⟨56, true, (146027/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 33, 35, 36, 37, 38, 41, 50, 53, 55, 56, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 98, [37, 54, 74, 34, 76, 55, 46], ⟨567, true, (10663/100000)⟩⟩, ⟨.polynomial 99, [71, 55, 59, 36, 37, 56, 41], ⟨267, true, (21537/200000)⟩⟩, ⟨.polynomial 100, [25, 55, 78, 30, 79, 8, 31], ⟨68, true, (43071/200000)⟩⟩, ⟨.polynomial 116, [54, 26, 36], ⟨34, false, (159743/200000)⟩⟩, ⟨.polynomial 117, [4, 82, 6], ⟨34, true, (48157/100000)⟩⟩, ⟨.polynomial 122, [83, 36, 35], ⟨45, false, (1441/2500)⟩⟩, ⟨.polynomial 123, [83, 17, 18], ⟨14, true, (79281/200000)⟩⟩, ⟨.polynomial 45, [83, 81, 6], ⟨56, true, (29263/100000)⟩⟩]
def state65 : List Endpoint := [⟨56, true, (29263/100000)⟩, ⟨14, true, (79281/200000)⟩, ⟨45, false, (1441/2500)⟩, ⟨34, true, (48157/100000)⟩, ⟨34, false, (159743/200000)⟩, ⟨68, true, (43071/200000)⟩, ⟨267, true, (21537/200000)⟩, ⟨567, true, (10663/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 102, [19, 18, 62], ⟨18, true, (111119/250000)⟩⟩, ⟨.polynomial 48, [79, 7, 67], ⟨247, true, (58737/200000)⟩⟩, ⟨.polynomial 104, [13, 8, 66], ⟨126, true, (331821/1000000)⟩⟩, ⟨.polynomial 118, [14, 19, 65], ⟨128, true, (486683/1000000)⟩⟩, ⟨.polynomial 105, [76, 17, 11], ⟨357, true, (306571/1000000)⟩⟩, ⟨.polynomial 55, [76, 18, 69], ⟨136, true, (292941/1000000)⟩⟩, ⟨.polynomial 119, [21, 20, 69], ⟨158, true, (24019/50000)⟩⟩, ⟨.polynomial 106, [14, 21, 68], ⟨578, true, (322753/1000000)⟩⟩]
def state66 : List Endpoint := [⟨578, true, (322753/1000000)⟩, ⟨158, true, (24019/50000)⟩, ⟨136, true, (292941/1000000)⟩, ⟨357, true, (306571/1000000)⟩, ⟨128, true, (486683/1000000)⟩, ⟨126, true, (331821/1000000)⟩, ⟨247, true, (58737/200000)⟩, ⟨18, true, (111119/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 58, [69, 20, 68], ⟨789, true, (73673/250000)⟩⟩, ⟨.polynomial 124, [10, 11], ⟨15, true, (86527/500000)⟩⟩, ⟨.polynomial 60, [36, 50], ⟨248, true, (17089/100000)⟩⟩, ⟨.polynomial 62, [1], ⟨13, true, (86527/500000)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (54357/62500)⟩⟩, ⟨.polynomial 64, [46], ⟨345, false, (18381/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [73, 86, 14, 22, 73], ⟨36, false, (98173/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [74, 87, 15, 23, 3, 2], ⟨136, false, (93741/200000)⟩⟩]
def state67 : List Endpoint := [⟨136, false, (93741/200000)⟩, ⟨36, false, (98173/200000)⟩, ⟨345, false, (18381/62500)⟩, ⟨135, false, (54357/62500)⟩, ⟨13, true, (86527/500000)⟩, ⟨248, true, (17089/100000)⟩, ⟨15, true, (86527/500000)⟩, ⟨789, true, (73673/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [71, 30, 21, 16, 99, 81, 41], ⟨169, true, (46507/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [72, 9, 35, 101, 76, 41], ⟨357, false, (68793/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [71, 9, 35, 36, 106, 98, 48], ⟨237, true, (7747/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 10, 36, 37, 50, 87, 86], ⟨457, true, (187063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 43, 17, 98, 100, 93, 47], ⟨368, true, (122631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 41, 32, 19, 101, 94, 48], ⟨378, true, (93287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [62, 88, 28, 100, 101, 42], ⟨146, true, (5339/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [63, 89, 29, 101, 52, 90, 58], ⟨569, true, (153687/1000000)⟩⟩]
def state68 : List Endpoint := [⟨569, true, (153687/1000000)⟩, ⟨146, true, (5339/31250)⟩, ⟨378, true, (93287/500000)⟩, ⟨368, true, (122631/1000000)⟩, ⟨457, true, (187063/1000000)⟩, ⟨237, true, (7747/50000)⟩, ⟨357, false, (68793/125000)⟩, ⟨169, true, (46507/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [74, 15, 99, 40, 13, 75], ⟨247, false, (47067/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [75, 16, 100, 41, 59, 47], ⟨479, true, (259099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [75, 3, 20, 36, 114, 58, 113], ⟨26, true, (93119/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [14, 42, 21, 99, 86, 17], ⟨56, false, (469039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 43, 22, 100, 14, 74], ⟨456, false, (39863/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [16, 38, 100, 24, 15, 75], ⟨457, false, (270351/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 37, 43, 102, 103, 98, 56], ⟨468, true, (130803/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 95, 44, 102, 105, 8], ⟨147, true, (85801/500000)⟩⟩]
def state69 : List Endpoint := [⟨147, true, (85801/500000)⟩, ⟨468, true, (130803/1000000)⟩, ⟨457, false, (270351/1000000)⟩, ⟨456, false, (39863/200000)⟩, ⟨56, false, (469039/1000000)⟩, ⟨26, true, (93119/500000)⟩, ⟨479, true, (259099/1000000)⟩, ⟨247, false, (47067/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨147, true, (85801/500000)⟩, ⟨468, true, (130803/1000000)⟩, ⟨457, false, (270351/1000000)⟩, ⟨456, false, (39863/200000)⟩, ⟨56, false, (469039/1000000)⟩, ⟨26, true, (93119/500000)⟩, ⟨479, true, (259099/1000000)⟩, ⟨247, false, (47067/100000)⟩, ⟨569, true, (153687/1000000)⟩, ⟨378, true, (93287/500000)⟩, ⟨368, true, (122631/1000000)⟩, ⟨457, true, (187063/1000000)⟩, ⟨237, true, (7747/50000)⟩, ⟨169, true, (46507/250000)⟩, ⟨136, false, (93741/200000)⟩, ⟨36, false, (98173/200000)⟩, ⟨345, false, (18381/62500)⟩, ⟨789, true, (73673/250000)⟩, ⟨578, true, (322753/1000000)⟩, ⟨158, true, (24019/50000)⟩, ⟨136, true, (292941/1000000)⟩, ⟨128, true, (486683/1000000)⟩, ⟨247, true, (58737/200000)⟩, ⟨18, true, (111119/250000)⟩, ⟨56, true, (29263/100000)⟩, ⟨34, true, (48157/100000)⟩, ⟨34, false, (159743/200000)⟩, ⟨68, true, (43071/200000)⟩, ⟨267, true, (21537/200000)⟩, ⟨567, true, (10663/100000)⟩, ⟨36, true, (262209/1000000)⟩, ⟨157, true, (53491/250000)⟩, ⟨679, true, (27173/250000)⟩, ⟨367, true, (106941/1000000)⟩, ⟨79, true, (70847/500000)⟩, ⟨17, true, (132129/1000000)⟩, ⟨345, true, (8143/62500)⟩, ⟨359, true, (339431/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 23, 24, 25, 26, 28, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 44, 45, 49, 51, 53, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 56, 33, 63, 37, 57, 8], ⟨579, true, (76969/500000)⟩⟩, ⟨.polynomial 65, [75, 34], ⟨35, true, (706791/1000000)⟩⟩, ⟨.polynomial 66, [60, 34], ⟨249, true, (354271/500000)⟩⟩, ⟨.polynomial 67, [31, 56], ⟨289, true, (141507/200000)⟩⟩, ⟨.polynomial 68, [33, 60], ⟨135, true, (8831/12500)⟩⟩, ⟨.polynomial 69, [10, 83, 75], ⟨24, true, (186119/500000)⟩⟩, ⟨.polynomial 71, [83, 82, 17], ⟨45, true, (373063/1000000)⟩⟩, ⟨.polynomial 108, [84, 42, 7], ⟨14, true, (396731/1000000)⟩⟩]
def state70 : List Endpoint := [⟨14, true, (396731/1000000)⟩, ⟨45, true, (373063/1000000)⟩, ⟨24, true, (186119/500000)⟩, ⟨135, true, (8831/12500)⟩, ⟨289, true, (141507/200000)⟩, ⟨249, true, (354271/500000)⟩, ⟨35, true, (706791/1000000)⟩, ⟨579, true, (76969/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [86, 35, 9], ⟨48, true, (219579/500000)⟩⟩, ⟨.polynomial 73, [86, 43, 15], ⟨49, true, (493793/1000000)⟩⟩, ⟨.polynomial 110, [22, 77, 71], ⟨239, true, (17047/50000)⟩⟩, ⟨.polynomial 76, [79, 78, 10], ⟨259, true, (169969/500000)⟩⟩, ⟨.polynomial 78, [76, 74, 20], ⟨359, true, (339687/1000000)⟩⟩, ⟨.polynomial 79, [76, 22, 67], ⟨138, true, (186287/500000)⟩⟩, ⟨.polynomial 80, [72, 15, 67], ⟨478, true, (316803/1000000)⟩⟩, ⟨.polynomial 83, [70, 28, 67], ⟨189, true, (93007/250000)⟩⟩]
def state71 : List Endpoint := [⟨189, true, (93007/250000)⟩, ⟨478, true, (316803/1000000)⟩, ⟨138, true, (186287/500000)⟩, ⟨359, true, (339687/1000000)⟩, ⟨259, true, (169969/500000)⟩, ⟨239, true, (17047/50000)⟩, ⟨49, true, (493793/1000000)⟩, ⟨48, true, (219579/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 13, [52, 2, 81, 11, 57], ⟨358, true, (65171/500000)⟩⟩, ⟨.polynomial 84, [88, 75, 87, 17, 24], ⟨146, true, (85517/500000)⟩⟩, ⟨.polynomial 85, [78, 24, 77, 3, 20], ⟨489, true, (49527/250000)⟩⟩, ⟨.polynomial 112, [17, 79, 12, 2, 66], ⟨345, true, (130471/1000000)⟩⟩, ⟨.polynomial 87, [86, 76, 83, 2, 34], ⟨147, true, (171639/1000000)⟩⟩, ⟨.polynomial 89, [98, 89, 97, 43, 23], ⟨27, true, (66509/500000)⟩⟩, ⟨.polynomial 90, [99, 53, 98, 1, 24], ⟨17, true, (66323/500000)⟩⟩, ⟨.polynomial 91, [100, 41, 99, 8, 25], ⟨78, true, (44001/200000)⟩⟩]
def state72 : List Endpoint := [⟨78, true, (44001/200000)⟩, ⟨17, true, (66323/500000)⟩, ⟨27, true, (66509/500000)⟩, ⟨147, true, (171639/1000000)⟩, ⟨345, true, (130471/1000000)⟩, ⟨489, true, (49527/250000)⟩, ⟨146, true, (85517/500000)⟩, ⟨358, true, (65171/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 92, [101, 23, 100, 30, 26], ⟨79, true, (142083/1000000)⟩⟩, ⟨.polynomial 93, [42, 19, 21, 102, 92, 16, 73], ⟨278, true, (262909/1000000)⟩⟩, ⟨.polynomial 113, [21, 104, 46, 19, 90, 18, 52], ⟨156, true, (265281/1000000)⟩⟩, ⟨.polynomial 121, [91, 18, 37, 20, 10, 105, 53], ⟨568, true, (123589/1000000)⟩⟩, ⟨.polynomial 94, [48, 105, 84, 53, 91, 106, 78], ⟨367, true, (13393/125000)⟩⟩, ⟨.polynomial 95, [82, 19, 46, 107, 81, 106, 78], ⟨679, true, (10887/100000)⟩⟩, ⟨.polynomial 96, [53, 97, 14, 8, 105, 4, 75], ⟨127, true, (32879/250000)⟩⟩, ⟨.polynomial 114, [24, 41, 91, 61, 22, 95, 78], ⟨346, true, (126613/1000000)⟩⟩]
def state73 : List Endpoint := [⟨346, true, (126613/1000000)⟩, ⟨127, true, (32879/250000)⟩, ⟨679, true, (10887/100000)⟩, ⟨367, true, (13393/125000)⟩, ⟨568, true, (123589/1000000)⟩, ⟨156, true, (265281/1000000)⟩, ⟨278, true, (262909/1000000)⟩, ⟨79, true, (142083/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨346, true, (126613/1000000)⟩, ⟨127, true, (32879/250000)⟩, ⟨679, true, (10887/100000)⟩, ⟨367, true, (13393/125000)⟩, ⟨568, true, (123589/1000000)⟩, ⟨156, true, (265281/1000000)⟩, ⟨278, true, (262909/1000000)⟩, ⟨79, true, (142083/1000000)⟩, ⟨78, true, (44001/200000)⟩, ⟨17, true, (66323/500000)⟩, ⟨147, true, (171639/1000000)⟩, ⟨345, true, (130471/1000000)⟩, ⟨489, true, (49527/250000)⟩, ⟨146, true, (85517/500000)⟩, ⟨358, true, (65171/500000)⟩, ⟨189, true, (93007/250000)⟩, ⟨478, true, (316803/1000000)⟩, ⟨138, true, (186287/500000)⟩, ⟨359, true, (339687/1000000)⟩, ⟨259, true, (169969/500000)⟩, ⟨239, true, (17047/50000)⟩, ⟨45, true, (373063/1000000)⟩, ⟨24, true, (186119/500000)⟩, ⟨135, true, (8831/12500)⟩, ⟨249, true, (354271/500000)⟩, ⟨35, true, (706791/1000000)⟩, ⟨579, true, (76969/500000)⟩, ⟨468, true, (130803/1000000)⟩, ⟨457, false, (270351/1000000)⟩, ⟨456, false, (39863/200000)⟩, ⟨56, false, (469039/1000000)⟩, ⟨247, false, (47067/100000)⟩, ⟨36, false, (98173/200000)⟩, ⟨345, false, (18381/62500)⟩, ⟨158, true, (24019/50000)⟩, ⟨128, true, (486683/1000000)⟩, ⟨247, true, (58737/200000)⟩, ⟨18, true, (111119/250000)⟩, ⟨56, true, (29263/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 39, 47, 48, 51, 53, 54, 55, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 34, [25, 57, 64, 9, 38, 63, 32], ⟨157, true, (214483/1000000)⟩⟩, ⟨.polynomial 97, [26, 57, 65, 38, 39, 18, 41], ⟨36, true, (65703/250000)⟩⟩, ⟨.polynomial 98, [40, 57, 76, 36, 78, 58, 49], ⟨567, true, (106959/1000000)⟩⟩, ⟨.polynomial 99, [73, 58, 62, 38, 39, 59, 44], ⟨267, true, (107867/1000000)⟩⟩, ⟨.polynomial 100, [25, 58, 80, 31, 81, 8, 32], ⟨68, true, (107921/500000)⟩⟩, ⟨.polynomial 116, [57, 26, 38], ⟨34, false, (99691/125000)⟩⟩, ⟨.polynomial 117, [4, 84, 6], ⟨34, true, (19297/40000)⟩⟩, ⟨.polynomial 122, [85, 37, 36], ⟨45, false, (287677/500000)⟩⟩]
def state74 : List Endpoint := [⟨45, false, (287677/500000)⟩, ⟨34, true, (19297/40000)⟩, ⟨34, false, (99691/125000)⟩, ⟨68, true, (107921/500000)⟩, ⟨267, true, (107867/1000000)⟩, ⟨567, true, (106959/1000000)⟩, ⟨36, true, (65703/250000)⟩, ⟨157, true, (214483/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 123, [85, 17, 18], ⟨14, true, (79457/200000)⟩⟩, ⟨.polynomial 45, [85, 83, 6], ⟨56, true, (292959/1000000)⟩⟩, ⟨.polynomial 102, [19, 18, 65], ⟨18, true, (445651/1000000)⟩⟩, ⟨.polynomial 48, [81, 7, 70], ⟨247, true, (293867/1000000)⟩⟩, ⟨.polynomial 104, [13, 8, 69], ⟨126, true, (332383/1000000)⟩⟩, ⟨.polynomial 118, [14, 19, 68], ⟨128, true, (19497/40000)⟩⟩, ⟨.polynomial 105, [78, 17, 11], ⟨357, true, (307103/1000000)⟩⟩, ⟨.polynomial 55, [78, 18, 72], ⟨136, true, (36643/125000)⟩⟩]
def state75 : List Endpoint := [⟨136, true, (36643/125000)⟩, ⟨357, true, (307103/1000000)⟩, ⟨128, true, (19497/40000)⟩, ⟨126, true, (332383/1000000)⟩, ⟨247, true, (293867/1000000)⟩, ⟨18, true, (445651/1000000)⟩, ⟨56, true, (292959/1000000)⟩, ⟨14, true, (79457/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 119, [21, 20, 72], ⟨158, true, (48187/100000)⟩⟩, ⟨.polynomial 106, [14, 21, 71], ⟨578, true, (80887/250000)⟩⟩, ⟨.polynomial 58, [72, 20, 71], ⟨789, true, (29487/100000)⟩⟩, ⟨.polynomial 124, [10, 11], ⟨15, true, (43461/250000)⟩⟩, ⟨.polynomial 60, [36, 51], ⟨248, true, (34209/200000)⟩⟩, ⟨.polynomial 62, [1], ⟨13, true, (43461/250000)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (869529/1000000)⟩⟩, ⟨.polynomial 64, [46], ⟨345, false, (3669/12500)⟩⟩]
def state76 : List Endpoint := [⟨345, false, (3669/12500)⟩, ⟨135, false, (869529/1000000)⟩, ⟨13, true, (43461/250000)⟩, ⟨248, true, (34209/200000)⟩, ⟨15, true, (43461/250000)⟩, ⟨789, true, (29487/100000)⟩, ⟨578, true, (80887/250000)⟩, ⟨158, true, (48187/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [76, 88, 14, 22, 76], ⟨36, false, (61317/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 89, 15, 23, 3, 2], ⟨136, false, (14631/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [74, 30, 21, 16, 101, 84, 41], ⟨169, true, (93131/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [75, 9, 35, 103, 79, 41], ⟨357, false, (27483/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [74, 9, 35, 36, 108, 100, 48], ⟨237, true, (77617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [75, 10, 36, 37, 50, 90, 89], ⟨457, true, (93609/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 43, 17, 100, 102, 95, 47], ⟨368, true, (15333/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 41, 32, 19, 103, 96, 48], ⟨378, true, (93367/500000)⟩⟩]
def state77 : List Endpoint := [⟨378, true, (93367/500000)⟩, ⟨368, true, (15333/125000)⟩, ⟨457, true, (93609/500000)⟩, ⟨237, true, (77617/500000)⟩, ⟨357, false, (27483/50000)⟩, ⟨169, true, (93131/500000)⟩, ⟨136, false, (14631/31250)⟩, ⟨36, false, (61317/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [63, 91, 28, 102, 103, 42], ⟨146, true, (85521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [64, 92, 29, 103, 52, 93, 59], ⟨569, true, (153833/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [77, 15, 101, 40, 13, 78], ⟨247, false, (117619/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [78, 16, 102, 41, 59, 47], ⟨479, true, (259387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [78, 3, 20, 36, 116, 58, 115], ⟨26, true, (186391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [14, 42, 21, 101, 89, 17], ⟨56, false, (58583/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 43, 22, 102, 14, 77], ⟨456, false, (199031/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [16, 38, 102, 24, 15, 78], ⟨457, false, (135097/500000)⟩⟩]
def state78 : List Endpoint := [⟨457, false, (135097/500000)⟩, ⟨456, false, (199031/1000000)⟩, ⟨56, false, (58583/125000)⟩, ⟨26, true, (186391/1000000)⟩, ⟨479, true, (259387/1000000)⟩, ⟨247, false, (117619/250000)⟩, ⟨569, true, (153833/1000000)⟩, ⟨146, true, (85521/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨457, false, (135097/500000)⟩, ⟨456, false, (199031/1000000)⟩, ⟨56, false, (58583/125000)⟩, ⟨26, true, (186391/1000000)⟩, ⟨479, true, (259387/1000000)⟩, ⟨247, false, (117619/250000)⟩, ⟨569, true, (153833/1000000)⟩, ⟨146, true, (85521/500000)⟩, ⟨378, true, (93367/500000)⟩, ⟨368, true, (15333/125000)⟩, ⟨457, true, (93609/500000)⟩, ⟨237, true, (77617/500000)⟩, ⟨357, false, (27483/50000)⟩, ⟨169, true, (93131/500000)⟩, ⟨136, false, (14631/31250)⟩, ⟨36, false, (61317/125000)⟩, ⟨345, false, (3669/12500)⟩, ⟨789, true, (29487/100000)⟩, ⟨578, true, (80887/250000)⟩, ⟨158, true, (48187/100000)⟩, ⟨136, true, (36643/125000)⟩, ⟨128, true, (19497/40000)⟩, ⟨247, true, (293867/1000000)⟩, ⟨18, true, (445651/1000000)⟩, ⟨56, true, (292959/1000000)⟩, ⟨34, true, (19297/40000)⟩, ⟨34, false, (99691/125000)⟩, ⟨68, true, (107921/500000)⟩, ⟨267, true, (107867/1000000)⟩, ⟨567, true, (106959/1000000)⟩, ⟨157, true, (214483/1000000)⟩, ⟨679, true, (10887/100000)⟩, ⟨367, true, (13393/125000)⟩, ⟨79, true, (142083/1000000)⟩, ⟨345, true, (130471/1000000)⟩, ⟨478, true, (316803/1000000)⟩, ⟨359, true, (339687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (25900903257/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6480141461/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 26, 28, 29, 30, 33, 34, 35, 36, 37, 39, 42, 43, 47, 51, 56, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 29, 32, 62, 63, 59, 35], ⟨468, true, (65433/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 56, 33, 62, 65, 8], ⟨147, true, (42957/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 57, 34, 63, 38, 58, 8], ⟨579, true, (38521/250000)⟩⟩, ⟨.polynomial 65, [75, 35], ⟨35, true, (353497/500000)⟩⟩, ⟨.polynomial 66, [61, 35], ⟨249, true, (8859/12500)⟩⟩, ⟨.polynomial 67, [33, 57], ⟨289, true, (707717/1000000)⟩⟩, ⟨.polynomial 68, [35, 61], ⟨135, true, (706809/1000000)⟩⟩, ⟨.polynomial 69, [10, 83, 75], ⟨24, true, (372391/1000000)⟩⟩]
def state79 : List Endpoint := [⟨24, true, (372391/1000000)⟩, ⟨135, true, (706809/1000000)⟩, ⟨289, true, (707717/1000000)⟩, ⟨249, true, (8859/12500)⟩, ⟨35, true, (353497/500000)⟩, ⟨579, true, (38521/250000)⟩, ⟨147, true, (42957/250000)⟩, ⟨468, true, (65433/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 71, [83, 82, 18], ⟨45, true, (186609/500000)⟩⟩, ⟨.polynomial 72, [85, 36, 8], ⟨48, true, (109927/250000)⟩⟩, ⟨.polynomial 73, [85, 43, 14], ⟨49, true, (49447/100000)⟩⟩, ⟨.polynomial 110, [22, 76, 71], ⟨239, true, (170617/500000)⟩⟩, ⟨.polynomial 79, [73, 20, 65], ⟨138, true, (186367/500000)⟩⟩, ⟨.polynomial 80, [70, 12, 65], ⟨478, true, (158433/500000)⟩⟩, ⟨.polynomial 83, [68, 27, 65], ⟨189, true, (186131/500000)⟩⟩, ⟨.polynomial 13, [49, 2, 78, 8, 55], ⟨358, true, (130479/1000000)⟩⟩]
def state80 : List Endpoint := [⟨358, true, (130479/1000000)⟩, ⟨189, true, (186131/500000)⟩, ⟨478, true, (158433/500000)⟩, ⟨138, true, (186367/500000)⟩, ⟨239, true, (170617/500000)⟩, ⟨49, true, (49447/100000)⟩, ⟨48, true, (109927/250000)⟩, ⟨45, true, (186609/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 84, [85, 73, 84, 14, 21], ⟨146, true, (3423/20000)⟩⟩, ⟨.polynomial 85, [76, 21, 75, 3, 17], ⟨489, true, (24793/125000)⟩⟩, ⟨.polynomial 112, [14, 77, 9, 2, 64], ⟨345, true, (65287/500000)⟩⟩, ⟨.polynomial 87, [83, 74, 80, 2, 33], ⟨147, true, (3437/20000)⟩⟩, ⟨.polynomial 89, [95, 86, 94, 42, 20], ⟨27, true, (66579/500000)⟩⟩, ⟨.polynomial 90, [96, 51, 95, 1, 21], ⟨17, true, (66487/500000)⟩⟩, ⟨.polynomial 91, [97, 40, 96, 8, 22], ⟨78, true, (55107/250000)⟩⟩, ⟨.polynomial 92, [98, 20, 97, 27, 23], ⟨79, true, (28463/200000)⟩⟩]
def state81 : List Endpoint := [⟨79, true, (28463/200000)⟩, ⟨78, true, (55107/250000)⟩, ⟨17, true, (66487/500000)⟩, ⟨27, true, (66579/500000)⟩, ⟨147, true, (3437/20000)⟩, ⟨345, true, (65287/500000)⟩, ⟨489, true, (24793/125000)⟩, ⟨146, true, (3423/20000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 26, [19, 41, 89, 6, 65], ⟨479, true, (16217/62500)⟩⟩, ⟨.polynomial 93, [42, 17, 19, 100, 90, 15, 72], ⟨278, true, (263127/1000000)⟩⟩, ⟨.polynomial 121, [88, 16, 35, 17, 10, 102, 52], ⟨568, true, (30973/250000)⟩⟩, ⟨.polynomial 94, [47, 102, 82, 52, 88, 103, 76], ⟨367, true, (4291/40000)⟩⟩, ⟨.polynomial 95, [80, 17, 45, 104, 79, 103, 76], ⟨679, true, (4359/40000)⟩⟩, ⟨.polynomial 96, [52, 94, 14, 8, 102, 3, 73], ⟨127, true, (131759/1000000)⟩⟩, ⟨.polynomial 34, [26, 85, 92, 8, 54, 91, 45], ⟨157, true, (214789/1000000)⟩⟩, ⟨.polynomial 97, [27, 85, 93, 54, 55, 18, 69], ⟨36, true, (131587/500000)⟩⟩]
def state82 : List Endpoint := [⟨36, true, (131587/500000)⟩, ⟨157, true, (214789/1000000)⟩, ⟨127, true, (131759/1000000)⟩, ⟨679, true, (4359/40000)⟩, ⟨367, true, (4291/40000)⟩, ⟨568, true, (30973/250000)⟩, ⟨278, true, (263127/1000000)⟩, ⟨479, true, (16217/62500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨36, true, (131587/500000)⟩, ⟨157, true, (214789/1000000)⟩, ⟨127, true, (131759/1000000)⟩, ⟨679, true, (4359/40000)⟩, ⟨367, true, (4291/40000)⟩, ⟨568, true, (30973/250000)⟩, ⟨278, true, (263127/1000000)⟩, ⟨479, true, (16217/62500)⟩, ⟨79, true, (28463/200000)⟩, ⟨78, true, (55107/250000)⟩, ⟨17, true, (66487/500000)⟩, ⟨147, true, (3437/20000)⟩, ⟨345, true, (65287/500000)⟩, ⟨489, true, (24793/125000)⟩, ⟨146, true, (3423/20000)⟩, ⟨358, true, (130479/1000000)⟩, ⟨478, true, (158433/500000)⟩, ⟨138, true, (186367/500000)⟩, ⟨239, true, (170617/500000)⟩, ⟨45, true, (186609/500000)⟩, ⟨135, true, (706809/1000000)⟩, ⟨468, true, (65433/500000)⟩, ⟨457, false, (135097/500000)⟩, ⟨456, false, (199031/1000000)⟩, ⟨56, false, (58583/125000)⟩, ⟨247, false, (117619/250000)⟩, ⟨345, false, (3669/12500)⟩, ⟨158, true, (48187/100000)⟩, ⟨128, true, (19497/40000)⟩, ⟨247, true, (293867/1000000)⟩, ⟨56, true, (292959/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 23, 25, 31, 32, 33, 34, 37, 48, 51, 53, 54, 56, 69, 71, 72, 73, 74, 75, 76, 77, 78, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 98, [30, 43, 60, 27, 61, 44, 38], ⟨567, true, (107183/1000000)⟩⟩, ⟨.polynomial 99, [57, 44, 47, 29, 30, 45, 33], ⟨267, true, (53991/500000)⟩⟩, ⟨.polynomial 100, [21, 44, 63, 23, 64, 7, 24], ⟨68, true, (216147/1000000)⟩⟩, ⟨.polynomial 116, [43, 22, 29], ⟨34, false, (796797/1000000)⟩⟩, ⟨.polynomial 122, [67, 28, 27], ⟨45, false, (114939/200000)⟩⟩, ⟨.polynomial 123, [67, 15, 16], ⟨14, true, (6216/15625)⟩⟩, ⟨.polynomial 45, [67, 66, 5], ⟨56, true, (293183/1000000)⟩⟩, ⟨.polynomial 48, [63, 5, 53], ⟨247, true, (146991/500000)⟩⟩]
def state83 : List Endpoint := [⟨247, true, (146991/500000)⟩, ⟨56, true, (293183/1000000)⟩, ⟨14, true, (6216/15625)⟩, ⟨45, false, (114939/200000)⟩, ⟨34, false, (796797/1000000)⟩, ⟨68, true, (216147/1000000)⟩, ⟨267, true, (53991/500000)⟩, ⟨567, true, (107183/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 104, [10, 6, 53], ⟨126, true, (332741/1000000)⟩⟩, ⟨.polynomial 105, [60, 13, 8], ⟨357, true, (153729/500000)⟩⟩, ⟨.polynomial 106, [9, 15, 52], ⟨578, true, (12963/40000)⟩⟩, ⟨.polynomial 58, [53, 14, 52], ⟨789, true, (11799/40000)⟩⟩, ⟨.polynomial 124, [6, 7], ⟨15, true, (2724/15625)⟩⟩, ⟨.polynomial 60, [29, 38], ⟨248, true, (171139/1000000)⟩⟩, ⟨.polynomial 62, [1], ⟨13, true, (2724/15625)⟩⟩, ⟨.polynomial 64, [27], ⟨135, false, (434713/500000)⟩⟩]
def state84 : List Endpoint := [⟨135, false, (434713/500000)⟩, ⟨13, true, (2724/15625)⟩, ⟨248, true, (171139/1000000)⟩, ⟨15, true, (2724/15625)⟩, ⟨789, true, (11799/40000)⟩, ⟨578, true, (12963/40000)⟩, ⟨357, true, (153729/500000)⟩, ⟨126, true, (332741/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 64, [36], ⟨345, false, (293191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 68, 10, 17, 2, 1], ⟨136, false, (23393/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [57, 7, 27, 79, 58, 33], ⟨357, false, (274611/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [56, 7, 27, 28, 83, 77, 37], ⟨237, true, (155427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [57, 8, 28, 29, 39, 68, 67], ⟨457, true, (23413/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 35, 12, 77, 79, 73, 38], ⟨368, true, (122681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 33, 24, 14, 80, 74, 39], ⟨378, true, (23353/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [48, 69, 21, 79, 80, 34], ⟨146, true, (85577/500000)⟩⟩]
def state85 : List Endpoint := [⟨146, true, (85577/500000)⟩, ⟨378, true, (23353/125000)⟩, ⟨368, true, (122681/1000000)⟩, ⟨457, true, (23413/125000)⟩, ⟨237, true, (155427/1000000)⟩, ⟨357, false, (274611/500000)⟩, ⟨136, false, (23393/50000)⟩, ⟨345, false, (293191/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨146, true, (85577/500000)⟩, ⟨378, true, (23353/125000)⟩, ⟨368, true, (122681/1000000)⟩, ⟨457, true, (23413/125000)⟩, ⟨237, true, (155427/1000000)⟩, ⟨357, false, (274611/500000)⟩, ⟨136, false, (23393/50000)⟩, ⟨345, false, (293191/1000000)⟩, ⟨135, false, (434713/500000)⟩, ⟨248, true, (171139/1000000)⟩, ⟨789, true, (11799/40000)⟩, ⟨578, true, (12963/40000)⟩, ⟨357, true, (153729/500000)⟩, ⟨247, true, (146991/500000)⟩, ⟨34, false, (796797/1000000)⟩, ⟨68, true, (216147/1000000)⟩, ⟨267, true, (53991/500000)⟩, ⟨567, true, (107183/1000000)⟩, ⟨157, true, (214789/1000000)⟩, ⟨679, true, (4359/40000)⟩, ⟨367, true, (4291/40000)⟩, ⟨278, true, (263127/1000000)⟩, ⟨479, true, (16217/62500)⟩, ⟨345, true, (65287/500000)⟩, ⟨489, true, (24793/125000)⟩, ⟨478, true, (158433/500000)⟩, ⟨239, true, (170617/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 20, 21, 22, 23, 25, 27, 28, 30, 31, 36, 37, 40, 42, 55, 57, 58, 59, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [30, 22, 42, 13, 29, 24], ⟨789, false, (468467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [30, 11, 43, 22, 10, 31], ⟨247, false, (470361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 20, 40, 14, 9, 29], ⟨457, false, (33763/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 20, 23, 42, 43, 39, 28], ⟨468, true, (130907/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 38, 24, 42, 45, 4], ⟨147, true, (171973/1000000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 2,3, false⟩, [4, 36, 24, 37, 9, 51, 31], ⟨236, true, (9667/62500)⟩⟩, ⟨.polynomial 65, [54, 26], ⟨35, true, (5657/8000)⟩⟩, ⟨.polynomial 66, [42, 26], ⟨249, true, (28353/40000)⟩⟩]
def state86 : List Endpoint := [⟨249, true, (28353/40000)⟩, ⟨35, true, (5657/8000)⟩, ⟨236, true, (9667/62500)⟩, ⟨147, true, (171973/1000000)⟩, ⟨468, true, (130907/1000000)⟩, ⟨457, false, (33763/125000)⟩, ⟨247, false, (470361/1000000)⟩, ⟨789, false, (468467/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 67, [24, 40], ⟨289, true, (88479/125000)⟩⟩, ⟨.polynomial 68, [26, 43], ⟨135, true, (707033/1000000)⟩⟩, ⟨.polynomial 71, [60, 59, 13], ⟨45, true, (46663/125000)⟩⟩, ⟨.polynomial 72, [62, 26, 7], ⟨48, true, (220027/500000)⟩⟩, ⟨.polynomial 75, [6, 55, 51], ⟨235, true, (5323/15625)⟩⟩, ⟨.polynomial 110, [17, 55, 50], ⟨239, true, (341427/1000000)⟩⟩, ⟨.polynomial 79, [52, 15, 47], ⟨138, true, (46603/125000)⟩⟩, ⟨.polynomial 80, [50, 11, 47], ⟨478, true, (316907/1000000)⟩⟩]
def state87 : List Endpoint := [⟨478, true, (316907/1000000)⟩, ⟨138, true, (46603/125000)⟩, ⟨239, true, (341427/1000000)⟩, ⟨235, true, (5323/15625)⟩, ⟨48, true, (220027/500000)⟩, ⟨45, true, (46663/125000)⟩, ⟨135, true, (707033/1000000)⟩, ⟨289, true, (88479/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨478, true, (316907/1000000)⟩, ⟨138, true, (46603/125000)⟩, ⟨239, true, (341427/1000000)⟩, ⟨235, true, (5323/15625)⟩, ⟨48, true, (220027/500000)⟩, ⟨45, true, (46663/125000)⟩, ⟨135, true, (707033/1000000)⟩, ⟨289, true, (88479/125000)⟩, ⟨249, true, (28353/40000)⟩, ⟨35, true, (5657/8000)⟩, ⟨147, true, (171973/1000000)⟩, ⟨468, true, (130907/1000000)⟩, ⟨457, false, (33763/125000)⟩, ⟨247, false, (470361/1000000)⟩, ⟨368, true, (122681/1000000)⟩, ⟨136, false, (23393/50000)⟩, ⟨578, true, (12963/40000)⟩, ⟨34, false, (796797/1000000)⟩, ⟨157, true, (214789/1000000)⟩, ⟨345, true, (65287/500000)⟩, ⟨134, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 18, 22, 27, 30, 34, 39, 44, 48, 49, 50, 51, 54, 55, 56, 57, 60, 61, 63, 65, 66, 67] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 13, [19, 1, 27, 6, 20], ⟨358, true, (408/3125)⟩⟩, ⟨.polynomial 84, [31, 25, 30, 11, 14], ⟨146, true, (8561/50000)⟩⟩, ⟨.polynomial 87, [30, 25, 27, 0, 17], ⟨147, true, (85993/500000)⟩⟩, ⟨.polynomial 90, [36, 21, 35, 0, 15], ⟨17, true, (133171/1000000)⟩⟩, ⟨.polynomial 91, [37, 20, 36, 4, 16], ⟨78, true, (220697/1000000)⟩⟩, ⟨.polynomial 121, [31, 9, 19, 10, 4, 39, 22], ⟨568, true, (124077/1000000)⟩⟩, ⟨.polynomial 100, [11, 27, 38, 17, 39, 0, 18], ⟨68, true, (108163/500000)⟩⟩, ⟨.polynomial 44, [41, 0, 18], ⟨48, true, (440233/1000000)⟩⟩]
def state88 : List Endpoint := [⟨48, true, (440233/1000000)⟩, ⟨68, true, (108163/500000)⟩, ⟨568, true, (124077/1000000)⟩, ⟨78, true, (220697/1000000)⟩, ⟨17, true, (133171/1000000)⟩, ⟨147, true, (85993/500000)⟩, ⟨146, true, (8561/50000)⟩, ⟨358, true, (408/3125)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 102, [4, 3, 30], ⟨18, true, (111717/250000)⟩⟩, ⟨.polynomial 64, [15], ⟨345, false, (292967/1000000)⟩⟩]
def state89 : List Endpoint := [⟨345, false, (292967/1000000)⟩, ⟨18, true, (111717/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-5657/8000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-440233/1000000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-111717/250000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-5323/15625),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-341427/1000000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-88479/125000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-28353/40000),[])]
def factor8 : Polynomial := [((-707033/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-707033/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-108163/500000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-220697/1000000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (5657/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((5657/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (440233/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((440233/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (111717/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((111717/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (5323/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((5323/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (341427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((341427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (88479/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((88479/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (28353/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((28353/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (292967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((292967/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (707033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((707033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (108163/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((108163/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (220697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((220697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(429627/1000000)), ((31/251),(105673/250000)), ((579549/1000000),(220/251)), ((281869/500000),(220/251)), ((144847/250000),(220/251)), ((570373/1000000),(220/251)), ((115879/250000),(156699/200000)), ((339831/1000000),(343373/500000)), ((43301/200000),(134121/250000)), ((172101/500000),(344091/500000)), ((831337/1000000),1), ((31/251),(218131/500000)), ((31/251),(42093/100000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(429627/1000000)), ((31/251),(535823/1000000)), ((575557/1000000),(220/251)), ((281869/500000),(220/251)), ((569819/1000000),(220/251)), ((570373/1000000),(220/251)), ((115879/250000),(156699/200000)), ((160867/500000),(10756/15625)), ((43301/200000),(134121/250000)), ((84813/250000),(43113/62500)), ((79179/100000),1), ((31/251),(218131/500000)), ((31/251),(445119/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(575557/1000000)⟩, ⟨1,3,true,(281869/500000)⟩, ⟨1,11,false,(218131/500000)⟩, ⟨2,10,true,(79179/100000)⟩, ⟨2,13,true,(163501/200000)⟩, ⟨3,0,false,(429627/1000000)⟩, ⟨3,5,true,(570373/1000000)⟩, ⟨4,1,false,(535823/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpppmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(429627/1000000)), ((31/251),(105673/250000)), ((575557/1000000),(220/251)), ((281869/500000),(220/251)), ((144847/250000),(220/251)), ((570373/1000000),(220/251)), ((115879/250000),(156699/200000)), ((339831/1000000),(10756/15625)), ((43301/200000),(134121/250000)), ((172101/500000),(43113/62500)), ((831337/1000000),1), ((31/251),(218131/500000)), ((31/251),(42093/100000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(133767/250000)⟩, ⟨6,1,false,(105673/250000)⟩, ⟨6,10,true,(831337/1000000)⟩, ⟨7,12,false,(42093/100000)⟩, ⟨8,4,true,(575891/1000000)⟩, ⟨9,4,true,(144847/250000)⟩, ⟨10,7,true,(339831/1000000)⟩, ⟨11,9,true,(172101/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨12,7,false,(343373/500000)⟩, ⟨13,9,false,(344091/500000)⟩, ⟨14,2,true,(144847/250000)⟩, ⟨0,2,true,(579549/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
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
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  exact coordinate_bounds p hbox hs hstate89


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: Bracket.fact (6,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (6,8,9) true hPRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-7557191530383/62750000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-910722960477/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-35779279189/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4389227967597/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((94945301/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-41732188101/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1105348827777/31375000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11893686922393/251000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-16986303171/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7965514545883/125500000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-21477101349/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2654272418383/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-536552814443/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-51374424217/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht14 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((19436687110207/31375000000000))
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

def seeds : List Endpoint := [⟨189, false, (15504941082939/25100000000000)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19436687110207/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (19497330860207/31375000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742927687/63001000000)⟩, ⟨25, false, (38758014533279/62750000000000)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (11224100014793/31375000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (15504941082939/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((15504941082939/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51742927687/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51742927687/63001000000))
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
    cap_seed hs (3,1,8) false (77980428332669/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((77980428332669/125500000000000))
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
    cap_seed hs (2,1,8) false (25897277311/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25897277311/31500500000))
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
    cap_seed hs (2,4,5) true (19436687110207/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((19436687110207/31375000000000))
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
    cap_seed hs (0,4,9) true (25897277311/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25897277311/31500500000))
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
    cap_seed hs (0,4,5) true (19497330860207/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((19497330860207/31375000000000))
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
    cap_seed hs (0,3,4) true (51742927687/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51742927687/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (38758014533279/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((38758014533279/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (38811760783279/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((38811760783279/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (11224100014793/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-11224100014793/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,7,8,9⟩
def clause : Clause := [[(-1,[247, 289]), (-1,[248, 279]), (1,[249, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 5 2 7 8 9
def clause : Clause := [[(-1,[278, 459]), (-1,[789, 245]), (1,[289, 457]), (-1,[279, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (-1,[689]), (-1,[679]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,5,7,8,9⟩
def clause : Clause := [[(1,[457, 489]), (-1,[458, 479]), (-1,[459, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 75, 46], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [7, 53, 23], ⟨278, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [6, 48, 47], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [90, 79, 87, 85, 23], ⟨13, true, (118497/1000000)⟩⟩, ⟨.polynomial 4, [91, 77, 89, 85, 22], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [83, 78, 82, 79, 22], ⟨78, true, (72807/500000)⟩⟩, ⟨.polynomial 6, [79, 74, 78, 75, 17], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [94, 68, 91, 71, 28], ⟨123, true, (118333/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (118333/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨78, true, (72807/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (118497/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨278, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 61, 92, 65, 17], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [70, 61, 68, 62, 17], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [69, 61, 68, 62, 18], ⟨278, true, (230777/1000000)⟩⟩, ⟨.polynomial 11, [93, 56, 7, 57, 15], ⟨36, true, (116741/500000)⟩⟩, ⟨.polynomial 12, [4, 60, 75, 61, 15], ⟨234, true, (121583/1000000)⟩⟩, ⟨.polynomial 13, [63, 58, 62, 59, 17], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [64, 57, 62, 61, 19], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 15, [95, 75, 94, 76, 36], ⟨146, true, (1463/10000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (1463/10000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (121583/1000000)⟩, ⟨36, true, (116741/500000)⟩, ⟨278, true, (230777/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 52, 77, 64, 21], ⟨248, true, (56169/500000)⟩⟩, ⟨.polynomial 17, [0, 54, 74, 55, 27], ⟨489, true, (121049/1000000)⟩⟩, ⟨.polynomial 18, [11, 64, 93, 65, 36], ⟨156, true, (231863/1000000)⟩⟩, ⟨.polynomial 19, [68, 50, 61, 58, 23], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 20, [69, 47, 64, 56, 23], ⟨147, true, (145631/1000000)⟩⟩, ⟨.polynomial 21, [96, 62, 87, 67, 20], ⟨569, true, (102863/1000000)⟩⟩, ⟨.polynomial 22, [17, 62, 87, 85, 28], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 23, [92, 46, 88, 51, 23], ⟨68, true, (146487/1000000)⟩⟩]
def state2 : List Endpoint := [⟨68, true, (146487/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨147, true, (145631/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (231863/1000000)⟩, ⟨489, true, (121049/1000000)⟩, ⟨248, true, (56169/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 50, 92, 75, 35], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 25, [16, 47, 90, 77, 31], ⟨79, true, (53249/500000)⟩⟩, ⟨.polynomial 26, [83, 48, 78, 8, 32], ⟨479, true, (233753/1000000)⟩⟩, ⟨.polynomial 27, [8, 114, 72, 112, 73, 111, 31], ⟨26, true, (61639/500000)⟩⟩, ⟨.polynomial 28, [75, 95, 73, 102, 74, 98, 25], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 29, [88, 69, 2, 92, 81, 77, 37], ⟨378, true, (123479/1000000)⟩⟩, ⟨.polynomial 30, [19, 67, 52, 92, 82, 68, 36], ⟨457, true, (123163/1000000)⟩⟩, ⟨.polynomial 31, [53, 91, 82, 66, 83, 65, 29], ⟨469, true, (196509/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (196509/1000000)⟩, ⟨457, true, (123163/1000000)⟩, ⟨378, true, (123479/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨479, true, (233753/1000000)⟩, ⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [114, 61, 78, 102, 107, 76, 31], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 33, [88, 59, 85, 65, 87, 60, 40], ⟨579, true, (10359/100000)⟩⟩, ⟨.polynomial 34, [80, 102, 109, 76, 22, 65, 52], ⟨169, true, (2469/20000)⟩⟩, ⟨.polynomial 35, [30, 59, 86, 102, 26, 60, 46], ⟨267, true, (11943/125000)⟩⟩, ⟨.polynomial 36, [118, 61, 21, 103, 13, 66, 49], ⟨367, true, (2423/25000)⟩⟩, ⟨.polynomial 37, [17, 1, 12, 72, 94, 66, 46], ⟨679, true, (3039/31250)⟩⟩, ⟨.polynomial 38, [88, 67, 77, 1, 85, 73, 43], ⟨567, true, (50199/500000)⟩⟩, ⟨.polynomial 39, [11, 118, 99], ⟨24, true, (154639/500000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (154639/500000)⟩, ⟨567, true, (50199/500000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (2423/25000)⟩, ⟨267, true, (11943/125000)⟩, ⟨169, true, (2469/20000)⟩, ⟨579, true, (10359/100000)⟩, ⟨157, true, (196509/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (154639/500000)⟩, ⟨567, true, (50199/500000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (2423/25000)⟩, ⟨267, true, (11943/125000)⟩, ⟨169, true, (2469/20000)⟩, ⟨579, true, (10359/100000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨469, true, (196509/1000000)⟩, ⟨457, true, (123163/1000000)⟩, ⟨378, true, (123479/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (61639/500000)⟩, ⟨479, true, (233753/1000000)⟩, ⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨68, true, (146487/1000000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨147, true, (145631/1000000)⟩, ⟨146, true, (1463/10000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (116741/500000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨78, true, (72807/500000)⟩, ⟨189, false, (15504941082939/25100000000000)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (19436687110207/31375000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (19497330860207/31375000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742927687/63001000000)⟩, ⟨25, false, (38758014533279/62750000000000)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 24, 25, 26, 28, 30, 31, 34, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 67, 68, 69, 71, 73, 74, 75, 77, 78, 81, 84, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 100, 101, 103, 105, 107, 108, 110, 111, 113, 114, 118, 119, 122, 123, 124, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [43, 11, 79], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 41, [81, 80, 10], ⟨45, true, (309163/1000000)⟩⟩, ⟨.polynomial 42, [82, 78, 20], ⟨14, true, (331631/1000000)⟩⟩, ⟨.polynomial 43, [84, 19, 57], ⟨48, true, (332487/1000000)⟩⟩, ⟨.polynomial 44, [83, 78, 5], ⟨56, true, (143199/500000)⟩⟩, ⟨.polynomial 45, [81, 30, 54], ⟨18, true, (165807/500000)⟩⟩, ⟨.polynomial 46, [76, 10, 61], ⟨247, true, (35193/125000)⟩⟩, ⟨.polynomial 47, [77, 40, 15], ⟨269, false, (293493/500000)⟩⟩]
def state5 : List Endpoint := [⟨269, false, (293493/500000)⟩, ⟨247, true, (35193/125000)⟩, ⟨18, true, (165807/500000)⟩, ⟨56, true, (143199/500000)⟩, ⟨48, true, (332487/1000000)⟩, ⟨14, true, (331631/1000000)⟩, ⟨45, true, (309163/1000000)⟩, ⟨357, false, (293493/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75, 74, 14], ⟨259, true, (28959/100000)⟩⟩, ⟨.polynomial 49, [30, 12, 64], ⟨347, true, (30287/100000)⟩⟩, ⟨.polynomial 50, [70, 68, 27], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 51, [70, 14, 62], ⟨136, true, (7073/25000)⟩⟩, ⟨.polynomial 52, [71, 22, 61], ⟨138, true, (309479/1000000)⟩⟩, ⟨.polynomial 53, [32, 67, 63], ⟨148, true, (3323/10000)⟩⟩, ⟨.polynomial 54, [64, 19, 61], ⟨189, true, (6189/20000)⟩⟩, ⟨.polynomial 55, [63, 17, 62], ⟨789, true, (17703/62500)⟩⟩]
def state6 : List Endpoint := [⟨789, true, (17703/62500)⟩, ⟨189, true, (6189/20000)⟩, ⟨148, true, (3323/10000)⟩, ⟨138, true, (309479/1000000)⟩, ⟨136, true, (7073/25000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (30287/100000)⟩, ⟨259, true, (28959/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [12, 62], ⟨248, true, (65731/500000)⟩⟩, ⟨.polynomial 57, [11, 46], ⟨13, true, (26039/200000)⟩⟩, ⟨.polynomial 58, [15, 60], ⟨15, true, (130179/1000000)⟩⟩, ⟨.polynomial 59, [5, 45], ⟨489, true, (32911/250000)⟩⟩, ⟨.polynomial 60, [83], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 61, [82], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [68, 92, 103, 34, 19, 93], ⟨146, true, (77107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [68, 90, 102, 106, 69, 58], ⟨247, false, (65759/125000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (65759/125000)⟩, ⟨146, true, (77107/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (32911/250000)⟩, ⟨15, true, (130179/1000000)⟩, ⟨13, true, (26039/200000)⟩, ⟨248, true, (65731/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [67, 84, 19, 46, 67], ⟨36, false, (497097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [68, 85, 20, 47, 7, 55], ⟨136, false, (241641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [69, 86, 21, 48, 7, 87], ⟨156, true, (240579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [70, 87, 22, 49, 105, 47], ⟨568, true, (110543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [70, 37, 107, 108, 24, 106], ⟨78, true, (153619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 1, 45, 24, 104, 81, 14], ⟨169, true, (6549/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 14, 44, 1, 28, 87, 86], ⟨457, true, (32571/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 49, 54, 24, 103, 93, 18], ⟨378, true, (20317/125000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (20317/125000)⟩, ⟨457, true, (32571/200000)⟩, ⟨169, true, (6549/40000)⟩, ⟨78, true, (153619/1000000)⟩, ⟨568, true, (110543/1000000)⟩, ⟨156, true, (240579/1000000)⟩, ⟨136, false, (241641/500000)⟩, ⟨36, false, (497097/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 50, 55, 25, 23, 88, 84], ⟨579, true, (125663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [9, 88, 37, 103, 24, 89, 0], ⟨569, true, (133527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [67, 47, 100, 27, 105, 49], ⟨127, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [68, 48, 101, 28, 18, 100], ⟨278, true, (29609/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [69, 49, 102, 29, 68, 16], ⟨789, false, (243991/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [29, 39, 103, 41, 121, 114, 112], ⟨17, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [70, 22, 104, 2, 62, 111], ⟨79, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [71, 23, 105, 3, 22, 72], ⟨247, false, (243149/500000)⟩⟩]
def state9 : List Endpoint := [⟨247, false, (243149/500000)⟩, ⟨79, true, (106999/1000000)⟩, ⟨17, true, (122469/1000000)⟩, ⟨789, false, (243991/500000)⟩, ⟨278, true, (29609/125000)⟩, ⟨127, true, (21569/200000)⟩, ⟨569, true, (133527/1000000)⟩, ⟨579, true, (125663/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨247, false, (243149/500000)⟩, ⟨79, true, (106999/1000000)⟩, ⟨17, true, (122469/1000000)⟩, ⟨789, false, (243991/500000)⟩, ⟨278, true, (29609/125000)⟩, ⟨127, true, (21569/200000)⟩, ⟨569, true, (133527/1000000)⟩, ⟨378, true, (20317/125000)⟩, ⟨457, true, (32571/200000)⟩, ⟨169, true, (6549/40000)⟩, ⟨78, true, (153619/1000000)⟩, ⟨568, true, (110543/1000000)⟩, ⟨156, true, (240579/1000000)⟩, ⟨136, false, (241641/500000)⟩, ⟨36, false, (497097/1000000)⟩, ⟨146, true, (77107/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (32911/250000)⟩, ⟨15, true, (130179/1000000)⟩, ⟨13, true, (26039/200000)⟩, ⟨789, true, (17703/62500)⟩, ⟨136, true, (7073/25000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (30287/100000)⟩, ⟨247, true, (35193/125000)⟩, ⟨56, true, (143199/500000)⟩, ⟨357, false, (293493/500000)⟩, ⟨24, true, (154639/500000)⟩, ⟨567, true, (50199/500000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (2423/25000)⟩, ⟨267, true, (11943/125000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨147, true, (145631/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742927687/63001000000)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 28, 29, 30, 33, 35, 39, 40, 41, 42, 43, 44, 47, 55, 58, 61, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [42, 21, 70, 4, 73, 18], ⟨479, true, (238241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [42, 16, 23, 37, 87, 29, 86], ⟨26, true, (162811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [43, 17, 24, 38, 18, 19], ⟨456, false, (51807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [44, 38, 68, 27, 19, 20], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 16, 26, 70, 88, 24], ⟨36, true, (237827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [45, 17, 27, 71, 56, 24], ⟨56, false, (243381/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [46, 18, 28, 72, 75, 74], ⟨346, true, (56751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [34, 36, 38, 73, 74, 70, 67], ⟨468, true, (122469/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (122469/1000000)⟩, ⟨346, true, (56751/500000)⟩, ⟨56, false, (243381/500000)⟩, ⟨36, true, (237827/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51807/250000)⟩, ⟨26, true, (162811/1000000)⟩, ⟨479, true, (238241/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 66, 39, 73, 76, 23], ⟨147, true, (6529/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [22, 67, 40, 74, 32, 68, 15], ⟨579, true, (138489/1000000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 0,8, false⟩, [13, 64, 40, 65, 20, 87], ⟨68, true, (161539/1000000)⟩⟩, ⟨.polynomial 62, [89, 42], ⟨35, true, (69677/100000)⟩⟩, ⟨.polynomial 63, [73, 42], ⟨249, true, (348549/500000)⟩⟩, ⟨.polynomial 64, [45, 68], ⟨289, true, (347697/500000)⟩⟩, ⟨.polynomial 65, [43, 72], ⟨135, true, (87531/125000)⟩⟩, ⟨.polynomial 66, [13, 98, 89], ⟨24, true, (348811/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (348811/1000000)⟩, ⟨135, true, (87531/125000)⟩, ⟨289, true, (347697/500000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (69677/100000)⟩, ⟨68, true, (161539/1000000)⟩, ⟨579, true, (138489/1000000)⟩, ⟨147, true, (6529/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [11, 99, 9], ⟨34, true, (444329/1000000)⟩⟩, ⟨.polynomial 68, [99, 98, 25], ⟨45, true, (69771/200000)⟩⟩, ⟨.polynomial 69, [101, 7, 10], ⟨48, true, (23563/62500)⟩⟩, ⟨.polynomial 70, [101, 20, 18], ⟨49, true, (2739/6250)⟩⟩, ⟨.polynomial 71, [22, 30, 76], ⟨18, true, (5767/15625)⟩⟩, ⟨.polynomial 72, [92, 91, 11], ⟨259, true, (324489/1000000)⟩⟩, ⟨.polynomial 73, [27, 26, 78], ⟨128, true, (437717/1000000)⟩⟩, ⟨.polynomial 74, [89, 87, 29], ⟨359, true, (319527/1000000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (319527/1000000)⟩, ⟨128, true, (437717/1000000)⟩, ⟨259, true, (324489/1000000)⟩, ⟨18, true, (5767/15625)⟩, ⟨49, true, (2739/6250)⟩, ⟨48, true, (23563/62500)⟩, ⟨45, true, (69771/200000)⟩, ⟨34, true, (444329/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 75, [89, 31, 80], ⟨138, true, (43567/125000)⟩⟩, ⟨.polynomial 76, [86, 17, 80], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 77, [38, 37, 83], ⟨158, true, (222061/500000)⟩⟩, ⟨.polynomial 78, [56, 38, 82], ⟨578, true, (303941/1000000)⟩⟩, ⟨.polynomial 79, [85, 37, 82], ⟨189, true, (13989/40000)⟩⟩, ⟨.polynomial 8, [13, 63, 114, 16, 73], ⟨29, true, (116347/1000000)⟩⟩, ⟨.polynomial 14, [99, 5, 97, 15, 71], ⟨358, true, (123411/1000000)⟩⟩, ⟨.polynomial 80, [106, 92, 105, 22, 31], ⟨146, true, (5123/31250)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (5123/31250)⟩, ⟨358, true, (123411/1000000)⟩, ⟨29, true, (116347/1000000)⟩, ⟨189, true, (13989/40000)⟩, ⟨578, true, (303941/1000000)⟩, ⟨158, true, (222061/500000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨138, true, (43567/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨146, true, (5123/31250)⟩, ⟨358, true, (123411/1000000)⟩, ⟨29, true, (116347/1000000)⟩, ⟨189, true, (13989/40000)⟩, ⟨578, true, (303941/1000000)⟩, ⟨158, true, (222061/500000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨138, true, (43567/125000)⟩, ⟨359, true, (319527/1000000)⟩, ⟨128, true, (437717/1000000)⟩, ⟨259, true, (324489/1000000)⟩, ⟨18, true, (5767/15625)⟩, ⟨49, true, (2739/6250)⟩, ⟨48, true, (23563/62500)⟩, ⟨45, true, (69771/200000)⟩, ⟨34, true, (444329/1000000)⟩, ⟨24, true, (348811/1000000)⟩, ⟨135, true, (87531/125000)⟩, ⟨289, true, (347697/500000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (69677/100000)⟩, ⟨579, true, (138489/1000000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨346, true, (56751/500000)⟩, ⟨56, false, (243381/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51807/250000)⟩, ⟨479, true, (238241/1000000)⟩, ⟨247, false, (243149/500000)⟩, ⟨136, false, (241641/500000)⟩, ⟨36, false, (497097/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (17703/62500)⟩, ⟨136, true, (7073/25000)⟩, ⟨247, true, (35193/125000)⟩, ⟨56, true, (143199/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742927687/63001000000)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 31, 32, 45, 46, 49, 53, 54, 57, 58, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 81, [62, 27, 61, 6, 25], ⟨489, true, (92939/500000)⟩⟩, ⟨.polynomial 82, [36, 2, 78, 66, 52], ⟨568, true, (113961/1000000)⟩⟩, ⟨.polynomial 83, [69, 60, 66, 2, 31], ⟨147, true, (20637/125000)⟩⟩, ⟨.polynomial 84, [83, 74, 38, 75, 29], ⟨26, true, (85133/500000)⟩⟩, ⟨.polynomial 85, [83, 74, 82, 38, 29], ⟨27, true, (127343/1000000)⟩⟩, ⟨.polynomial 86, [84, 41, 83, 2, 30], ⟨17, true, (1921/15625)⟩⟩, ⟨.polynomial 87, [85, 10, 84, 12, 31], ⟨78, true, (26027/125000)⟩⟩, ⟨.polynomial 88, [86, 28, 85, 34, 32], ⟨79, true, (64043/500000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (64043/500000)⟩, ⟨78, true, (26027/125000)⟩, ⟨17, true, (1921/15625)⟩, ⟨27, true, (127343/1000000)⟩, ⟨26, true, (85133/500000)⟩, ⟨147, true, (20637/125000)⟩, ⟨568, true, (113961/1000000)⟩, ⟨489, true, (92939/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [10, 11, 84, 26, 53], ⟨129, true, (120207/1000000)⟩⟩, ⟨.polynomial 26, [28, 41, 78, 8, 51], ⟨479, true, (61249/250000)⟩⟩, ⟨.polynomial 89, [42, 26, 28, 89, 79, 23, 58], ⟨278, true, (15093/62500)⟩⟩, ⟨.polynomial 90, [44, 90, 69, 26, 75, 91, 61], ⟨367, true, (101307/1000000)⟩⟩, ⟨.polynomial 91, [67, 24, 44, 92, 66, 91, 61], ⟨679, true, (20119/200000)⟩⟩, ⟨.polynomial 92, [24, 82, 16, 8, 89, 2, 58], ⟨127, true, (23119/200000)⟩⟩, ⟨.polynomial 32, [34, 72, 79, 8, 49, 78, 44], ⟨157, true, (103469/500000)⟩⟩, ⟨.polynomial 93, [35, 72, 80, 26, 50, 22, 52], ⟨36, true, (24223/100000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (24223/100000)⟩, ⟨157, true, (103469/500000)⟩, ⟨127, true, (23119/200000)⟩, ⟨679, true, (20119/200000)⟩, ⟨367, true, (101307/1000000)⟩, ⟨278, true, (15093/62500)⟩, ⟨479, true, (61249/250000)⟩, ⟨129, true, (120207/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 94, [51, 72, 91, 21, 94, 73, 62], ⟨567, true, (101711/1000000)⟩⟩, ⟨.polynomial 95, [89, 73, 77, 26, 51, 74, 55], ⟨267, true, (627/6250)⟩⟩, ⟨.polynomial 96, [32, 73, 96, 40, 97, 16, 43], ⟨68, true, (99497/500000)⟩⟩, ⟨.polynomial 39, [15, 99, 91], ⟨24, true, (178133/500000)⟩⟩, ⟨.polynomial 43, [100, 1, 42], ⟨48, true, (414463/1000000)⟩⟩, ⟨.polynomial 44, [99, 96, 4], ⟨56, true, (287711/1000000)⟩⟩, ⟨.polynomial 97, [16, 97, 80], ⟨16, true, (19309/62500)⟩⟩, ⟨.polynomial 45, [17, 16, 79], ⟨18, true, (2651/6250)⟩⟩]
def state16 : List Endpoint := [⟨18, true, (2651/6250)⟩, ⟨16, true, (19309/62500)⟩, ⟨56, true, (287711/1000000)⟩, ⟨48, true, (414463/1000000)⟩, ⟨24, true, (178133/500000)⟩, ⟨68, true, (99497/500000)⟩, ⟨267, true, (627/6250)⟩, ⟨567, true, (101711/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 98, [99, 16, 11], ⟨69, true, (321681/1000000)⟩⟩, ⟨.polynomial 46, [97, 7, 85], ⟨247, true, (3579/12500)⟩⟩, ⟨.polynomial 99, [12, 8, 84], ⟨126, true, (61783/200000)⟩⟩, ⟨.polynomial 100, [92, 15, 10], ⟨357, true, (148009/500000)⟩⟩, ⟨.polynomial 51, [92, 16, 86], ⟨136, true, (287307/1000000)⟩⟩, ⟨.polynomial 101, [12, 27, 84], ⟨578, true, (4823/15625)⟩⟩, ⟨.polynomial 55, [85, 17, 84], ⟨789, true, (57319/200000)⟩⟩, ⟨.polynomial 56, [10, 84], ⟨248, true, (1311/8000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (1311/8000)⟩, ⟨789, true, (57319/200000)⟩, ⟨578, true, (4823/15625)⟩, ⟨136, true, (287307/1000000)⟩, ⟨357, true, (148009/500000)⟩, ⟨126, true, (61783/200000)⟩, ⟨247, true, (3579/12500)⟩, ⟨69, true, (321681/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [8, 71], ⟨13, true, (16653/100000)⟩⟩, ⟨.polynomial 102, [10, 57], ⟨15, true, (80971/500000)⟩⟩, ⟨.polynomial 61, [51], ⟨345, false, (37469/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [86, 100, 13, 19, 86], ⟨36, false, (61973/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [87, 101, 14, 20, 3, 76], ⟨136, false, (239057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [88, 102, 15, 21, 3, 54], ⟨156, true, (772/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [89, 103, 16, 22, 115, 39], ⟨568, true, (57073/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [86, 0, 20, 17, 115, 98, 42], ⟨169, true, (17727/100000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (17727/100000)⟩, ⟨568, true, (57073/500000)⟩, ⟨156, true, (772/3125)⟩, ⟨136, false, (239057/500000)⟩, ⟨36, false, (61973/125000)⟩, ⟨345, false, (37469/125000)⟩, ⟨15, true, (80971/500000)⟩, ⟨13, true, (16653/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨169, true, (17727/100000)⟩, ⟨568, true, (57073/500000)⟩, ⟨156, true, (772/3125)⟩, ⟨136, false, (239057/500000)⟩, ⟨36, false, (61973/125000)⟩, ⟨345, false, (37469/125000)⟩, ⟨13, true, (16653/100000)⟩, ⟨248, true, (1311/8000)⟩, ⟨789, true, (57319/200000)⟩, ⟨578, true, (4823/15625)⟩, ⟨136, true, (287307/1000000)⟩, ⟨357, true, (148009/500000)⟩, ⟨126, true, (61783/200000)⟩, ⟨247, true, (3579/12500)⟩, ⟨69, true, (321681/1000000)⟩, ⟨18, true, (2651/6250)⟩, ⟨56, true, (287711/1000000)⟩, ⟨24, true, (178133/500000)⟩, ⟨68, true, (99497/500000)⟩, ⟨267, true, (627/6250)⟩, ⟨567, true, (101711/1000000)⟩, ⟨157, true, (103469/500000)⟩, ⟨127, true, (23119/200000)⟩, ⟨679, true, (20119/200000)⟩, ⟨367, true, (101307/1000000)⟩, ⟨479, true, (61249/250000)⟩, ⟨129, true, (120207/1000000)⟩, ⟨79, true, (64043/500000)⟩, ⟨78, true, (26027/125000)⟩, ⟨147, true, (20637/125000)⟩, ⟨489, true, (92939/500000)⟩, ⟨146, true, (5123/31250)⟩, ⟨358, true, (123411/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨138, true, (43567/125000)⟩, ⟨359, true, (319527/1000000)⟩, ⟨259, true, (324489/1000000)⟩, ⟨45, true, (69771/200000)⟩, ⟨289, true, (347697/500000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (69677/100000)⟩, ⟨579, true, (138489/1000000)⟩, ⟨346, true, (56751/500000)⟩, ⟨247, false, (243149/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742927687/63001000000)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 37, 39, 40, 41, 46, 47, 48, 50, 54, 58, 59, 60, 61, 63, 68, 71, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [55, 9, 28, 84, 59, 32], ⟨357, false, (70273/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [54, 63, 15, 19, 38, 71, 70], ⟨456, true, (120147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 10, 29, 30, 39, 72, 71], ⟨457, true, (176659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 34, 15, 82, 84, 77, 37], ⟨368, true, (120113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 33, 26, 17, 85, 78, 38], ⟨378, true, (88237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [48, 73, 24, 84, 85, 34], ⟨146, true, (82147/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [49, 74, 25, 85, 42, 75, 47], ⟨569, true, (145969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [58, 32, 84, 20, 14, 45], ⟨278, true, (61137/250000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (61137/250000)⟩, ⟨569, true, (145969/1000000)⟩, ⟨146, true, (82147/500000)⟩, ⟨378, true, (88237/500000)⟩, ⟨368, true, (120113/1000000)⟩, ⟨457, true, (176659/1000000)⟩, ⟨456, true, (120147/1000000)⟩, ⟨357, false, (70273/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [58, 16, 85, 0, 95, 23, 91], ⟨17, true, (128137/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [59, 17, 86, 1, 16, 60], ⟨247, false, (59939/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [60, 18, 87, 2, 49, 40], ⟨479, true, (123829/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 5, 21, 53, 99, 28, 98], ⟨26, true, (5603/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 14, 22, 85, 52, 18], ⟨36, true, (15379/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [61, 15, 23, 86, 89, 88], ⟨346, true, (2853/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [62, 35, 86, 25, 19, 58], ⟨457, false, (272057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 35, 39, 88, 89, 85, 48], ⟨468, true, (32161/250000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (32161/250000)⟩, ⟨457, false, (272057/1000000)⟩, ⟨346, true, (2853/25000)⟩, ⟨36, true, (15379/62500)⟩, ⟨26, true, (5603/31250)⟩, ⟨479, true, (123829/500000)⟩, ⟨247, false, (59939/125000)⟩, ⟨17, true, (128137/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 82, 40, 88, 91, 10], ⟨147, true, (3339/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 83, 41, 89, 52, 84, 10], ⟨579, true, (29473/200000)⟩⟩, ⟨.polynomial 62, [100, 42], ⟨35, true, (701157/1000000)⟩⟩, ⟨.polynomial 63, [87, 42], ⟨249, true, (140089/200000)⟩⟩, ⟨.polynomial 64, [39, 83], ⟨289, true, (70017/100000)⟩⟩, ⟨.polynomial 65, [41, 87], ⟨135, true, (701561/1000000)⟩⟩, ⟨.polynomial 66, [10, 108, 101], ⟨24, true, (22831/62500)⟩⟩, ⟨.polynomial 67, [10, 109, 9], ⟨34, true, (7081/15625)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (7081/15625)⟩, ⟨24, true, (22831/62500)⟩, ⟨135, true, (701561/1000000)⟩, ⟨289, true, (70017/100000)⟩, ⟨249, true, (140089/200000)⟩, ⟨35, true, (701157/1000000)⟩, ⟨579, true, (29473/200000)⟩, ⟨147, true, (3339/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [109, 108, 21], ⟨45, true, (362659/1000000)⟩⟩, ⟨.polynomial 103, [110, 16, 8], ⟨14, true, (388087/1000000)⟩⟩, ⟨.polynomial 69, [112, 44, 10], ⟨48, true, (210319/500000)⟩⟩, ⟨.polynomial 70, [112, 54, 16], ⟨49, true, (58593/125000)⟩⟩, ⟨.polynomial 104, [19, 110, 94], ⟨16, true, (314137/1000000)⟩⟩, ⟨.polynomial 71, [20, 57, 93], ⟨18, true, (429353/1000000)⟩⟩, ⟨.polynomial 72, [108, 107, 12], ⟨259, true, (66673/200000)⟩⟩, ⟨.polynomial 73, [53, 23, 95], ⟨128, true, (453143/1000000)⟩⟩]
def state22 : List Endpoint := [⟨128, true, (453143/1000000)⟩, ⟨259, true, (66673/200000)⟩, ⟨18, true, (429353/1000000)⟩, ⟨16, true, (314137/1000000)⟩, ⟨49, true, (58593/125000)⟩, ⟨48, true, (210319/500000)⟩, ⟨14, true, (388087/1000000)⟩, ⟨45, true, (362659/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨128, true, (453143/1000000)⟩, ⟨259, true, (66673/200000)⟩, ⟨18, true, (429353/1000000)⟩, ⟨16, true, (314137/1000000)⟩, ⟨49, true, (58593/125000)⟩, ⟨48, true, (210319/500000)⟩, ⟨14, true, (388087/1000000)⟩, ⟨45, true, (362659/1000000)⟩, ⟨34, true, (7081/15625)⟩, ⟨24, true, (22831/62500)⟩, ⟨135, true, (701561/1000000)⟩, ⟨289, true, (70017/100000)⟩, ⟨249, true, (140089/200000)⟩, ⟨35, true, (701157/1000000)⟩, ⟨579, true, (29473/200000)⟩, ⟨147, true, (3339/20000)⟩, ⟨468, true, (32161/250000)⟩, ⟨457, false, (272057/1000000)⟩, ⟨479, true, (123829/500000)⟩, ⟨247, false, (59939/125000)⟩, ⟨17, true, (128137/1000000)⟩, ⟨569, true, (145969/1000000)⟩, ⟨146, true, (82147/500000)⟩, ⟨378, true, (88237/500000)⟩, ⟨368, true, (120113/1000000)⟩, ⟨456, true, (120147/1000000)⟩, ⟨169, true, (17727/100000)⟩, ⟨568, true, (57073/500000)⟩, ⟨156, true, (772/3125)⟩, ⟨136, false, (239057/500000)⟩, ⟨36, false, (61973/125000)⟩, ⟨345, false, (37469/125000)⟩, ⟨13, true, (16653/100000)⟩, ⟨789, true, (57319/200000)⟩, ⟨136, true, (287307/1000000)⟩, ⟨247, true, (3579/12500)⟩, ⟨56, true, (287711/1000000)⟩, ⟨567, true, (101711/1000000)⟩, ⟨129, true, (120207/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742927687/63001000000)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 40, 42, 45, 48, 52, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [68, 66, 21], ⟨359, true, (331969/1000000)⟩⟩, ⟨.polynomial 75, [68, 24, 60], ⟨138, true, (181237/500000)⟩⟩, ⟨.polynomial 105, [24, 18, 62], ⟨148, true, (192969/500000)⟩⟩, ⟨.polynomial 76, [66, 19, 61], ⟨478, true, (78661/250000)⟩⟩, ⟨.polynomial 77, [32, 31, 64], ⟨158, true, (227093/500000)⟩⟩, ⟨.polynomial 78, [42, 32, 63], ⟨578, true, (308857/1000000)⟩⟩, ⟨.polynomial 79, [66, 32, 63], ⟨189, true, (36327/100000)⟩⟩, ⟨.polynomial 8, [16, 45, 89, 19, 54], ⟨29, true, (124419/1000000)⟩⟩]
def state23 : List Endpoint := [⟨29, true, (124419/1000000)⟩, ⟨189, true, (36327/100000)⟩, ⟨578, true, (308857/1000000)⟩, ⟨158, true, (227093/500000)⟩, ⟨478, true, (78661/250000)⟩, ⟨148, true, (192969/500000)⟩, ⟨138, true, (181237/500000)⟩, ⟨359, true, (331969/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [21, 42, 40, 76, 51], ⟨36, true, (123751/500000)⟩⟩, ⟨.polynomial 14, [80, 7, 78, 19, 53], ⟨358, true, (62757/500000)⟩⟩, ⟨.polynomial 80, [85, 73, 84, 25, 29], ⟨146, true, (83489/500000)⟩⟩, ⟨.polynomial 81, [76, 29, 75, 7, 28], ⟨489, true, (192217/1000000)⟩⟩, ⟨.polynomial 106, [25, 77, 19, 2, 62], ⟨345, true, (15791/125000)⟩⟩, ⟨.polynomial 83, [83, 74, 80, 2, 42], ⟨147, true, (10467/62500)⟩⟩, ⟨.polynomial 85, [94, 87, 93, 49, 31], ⟨27, true, (64833/500000)⟩⟩, ⟨.polynomial 87, [95, 9, 94, 11, 32], ⟨78, true, (213137/1000000)⟩⟩]
def state24 : List Endpoint := [⟨78, true, (213137/1000000)⟩, ⟨27, true, (64833/500000)⟩, ⟨147, true, (10467/62500)⟩, ⟨345, true, (15791/125000)⟩, ⟨489, true, (192217/1000000)⟩, ⟨146, true, (83489/500000)⟩, ⟨358, true, (62757/500000)⟩, ⟨36, true, (123751/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [96, 30, 95, 34, 33], ⟨79, true, (67517/500000)⟩⟩, ⟨.polynomial 24, [9, 10, 95, 28, 65], ⟨129, true, (125857/1000000)⟩⟩, ⟨.polynomial 89, [51, 27, 29, 98, 90, 23, 69], ⟨278, true, (254131/1000000)⟩⟩, ⟨.polynomial 107, [29, 100, 53, 26, 87, 25, 74], ⟨156, true, (1001/4000)⟩⟩, ⟨.polynomial 90, [54, 100, 81, 28, 87, 101, 73], ⟨367, true, (51471/500000)⟩⟩, ⟨.polynomial 91, [79, 25, 54, 102, 78, 101, 73], ⟨679, true, (13097/125000)⟩⟩, ⟨.polynomial 92, [24, 94, 15, 7, 100, 3, 70], ⟨127, true, (126261/1000000)⟩⟩, ⟨.polynomial 108, [30, 47, 88, 14, 28, 91, 73], ⟨346, true, (12059/100000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (12059/100000)⟩, ⟨127, true, (126261/1000000)⟩, ⟨679, true, (13097/125000)⟩, ⟨367, true, (51471/500000)⟩, ⟨156, true, (1001/4000)⟩, ⟨278, true, (254131/1000000)⟩, ⟨129, true, (125857/1000000)⟩, ⟨79, true, (67517/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 109, [21, 92, 22, 49, 93, 4, 68], ⟨568, true, (117189/1000000)⟩⟩, ⟨.polynomial 32, [38, 86, 93, 45, 61, 92, 55], ⟨157, true, (209529/1000000)⟩⟩, ⟨.polynomial 93, [39, 86, 94, 28, 62, 24, 66], ⟨36, true, (254991/1000000)⟩⟩, ⟨.polynomial 94, [63, 86, 104, 22, 106, 87, 76], ⟨567, true, (25779/250000)⟩⟩, ⟨.polynomial 95, [102, 87, 91, 28, 63, 88, 69], ⟨267, true, (20563/200000)⟩⟩, ⟨.polynomial 96, [36, 87, 108, 45, 109, 4, 46], ⟨68, true, (104003/500000)⟩⟩, ⟨.polynomial 110, [84, 37, 61], ⟨34, false, (203397/250000)⟩⟩, ⟨.polynomial 111, [4, 112, 7], ⟨34, true, (468581/1000000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (468581/1000000)⟩, ⟨34, false, (203397/250000)⟩, ⟨68, true, (104003/500000)⟩, ⟨267, true, (20563/200000)⟩, ⟨567, true, (25779/250000)⟩, ⟨36, true, (254991/1000000)⟩, ⟨157, true, (209529/1000000)⟩, ⟨568, true, (117189/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (468581/1000000)⟩, ⟨34, false, (203397/250000)⟩, ⟨68, true, (104003/500000)⟩, ⟨267, true, (20563/200000)⟩, ⟨567, true, (25779/250000)⟩, ⟨36, true, (254991/1000000)⟩, ⟨157, true, (209529/1000000)⟩, ⟨568, true, (117189/1000000)⟩, ⟨346, true, (12059/100000)⟩, ⟨127, true, (126261/1000000)⟩, ⟨679, true, (13097/125000)⟩, ⟨367, true, (51471/500000)⟩, ⟨156, true, (1001/4000)⟩, ⟨278, true, (254131/1000000)⟩, ⟨129, true, (125857/1000000)⟩, ⟨79, true, (67517/500000)⟩, ⟨78, true, (213137/1000000)⟩, ⟨147, true, (10467/62500)⟩, ⟨345, true, (15791/125000)⟩, ⟨489, true, (192217/1000000)⟩, ⟨146, true, (83489/500000)⟩, ⟨358, true, (62757/500000)⟩, ⟨29, true, (124419/1000000)⟩, ⟨189, true, (36327/100000)⟩, ⟨478, true, (78661/250000)⟩, ⟨138, true, (181237/500000)⟩, ⟨359, true, (331969/1000000)⟩, ⟨259, true, (66673/200000)⟩, ⟨16, true, (314137/1000000)⟩, ⟨45, true, (362659/1000000)⟩, ⟨24, true, (22831/62500)⟩, ⟨135, true, (701561/1000000)⟩, ⟨249, true, (140089/200000)⟩, ⟨579, true, (29473/200000)⟩, ⟨468, true, (32161/250000)⟩, ⟨247, false, (59939/125000)⟩, ⟨17, true, (128137/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 28, 30, 31, 33, 35, 39, 41, 42, 44, 46, 48, 51, 52, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [76, 2, 34], ⟨48, true, (8593/20000)⟩⟩, ⟨.polynomial 44, [75, 73, 5], ⟨56, true, (72279/250000)⟩⟩, ⟨.polynomial 45, [38, 18, 57], ⟨18, true, (217137/500000)⟩⟩, ⟨.polynomial 98, [75, 18, 13], ⟨69, true, (33281/100000)⟩⟩, ⟨.polynomial 46, [73, 7, 63], ⟨247, true, (57763/200000)⟩⟩, ⟨.polynomial 99, [14, 8, 62], ⟨126, true, (80519/250000)⟩⟩, ⟨.polynomial 112, [15, 19, 61], ⟨128, true, (29587/62500)⟩⟩, ⟨.polynomial 100, [71, 18, 11], ⟨357, true, (149529/500000)⟩⟩]
def state27 : List Endpoint := [⟨357, true, (149529/500000)⟩, ⟨128, true, (29587/62500)⟩, ⟨126, true, (80519/250000)⟩, ⟨247, true, (57763/200000)⟩, ⟨69, true, (33281/100000)⟩, ⟨18, true, (217137/500000)⟩, ⟨56, true, (72279/250000)⟩, ⟨48, true, (8593/20000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [71, 19, 65], ⟨136, true, (144471/500000)⟩⟩, ⟨.polynomial 113, [21, 16, 65], ⟨158, true, (460439/1000000)⟩⟩, ⟨.polynomial 101, [14, 17, 64], ⟨578, true, (62661/200000)⟩⟩, ⟨.polynomial 55, [65, 21, 64], ⟨789, true, (36347/125000)⟩⟩, ⟨.polynomial 56, [11, 64], ⟨248, true, (4247/25000)⟩⟩, ⟨.polynomial 57, [10, 53], ⟨13, true, (170501/1000000)⟩⟩, ⟨.polynomial 61, [32], ⟨135, false, (109209/125000)⟩⟩, ⟨.polynomial 61, [46], ⟨345, false, (298439/1000000)⟩⟩]
def state28 : List Endpoint := [⟨345, false, (298439/1000000)⟩, ⟨135, false, (109209/125000)⟩, ⟨13, true, (170501/1000000)⟩, ⟨248, true, (4247/25000)⟩, ⟨789, true, (36347/125000)⟩, ⟨578, true, (62661/200000)⟩, ⟨158, true, (460439/1000000)⟩, ⟨136, true, (144471/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [67, 80, 14, 21, 67], ⟨36, false, (494379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [68, 81, 15, 22, 3, 2], ⟨136, false, (59337/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 25, 20, 16, 91, 76, 41], ⟨169, true, (182149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 8, 35, 93, 70, 40], ⟨357, false, (6963/12500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [65, 73, 16, 22, 42, 62], ⟨269, false, (562287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 74, 17, 23, 50, 82, 81], ⟨456, true, (30403/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 10, 37, 38, 51, 83, 82], ⟨457, true, (182459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 43, 17, 92, 94, 88, 48], ⟨368, true, (15199/125000)⟩⟩]
def state29 : List Endpoint := [⟨368, true, (15199/125000)⟩, ⟨457, true, (182459/1000000)⟩, ⟨456, true, (30403/250000)⟩, ⟨269, false, (562287/1000000)⟩, ⟨357, false, (6963/12500)⟩, ⟨169, true, (182149/1000000)⟩, ⟨136, false, (59337/125000)⟩, ⟨36, false, (494379/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 41, 33, 19, 95, 89, 49], ⟨378, true, (90897/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [60, 84, 28, 94, 95, 42], ⟨146, true, (4177/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [61, 85, 29, 95, 53, 86, 59], ⟨569, true, (75081/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 37, 94, 30, 104, 55, 100], ⟨17, true, (5183/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [70, 16, 95, 41, 15, 71], ⟨247, false, (474693/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [71, 17, 96, 42, 61, 48], ⟨479, true, (252767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [71, 4, 21, 38, 108, 60, 107], ⟨26, true, (45691/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [16, 37, 94, 23, 15, 68], ⟨457, false, (135807/500000)⟩⟩]
def state30 : List Endpoint := [⟨457, false, (135807/500000)⟩, ⟨26, true, (45691/250000)⟩, ⟨479, true, (252767/1000000)⟩, ⟨247, false, (474693/1000000)⟩, ⟨17, true, (5183/40000)⟩, ⟨569, true, (75081/500000)⟩, ⟨146, true, (4177/25000)⟩, ⟨378, true, (90897/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 36, 43, 96, 97, 93, 56], ⟨468, true, (32501/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 90, 44, 96, 99, 7], ⟨147, true, (84349/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 91, 45, 97, 60, 92, 7], ⟨579, true, (18877/125000)⟩⟩, ⟨.polynomial 62, [107, 46], ⟨35, true, (87849/125000)⟩⟩, ⟨.polynomial 63, [95, 46], ⟨249, true, (352313/500000)⟩⟩, ⟨.polynomial 64, [40, 91], ⟨289, true, (140533/200000)⟩⟩, ⟨.polynomial 65, [42, 95], ⟨135, true, (351483/500000)⟩⟩, ⟨.polynomial 66, [8, 115, 108], ⟨24, true, (92191/250000)⟩⟩]
def state31 : List Endpoint := [⟨24, true, (92191/250000)⟩, ⟨135, true, (351483/500000)⟩, ⟨289, true, (140533/200000)⟩, ⟨249, true, (352313/500000)⟩, ⟨35, true, (87849/125000)⟩, ⟨579, true, (18877/125000)⟩, ⟨147, true, (84349/500000)⟩, ⟨468, true, (32501/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨24, true, (92191/250000)⟩, ⟨135, true, (351483/500000)⟩, ⟨289, true, (140533/200000)⟩, ⟨249, true, (352313/500000)⟩, ⟨35, true, (87849/125000)⟩, ⟨579, true, (18877/125000)⟩, ⟨147, true, (84349/500000)⟩, ⟨468, true, (32501/250000)⟩, ⟨457, false, (135807/500000)⟩, ⟨479, true, (252767/1000000)⟩, ⟨247, false, (474693/1000000)⟩, ⟨17, true, (5183/40000)⟩, ⟨569, true, (75081/500000)⟩, ⟨146, true, (4177/25000)⟩, ⟨378, true, (90897/500000)⟩, ⟨368, true, (15199/125000)⟩, ⟨457, true, (182459/1000000)⟩, ⟨456, true, (30403/250000)⟩, ⟨169, true, (182149/1000000)⟩, ⟨136, false, (59337/125000)⟩, ⟨36, false, (494379/1000000)⟩, ⟨345, false, (298439/1000000)⟩, ⟨789, true, (36347/125000)⟩, ⟨578, true, (62661/200000)⟩, ⟨158, true, (460439/1000000)⟩, ⟨136, true, (144471/500000)⟩, ⟨128, true, (29587/62500)⟩, ⟨247, true, (57763/200000)⟩, ⟨56, true, (72279/250000)⟩, ⟨34, true, (468581/1000000)⟩, ⟨34, false, (203397/250000)⟩, ⟨68, true, (104003/500000)⟩, ⟨36, true, (254991/1000000)⟩, ⟨157, true, (209529/1000000)⟩, ⟨129, true, (125857/1000000)⟩, ⟨79, true, (67517/500000)⟩, ⟨78, true, (213137/1000000)⟩, ⟨345, true, (15791/125000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 28, 29, 30, 31, 33, 35, 38, 40, 41, 42, 45, 46, 54, 55, 56, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [76, 75, 16], ⟨45, true, (368459/1000000)⟩⟩, ⟨.polynomial 103, [77, 12, 7], ⟨14, true, (391273/1000000)⟩⟩, ⟨.polynomial 69, [79, 33, 9], ⟨48, true, (43101/100000)⟩⟩, ⟨.polynomial 70, [79, 38, 12], ⟨49, true, (480801/1000000)⟩⟩, ⟨.polynomial 71, [15, 40, 60], ⟨18, true, (6808/15625)⟩⟩, ⟨.polynomial 72, [74, 73, 10], ⟨259, true, (42127/125000)⟩⟩, ⟨.polynomial 74, [71, 69, 18], ⟨359, true, (168081/500000)⟩⟩, ⟨.polynomial 75, [71, 21, 63], ⟨138, true, (183897/500000)⟩⟩]
def state32 : List Endpoint := [⟨138, true, (183897/500000)⟩, ⟨359, true, (168081/500000)⟩, ⟨259, true, (42127/125000)⟩, ⟨18, true, (6808/15625)⟩, ⟨49, true, (480801/1000000)⟩, ⟨48, true, (43101/100000)⟩, ⟨14, true, (391273/1000000)⟩, ⟨45, true, (368459/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 105, [21, 15, 65], ⟨148, true, (97521/250000)⟩⟩, ⟨.polynomial 76, [69, 16, 64], ⟨478, true, (79001/250000)⟩⟩, ⟨.polynomial 79, [67, 28, 64], ⟨189, true, (368149/1000000)⟩⟩, ⟨.polynomial 8, [11, 45, 89, 14, 56], ⟨29, true, (25543/200000)⟩⟩, ⟨.polynomial 14, [49, 4, 78, 13, 54], ⟨358, true, (127597/1000000)⟩⟩, ⟨.polynomial 80, [84, 73, 83, 19, 23], ⟨146, true, (21127/125000)⟩⟩, ⟨.polynomial 81, [76, 23, 75, 4, 22], ⟨489, true, (38949/200000)⟩⟩, ⟨.polynomial 106, [19, 77, 14, 2, 63], ⟨345, true, (8013/62500)⟩⟩]
def state33 : List Endpoint := [⟨345, true, (8013/62500)⟩, ⟨489, true, (38949/200000)⟩, ⟨146, true, (21127/125000)⟩, ⟨358, true, (127597/1000000)⟩, ⟨29, true, (25543/200000)⟩, ⟨189, true, (368149/1000000)⟩, ⟨478, true, (79001/250000)⟩, ⟨148, true, (97521/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 83, [83, 74, 80, 2, 35], ⟨147, true, (169077/1000000)⟩⟩, ⟨.polynomial 85, [93, 86, 92, 44, 25], ⟨27, true, (32683/250000)⟩⟩, ⟨.polynomial 86, [94, 51, 93, 1, 26], ⟨17, true, (129633/1000000)⟩⟩, ⟨.polynomial 87, [95, 42, 94, 9, 27], ⟨78, true, (215473/1000000)⟩⟩, ⟨.polynomial 88, [96, 25, 95, 29, 28], ⟨79, true, (69127/500000)⟩⟩, ⟨.polynomial 89, [43, 21, 23, 97, 89, 18, 70], ⟨278, true, (258671/1000000)⟩⟩, ⟨.polynomial 107, [23, 99, 47, 21, 87, 20, 52], ⟨156, true, (255937/1000000)⟩⟩, ⟨.polynomial 90, [48, 99, 81, 52, 87, 100, 74], ⟨367, true, (52523/500000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (52523/500000)⟩, ⟨156, true, (255937/1000000)⟩, ⟨278, true, (258671/1000000)⟩, ⟨79, true, (69127/500000)⟩, ⟨78, true, (215473/1000000)⟩, ⟨17, true, (129633/1000000)⟩, ⟨27, true, (32683/250000)⟩, ⟨147, true, (169077/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 91, [79, 20, 46, 101, 78, 100, 74], ⟨679, true, (53391/500000)⟩⟩, ⟨.polynomial 92, [20, 93, 14, 7, 99, 3, 71], ⟨127, true, (128587/1000000)⟩⟩, ⟨.polynomial 108, [25, 41, 88, 58, 23, 91, 74], ⟨346, true, (61951/500000)⟩⟩, ⟨.polynomial 109, [18, 92, 19, 44, 93, 4, 69], ⟨568, true, (14947/125000)⟩⟩, ⟨.polynomial 32, [32, 86, 93, 9, 56, 92, 48], ⟨157, true, (105489/500000)⟩⟩, ⟨.polynomial 93, [33, 86, 94, 24, 57, 21, 68], ⟨36, true, (258389/1000000)⟩⟩, ⟨.polynomial 94, [58, 86, 103, 54, 105, 87, 77], ⟨567, true, (52031/500000)⟩⟩, ⟨.polynomial 95, [101, 87, 91, 57, 58, 88, 71], ⟨267, true, (13203/125000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (13203/125000)⟩, ⟨567, true, (52031/500000)⟩, ⟨36, true, (258389/1000000)⟩, ⟨157, true, (105489/500000)⟩, ⟨568, true, (14947/125000)⟩, ⟨346, true, (61951/500000)⟩, ⟨127, true, (128587/1000000)⟩, ⟨679, true, (53391/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨267, true, (13203/125000)⟩, ⟨567, true, (52031/500000)⟩, ⟨36, true, (258389/1000000)⟩, ⟨157, true, (105489/500000)⟩, ⟨568, true, (14947/125000)⟩, ⟨346, true, (61951/500000)⟩, ⟨127, true, (128587/1000000)⟩, ⟨679, true, (53391/500000)⟩, ⟨367, true, (52523/500000)⟩, ⟨156, true, (255937/1000000)⟩, ⟨278, true, (258671/1000000)⟩, ⟨79, true, (69127/500000)⟩, ⟨78, true, (215473/1000000)⟩, ⟨17, true, (129633/1000000)⟩, ⟨147, true, (169077/1000000)⟩, ⟨345, true, (8013/62500)⟩, ⟨489, true, (38949/200000)⟩, ⟨146, true, (21127/125000)⟩, ⟨358, true, (127597/1000000)⟩, ⟨29, true, (25543/200000)⟩, ⟨189, true, (368149/1000000)⟩, ⟨478, true, (79001/250000)⟩, ⟨138, true, (183897/500000)⟩, ⟨359, true, (168081/500000)⟩, ⟨259, true, (42127/125000)⟩, ⟨45, true, (368459/1000000)⟩, ⟨24, true, (92191/250000)⟩, ⟨135, true, (351483/500000)⟩, ⟨249, true, (352313/500000)⟩, ⟨579, true, (18877/125000)⟩, ⟨468, true, (32501/250000)⟩, ⟨457, false, (135807/500000)⟩, ⟨247, false, (474693/1000000)⟩, ⟨345, false, (298439/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 31, 32, 33, 35, 37, 39, 40, 42, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 96, [25, 51, 71, 30, 72, 4, 31], ⟨68, true, (42323/200000)⟩⟩, ⟨.polynomial 110, [49, 26, 34], ⟨34, false, (32259/40000)⟩⟩, ⟨.polynomial 111, [4, 75, 7], ⟨34, true, (475291/1000000)⟩⟩, ⟨.polynomial 43, [76, 2, 33], ⟨48, true, (434619/1000000)⟩⟩, ⟨.polynomial 44, [75, 73, 5], ⟨56, true, (145031/500000)⟩⟩, ⟨.polynomial 97, [18, 74, 59], ⟨16, true, (315633/1000000)⟩⟩, ⟨.polynomial 45, [19, 18, 58], ⟨18, true, (219053/500000)⟩⟩, ⟨.polynomial 98, [76, 18, 14], ⟨69, true, (84509/250000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (84509/250000)⟩, ⟨18, true, (219053/500000)⟩, ⟨16, true, (315633/1000000)⟩, ⟨56, true, (145031/500000)⟩, ⟨48, true, (434619/1000000)⟩, ⟨34, true, (475291/1000000)⟩, ⟨34, false, (32259/40000)⟩, ⟨68, true, (42323/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [74, 8, 64], ⟨247, true, (36453/125000)⟩⟩, ⟨.polynomial 99, [15, 9, 63], ⟨126, true, (327211/1000000)⟩⟩, ⟨.polynomial 112, [16, 20, 62], ⟨128, true, (240129/500000)⟩⟩, ⟨.polynomial 100, [72, 19, 12], ⟨357, true, (75527/250000)⟩⟩, ⟨.polynomial 51, [72, 20, 66], ⟨136, true, (145523/500000)⟩⟩, ⟨.polynomial 113, [22, 17, 66], ⟨158, true, (468513/1000000)⟩⟩, ⟨.polynomial 101, [15, 18, 65], ⟨578, true, (158319/500000)⟩⟩, ⟨.polynomial 55, [66, 22, 65], ⟨789, true, (146391/500000)⟩⟩]
def state37 : List Endpoint := [⟨789, true, (146391/500000)⟩, ⟨578, true, (158319/500000)⟩, ⟨158, true, (468513/1000000)⟩, ⟨136, true, (145523/500000)⟩, ⟨357, true, (75527/250000)⟩, ⟨128, true, (240129/500000)⟩, ⟨126, true, (327211/1000000)⟩, ⟨247, true, (36453/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [12, 65], ⟨248, true, (42961/250000)⟩⟩, ⟨.polynomial 57, [10, 54], ⟨13, true, (34401/200000)⟩⟩, ⟨.polynomial 61, [33], ⟨135, false, (54487/62500)⟩⟩, ⟨.polynomial 61, [46], ⟨345, false, (148517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [68, 81, 15, 22, 68], ⟨36, false, (493433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [69, 82, 16, 23, 3, 2], ⟨136, false, (94507/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 26, 21, 17, 92, 77, 42], ⟨169, true, (23007/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [67, 8, 35, 94, 71, 41], ⟨357, false, (554483/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, false, (554483/1000000)⟩, ⟨169, true, (23007/125000)⟩, ⟨136, false, (94507/200000)⟩, ⟨36, false, (493433/1000000)⟩, ⟨345, false, (148517/500000)⟩, ⟨135, false, (54487/62500)⟩, ⟨13, true, (34401/200000)⟩, ⟨248, true, (42961/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [66, 74, 16, 23, 43, 63], ⟨269, false, (69791/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 9, 36, 37, 50, 83, 82], ⟨457, true, (185013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 43, 16, 92, 94, 88, 48], ⟨368, true, (30539/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 41, 33, 18, 95, 89, 49], ⟨378, true, (46107/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [60, 84, 28, 94, 95, 42], ⟨146, true, (16909/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [61, 85, 29, 95, 53, 86, 58], ⟨569, true, (38043/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 37, 94, 30, 104, 24, 100], ⟨17, true, (130083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [70, 15, 95, 41, 14, 71], ⟨247, false, (472479/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, false, (472479/1000000)⟩, ⟨17, true, (130083/1000000)⟩, ⟨569, true, (38043/250000)⟩, ⟨146, true, (16909/100000)⟩, ⟨378, true, (46107/250000)⟩, ⟨368, true, (30539/250000)⟩, ⟨457, true, (185013/1000000)⟩, ⟨269, false, (69791/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [71, 16, 96, 42, 60, 48], ⟨479, true, (128017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [71, 4, 20, 38, 108, 59, 107], ⟨26, true, (184569/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [15, 37, 94, 22, 14, 68], ⟨457, false, (67797/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 36, 43, 96, 97, 93, 56], ⟨468, true, (130403/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 90, 44, 96, 99, 7], ⟨147, true, (33973/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 91, 45, 97, 60, 92, 7], ⟨579, true, (76251/500000)⟩⟩, ⟨.polynomial 62, [107, 46], ⟨35, true, (11014/15625)⟩⟩, ⟨.polynomial 63, [95, 46], ⟨249, true, (88329/125000)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (88329/125000)⟩, ⟨35, true, (11014/15625)⟩, ⟨579, true, (76251/500000)⟩, ⟨147, true, (33973/200000)⟩, ⟨468, true, (130403/1000000)⟩, ⟨457, false, (67797/250000)⟩, ⟨26, true, (184569/1000000)⟩, ⟨479, true, (128017/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨249, true, (88329/125000)⟩, ⟨35, true, (11014/15625)⟩, ⟨579, true, (76251/500000)⟩, ⟨147, true, (33973/200000)⟩, ⟨468, true, (130403/1000000)⟩, ⟨457, false, (67797/250000)⟩, ⟨26, true, (184569/1000000)⟩, ⟨479, true, (128017/500000)⟩, ⟨247, false, (472479/1000000)⟩, ⟨17, true, (130083/1000000)⟩, ⟨569, true, (38043/250000)⟩, ⟨378, true, (46107/250000)⟩, ⟨368, true, (30539/250000)⟩, ⟨457, true, (185013/1000000)⟩, ⟨169, true, (23007/125000)⟩, ⟨136, false, (94507/200000)⟩, ⟨36, false, (493433/1000000)⟩, ⟨345, false, (148517/500000)⟩, ⟨789, true, (146391/500000)⟩, ⟨578, true, (158319/500000)⟩, ⟨158, true, (468513/1000000)⟩, ⟨136, true, (145523/500000)⟩, ⟨128, true, (240129/500000)⟩, ⟨247, true, (36453/125000)⟩, ⟨56, true, (145031/500000)⟩, ⟨34, true, (475291/1000000)⟩, ⟨34, false, (32259/40000)⟩, ⟨68, true, (42323/200000)⟩, ⟨267, true, (13203/125000)⟩, ⟨567, true, (52031/500000)⟩, ⟨36, true, (258389/1000000)⟩, ⟨157, true, (105489/500000)⟩, ⟨79, true, (69127/500000)⟩, ⟨78, true, (215473/1000000)⟩, ⟨345, true, (8013/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 24, 25, 26, 27, 29, 31, 35, 37, 38, 39, 40, 41, 42, 43, 51, 52, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 64, [28, 52], ⟨289, true, (352737/500000)⟩⟩, ⟨.polynomial 65, [30, 56], ⟨135, true, (87989/125000)⟩⟩, ⟨.polynomial 66, [8, 76, 69], ⟨24, true, (370569/1000000)⟩⟩, ⟨.polynomial 68, [76, 75, 16], ⟨45, true, (371013/1000000)⟩⟩, ⟨.polynomial 103, [77, 13, 7], ⟨14, true, (98237/250000)⟩⟩, ⟨.polynomial 69, [79, 32, 9], ⟨48, true, (217509/500000)⟩⟩, ⟨.polynomial 70, [79, 38, 13], ⟨49, true, (60911/125000)⟩⟩, ⟨.polynomial 71, [16, 40, 60], ⟨18, true, (109639/250000)⟩⟩]
def state41 : List Endpoint := [⟨18, true, (109639/250000)⟩, ⟨49, true, (60911/125000)⟩, ⟨48, true, (217509/500000)⟩, ⟨14, true, (98237/250000)⟩, ⟨45, true, (371013/1000000)⟩, ⟨24, true, (370569/1000000)⟩, ⟨135, true, (87989/125000)⟩, ⟨289, true, (352737/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 72, [74, 73, 10], ⟨259, true, (169251/500000)⟩⟩, ⟨.polynomial 74, [71, 69, 19], ⟨359, true, (84543/250000)⟩⟩, ⟨.polynomial 75, [71, 21, 63], ⟨138, true, (92607/250000)⟩⟩, ⟨.polynomial 76, [68, 15, 63], ⟨478, true, (316403/1000000)⟩⟩, ⟨.polynomial 79, [66, 26, 63], ⟨189, true, (46257/125000)⟩⟩, ⟨.polynomial 14, [47, 2, 76, 11, 52], ⟨358, true, (16109/125000)⟩⟩, ⟨.polynomial 80, [82, 71, 81, 17, 22], ⟨146, true, (85019/500000)⟩⟩, ⟨.polynomial 81, [74, 22, 73, 3, 20], ⟨489, true, (49077/250000)⟩⟩]
def state42 : List Endpoint := [⟨489, true, (49077/250000)⟩, ⟨146, true, (85019/500000)⟩, ⟨358, true, (16109/125000)⟩, ⟨189, true, (46257/125000)⟩, ⟨478, true, (316403/1000000)⟩, ⟨138, true, (92607/250000)⟩, ⟨359, true, (84543/250000)⟩, ⟨259, true, (169251/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 106, [17, 75, 12, 2, 61], ⟨345, true, (129343/1000000)⟩⟩, ⟨.polynomial 83, [81, 72, 78, 2, 32], ⟨147, true, (42513/250000)⟩⟩, ⟨.polynomial 85, [91, 84, 90, 41, 23], ⟨27, true, (131901/1000000)⟩⟩, ⟨.polynomial 86, [92, 50, 91, 1, 24], ⟨17, true, (32667/250000)⟩⟩, ⟨.polynomial 87, [93, 39, 92, 8, 25], ⟨78, true, (54273/250000)⟩⟩, ⟨.polynomial 88, [94, 23, 93, 28, 26], ⟨79, true, (140101/1000000)⟩⟩, ⟨.polynomial 89, [40, 19, 21, 95, 87, 16, 68], ⟨278, true, (32623/125000)⟩⟩, ⟨.polynomial 107, [21, 97, 44, 19, 85, 18, 49], ⟨156, true, (260379/1000000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (260379/1000000)⟩, ⟨278, true, (32623/125000)⟩, ⟨79, true, (140101/1000000)⟩, ⟨78, true, (54273/250000)⟩, ⟨17, true, (32667/250000)⟩, ⟨27, true, (131901/1000000)⟩, ⟨147, true, (42513/250000)⟩, ⟨345, true, (129343/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 114, [86, 18, 36, 20, 10, 98, 50], ⟨568, true, (60611/500000)⟩⟩, ⟨.polynomial 90, [46, 98, 80, 50, 86, 99, 73], ⟨367, true, (53067/500000)⟩⟩, ⟨.polynomial 91, [78, 19, 44, 100, 77, 99, 73], ⟨679, true, (107831/1000000)⟩⟩, ⟨.polynomial 92, [19, 92, 14, 8, 98, 4, 70], ⟨127, true, (129913/1000000)⟩⟩, ⟨.polynomial 108, [24, 40, 87, 58, 22, 90, 73], ⟨346, true, (125281/1000000)⟩⟩, ⟨.polynomial 32, [30, 84, 91, 9, 53, 90, 45], ⟨157, true, (26519/125000)⟩⟩, ⟨.polynomial 93, [31, 84, 92, 22, 54, 19, 66], ⟨36, true, (260303/1000000)⟩⟩, ⟨.polynomial 94, [55, 84, 101, 51, 103, 85, 75], ⟨567, true, (13147/125000)⟩⟩]
def state44 : List Endpoint := [⟨567, true, (13147/125000)⟩, ⟨36, true, (260303/1000000)⟩, ⟨157, true, (26519/125000)⟩, ⟨346, true, (125281/1000000)⟩, ⟨127, true, (129913/1000000)⟩, ⟨679, true, (107831/1000000)⟩, ⟨367, true, (53067/500000)⟩, ⟨568, true, (60611/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨567, true, (13147/125000)⟩, ⟨36, true, (260303/1000000)⟩, ⟨157, true, (26519/125000)⟩, ⟨346, true, (125281/1000000)⟩, ⟨127, true, (129913/1000000)⟩, ⟨679, true, (107831/1000000)⟩, ⟨367, true, (53067/500000)⟩, ⟨568, true, (60611/500000)⟩, ⟨156, true, (260379/1000000)⟩, ⟨278, true, (32623/125000)⟩, ⟨79, true, (140101/1000000)⟩, ⟨78, true, (54273/250000)⟩, ⟨17, true, (32667/250000)⟩, ⟨147, true, (42513/250000)⟩, ⟨345, true, (129343/1000000)⟩, ⟨489, true, (49077/250000)⟩, ⟨146, true, (85019/500000)⟩, ⟨358, true, (16109/125000)⟩, ⟨189, true, (46257/125000)⟩, ⟨478, true, (316403/1000000)⟩, ⟨138, true, (92607/250000)⟩, ⟨359, true, (84543/250000)⟩, ⟨259, true, (169251/500000)⟩, ⟨45, true, (371013/1000000)⟩, ⟨24, true, (370569/1000000)⟩, ⟨135, true, (87989/125000)⟩, ⟨249, true, (88329/125000)⟩, ⟨579, true, (76251/500000)⟩, ⟨468, true, (130403/1000000)⟩, ⟨457, false, (67797/250000)⟩, ⟨247, false, (472479/1000000)⟩, ⟨345, false, (148517/500000)⟩, ⟨128, true, (240129/500000)⟩, ⟨247, true, (36453/125000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 32, 34, 36, 37, 40, 49, 54, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 95, [66, 52, 56, 32, 33, 53, 36], ⟨267, true, (106819/1000000)⟩⟩, ⟨.polynomial 96, [24, 52, 72, 29, 73, 8, 30], ⟨68, true, (53381/250000)⟩⟩, ⟨.polynomial 110, [50, 25, 33], ⟨34, false, (200629/250000)⟩⟩, ⟨.polynomial 111, [4, 76, 6], ⟨34, true, (59823/125000)⟩⟩, ⟨.polynomial 43, [77, 2, 32], ⟨48, true, (436927/1000000)⟩⟩, ⟨.polynomial 44, [76, 74, 5], ⟨56, true, (36397/125000)⟩⟩, ⟨.polynomial 45, [18, 17, 58], ⟨18, true, (11019/25000)⟩⟩, ⟨.polynomial 46, [73, 6, 63], ⟨247, true, (292819/1000000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (292819/1000000)⟩, ⟨18, true, (11019/25000)⟩, ⟨56, true, (36397/125000)⟩, ⟨48, true, (436927/1000000)⟩, ⟨34, true, (59823/125000)⟩, ⟨34, false, (200629/250000)⟩, ⟨68, true, (53381/250000)⟩, ⟨267, true, (106819/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 99, [12, 7, 62], ⟨126, true, (82433/250000)⟩⟩, ⟨.polynomial 112, [13, 18, 61], ⟨128, true, (483897/1000000)⟩⟩, ⟨.polynomial 100, [71, 16, 10], ⟨357, true, (30431/100000)⟩⟩, ⟨.polynomial 51, [71, 17, 65], ⟨136, true, (146067/500000)⟩⟩, ⟨.polynomial 113, [20, 19, 65], ⟨158, true, (474601/1000000)⟩⟩, ⟨.polynomial 101, [13, 20, 64], ⟨578, true, (159699/500000)⟩⟩, ⟨.polynomial 55, [65, 19, 64], ⟨789, true, (293831/1000000)⟩⟩, ⟨.polynomial 56, [10, 64], ⟨248, true, (172757/1000000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (172757/1000000)⟩, ⟨789, true, (293831/1000000)⟩, ⟨578, true, (159699/500000)⟩, ⟨158, true, (474601/1000000)⟩, ⟨136, true, (146067/500000)⟩, ⟨357, true, (30431/100000)⟩, ⟨128, true, (483897/1000000)⟩, ⟨126, true, (82433/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [9, 53], ⟨13, true, (173047/1000000)⟩⟩, ⟨.polynomial 61, [31], ⟨135, false, (870657/1000000)⟩⟩, ⟨.polynomial 61, [43], ⟨345, false, (37011/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [67, 80, 13, 20, 67], ⟨36, false, (492319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [68, 81, 14, 21, 3, 2], ⟨136, false, (470679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 28, 19, 15, 91, 76, 39], ⟨169, true, (185039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 8, 33, 93, 70, 39], ⟨357, false, (552729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 8, 33, 34, 46, 81, 80], ⟨457, true, (186199/1000000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (186199/1000000)⟩, ⟨357, false, (552729/1000000)⟩, ⟨169, true, (185039/1000000)⟩, ⟨136, false, (470679/1000000)⟩, ⟨36, false, (492319/1000000)⟩, ⟨345, false, (37011/125000)⟩, ⟨135, false, (870657/1000000)⟩, ⟨13, true, (173047/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 40, 15, 90, 92, 86, 44], ⟨368, true, (30609/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 38, 29, 17, 93, 87, 45], ⟨378, true, (185683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [56, 82, 25, 92, 93, 39], ⟨146, true, (85037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [57, 83, 26, 93, 49, 84, 54], ⟨569, true, (30607/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [67, 13, 92, 37, 12, 68], ⟨247, false, (471333/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [68, 14, 93, 38, 55, 44], ⟨479, true, (64429/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [68, 3, 18, 33, 105, 54, 104], ⟨26, true, (185513/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 33, 91, 20, 12, 65], ⟨457, false, (2709/10000)⟩⟩]
def state48 : List Endpoint := [⟨457, false, (2709/10000)⟩, ⟨26, true, (185513/1000000)⟩, ⟨479, true, (64429/250000)⟩, ⟨247, false, (471333/1000000)⟩, ⟨569, true, (30607/200000)⟩, ⟨146, true, (85037/500000)⟩, ⟨378, true, (185683/1000000)⟩, ⟨368, true, (30609/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 32, 38, 93, 94, 90, 51], ⟨468, true, (32647/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 87, 39, 93, 96, 6], ⟨147, true, (170729/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 88, 40, 94, 55, 89, 6], ⟨579, true, (19163/125000)⟩⟩, ⟨.polynomial 62, [104, 41], ⟨35, true, (11031/15625)⟩⟩, ⟨.polynomial 63, [92, 41], ⟨249, true, (707681/1000000)⟩⟩, ⟨.polynomial 64, [36, 88], ⟨289, true, (706669/1000000)⟩⟩, ⟨.polynomial 65, [38, 92], ⟨135, true, (352513/500000)⟩⟩, ⟨.polynomial 66, [8, 112, 105], ⟨24, true, (371513/1000000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (371513/1000000)⟩, ⟨135, true, (352513/500000)⟩, ⟨289, true, (706669/1000000)⟩, ⟨249, true, (707681/1000000)⟩, ⟨35, true, (11031/15625)⟩, ⟨579, true, (19163/125000)⟩, ⟨147, true, (170729/1000000)⟩, ⟨468, true, (32647/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨24, true, (371513/1000000)⟩, ⟨135, true, (352513/500000)⟩, ⟨289, true, (706669/1000000)⟩, ⟨249, true, (707681/1000000)⟩, ⟨35, true, (11031/15625)⟩, ⟨579, true, (19163/125000)⟩, ⟨147, true, (170729/1000000)⟩, ⟨468, true, (32647/250000)⟩, ⟨457, false, (2709/10000)⟩, ⟨479, true, (64429/250000)⟩, ⟨247, false, (471333/1000000)⟩, ⟨569, true, (30607/200000)⟩, ⟨378, true, (185683/1000000)⟩, ⟨368, true, (30609/250000)⟩, ⟨457, true, (186199/1000000)⟩, ⟨169, true, (185039/1000000)⟩, ⟨136, false, (470679/1000000)⟩, ⟨36, false, (492319/1000000)⟩, ⟨345, false, (37011/125000)⟩, ⟨789, true, (293831/1000000)⟩, ⟨578, true, (159699/500000)⟩, ⟨158, true, (474601/1000000)⟩, ⟨136, true, (146067/500000)⟩, ⟨128, true, (483897/1000000)⟩, ⟨247, true, (292819/1000000)⟩, ⟨18, true, (11019/25000)⟩, ⟨56, true, (36397/125000)⟩, ⟨34, true, (59823/125000)⟩, ⟨34, false, (200629/250000)⟩, ⟨68, true, (53381/250000)⟩, ⟨36, true, (260303/1000000)⟩, ⟨157, true, (26519/125000)⟩, ⟨79, true, (140101/1000000)⟩, ⟨17, true, (32667/250000)⟩, ⟨345, true, (129343/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 25, 26, 27, 28, 30, 32, 33, 34, 36, 37, 38, 41, 42, 50, 52, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [73, 72, 14], ⟨45, true, (372199/1000000)⟩⟩, ⟨.polynomial 103, [74, 34, 7], ⟨14, true, (394397/1000000)⟩⟩, ⟨.polynomial 69, [76, 31, 9], ⟨48, true, (54639/125000)⟩⟩, ⟨.polynomial 70, [76, 35, 12], ⟨49, true, (490817/1000000)⟩⟩, ⟨.polynomial 72, [70, 69, 9], ⟨259, true, (42413/125000)⟩⟩, ⟨.polynomial 74, [67, 65, 16], ⟨359, true, (67807/200000)⟩⟩, ⟨.polynomial 75, [67, 18, 59], ⟨138, true, (371683/1000000)⟩⟩, ⟨.polynomial 76, [64, 14, 59], ⟨478, true, (79147/250000)⟩⟩]
def state50 : List Endpoint := [⟨478, true, (79147/250000)⟩, ⟨138, true, (371683/1000000)⟩, ⟨359, true, (67807/200000)⟩, ⟨259, true, (42413/125000)⟩, ⟨49, true, (490817/1000000)⟩, ⟨48, true, (54639/125000)⟩, ⟨14, true, (394397/1000000)⟩, ⟨45, true, (372199/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 79, [62, 23, 59], ⟨189, true, (371039/1000000)⟩⟩, ⟨.polynomial 14, [43, 2, 72, 10, 48], ⟨358, true, (25931/200000)⟩⟩, ⟨.polynomial 80, [78, 67, 77, 16, 20], ⟨146, true, (85311/500000)⟩⟩, ⟨.polynomial 81, [70, 20, 69, 3, 19], ⟨489, true, (98579/500000)⟩⟩, ⟨.polynomial 106, [16, 71, 11, 2, 57], ⟨345, true, (25993/200000)⟩⟩, ⟨.polynomial 83, [77, 68, 74, 2, 29], ⟨147, true, (170837/1000000)⟩⟩, ⟨.polynomial 85, [87, 80, 86, 38, 22], ⟨27, true, (132451/1000000)⟩⟩, ⟨.polynomial 86, [88, 46, 87, 1, 23], ⟨17, true, (3287/25000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (3287/25000)⟩, ⟨27, true, (132451/1000000)⟩, ⟨147, true, (170837/1000000)⟩, ⟨345, true, (25993/200000)⟩, ⟨489, true, (98579/500000)⟩, ⟨146, true, (85311/500000)⟩, ⟨358, true, (25931/200000)⟩, ⟨189, true, (371039/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 87, [89, 36, 88, 8, 24], ⟨78, true, (109167/500000)⟩⟩, ⟨.polynomial 88, [90, 22, 89, 26, 25], ⟨79, true, (141103/1000000)⟩⟩, ⟨.polynomial 89, [37, 18, 20, 91, 83, 15, 64], ⟨278, true, (262167/1000000)⟩⟩, ⟨.polynomial 107, [20, 93, 41, 18, 81, 17, 47], ⟨156, true, (16431/62500)⟩⟩, ⟨.polynomial 114, [82, 17, 33, 19, 10, 94, 48], ⟨568, true, (3827/31250)⟩⟩, ⟨.polynomial 90, [43, 94, 76, 48, 82, 95, 69], ⟨367, true, (26669/250000)⟩⟩, ⟨.polynomial 91, [74, 18, 41, 96, 73, 95, 69], ⟨679, true, (27099/250000)⟩⟩, ⟨.polynomial 92, [48, 88, 14, 8, 94, 4, 66], ⟨127, true, (130653/1000000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (130653/1000000)⟩, ⟨679, true, (27099/250000)⟩, ⟨367, true, (26669/250000)⟩, ⟨568, true, (3827/31250)⟩, ⟨156, true, (16431/62500)⟩, ⟨278, true, (262167/1000000)⟩, ⟨79, true, (141103/1000000)⟩, ⟨78, true, (109167/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 108, [23, 37, 83, 54, 21, 86, 69], ⟨346, true, (12599/100000)⟩⟩, ⟨.polynomial 32, [29, 80, 87, 9, 51, 86, 42], ⟨157, true, (106601/500000)⟩⟩, ⟨.polynomial 93, [30, 80, 88, 51, 52, 19, 62], ⟨36, true, (261623/1000000)⟩⟩, ⟨.polynomial 94, [53, 80, 97, 48, 99, 81, 71], ⟨567, true, (21213/200000)⟩⟩, ⟨.polynomial 95, [95, 81, 85, 51, 52, 82, 65], ⟨267, true, (13427/125000)⟩⟩, ⟨.polynomial 96, [28, 81, 101, 36, 102, 8, 37], ⟨68, true, (26831/125000)⟩⟩, ⟨.polynomial 110, [79, 29, 48], ⟨34, false, (12506/15625)⟩⟩, ⟨.polynomial 111, [4, 105, 6], ⟨34, true, (480613/1000000)⟩⟩]
def state53 : List Endpoint := [⟨34, true, (480613/1000000)⟩, ⟨34, false, (12506/15625)⟩, ⟨68, true, (26831/125000)⟩, ⟨267, true, (13427/125000)⟩, ⟨567, true, (21213/200000)⟩, ⟨36, true, (261623/1000000)⟩, ⟨157, true, (106601/500000)⟩, ⟨346, true, (12599/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨34, true, (480613/1000000)⟩, ⟨34, false, (12506/15625)⟩, ⟨68, true, (26831/125000)⟩, ⟨267, true, (13427/125000)⟩, ⟨567, true, (21213/200000)⟩, ⟨36, true, (261623/1000000)⟩, ⟨157, true, (106601/500000)⟩, ⟨346, true, (12599/100000)⟩, ⟨127, true, (130653/1000000)⟩, ⟨679, true, (27099/250000)⟩, ⟨367, true, (26669/250000)⟩, ⟨568, true, (3827/31250)⟩, ⟨156, true, (16431/62500)⟩, ⟨278, true, (262167/1000000)⟩, ⟨79, true, (141103/1000000)⟩, ⟨78, true, (109167/500000)⟩, ⟨17, true, (3287/25000)⟩, ⟨147, true, (170837/1000000)⟩, ⟨345, true, (25993/200000)⟩, ⟨489, true, (98579/500000)⟩, ⟨146, true, (85311/500000)⟩, ⟨358, true, (25931/200000)⟩, ⟨189, true, (371039/1000000)⟩, ⟨478, true, (79147/250000)⟩, ⟨138, true, (371683/1000000)⟩, ⟨359, true, (67807/200000)⟩, ⟨259, true, (42413/125000)⟩, ⟨45, true, (372199/1000000)⟩, ⟨24, true, (371513/1000000)⟩, ⟨135, true, (352513/500000)⟩, ⟨249, true, (707681/1000000)⟩, ⟨579, true, (19163/125000)⟩, ⟨468, true, (32647/250000)⟩, ⟨247, false, (471333/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 35, 37, 39, 42, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [73, 2, 32], ⟨48, true, (109559/250000)⟩⟩, ⟨.polynomial 44, [72, 70, 5], ⟨56, true, (58413/200000)⟩⟩, ⟨.polynomial 45, [18, 17, 54], ⟨18, true, (221407/500000)⟩⟩, ⟨.polynomial 46, [69, 6, 59], ⟨247, true, (36677/125000)⟩⟩, ⟨.polynomial 99, [12, 7, 58], ⟨126, true, (331069/1000000)⟩⟩, ⟨.polynomial 112, [13, 18, 57], ⟨128, true, (24291/50000)⟩⟩, ⟨.polynomial 100, [67, 16, 10], ⟨357, true, (305741/1000000)⟩⟩, ⟨.polynomial 51, [67, 17, 61], ⟨136, true, (73169/250000)⟩⟩]
def state54 : List Endpoint := [⟨136, true, (73169/250000)⟩, ⟨357, true, (305741/1000000)⟩, ⟨128, true, (24291/50000)⟩, ⟨126, true, (331069/1000000)⟩, ⟨247, true, (36677/125000)⟩, ⟨18, true, (221407/500000)⟩, ⟨56, true, (58413/200000)⟩, ⟨48, true, (109559/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 113, [20, 19, 61], ⟨158, true, (11959/25000)⟩⟩, ⟨.polynomial 101, [13, 20, 60], ⟨578, true, (321529/1000000)⟩⟩, ⟨.polynomial 55, [61, 19, 60], ⟨789, true, (73599/250000)⟩⟩, ⟨.polynomial 56, [10, 60], ⟨248, true, (86637/500000)⟩⟩, ⟨.polynomial 57, [9, 49], ⟨13, true, (86927/500000)⟩⟩, ⟨.polynomial 61, [31], ⟨135, false, (174007/200000)⟩⟩, ⟨.polynomial 61, [43], ⟨345, false, (147487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 76, 13, 20, 63], ⟨36, false, (49143/100000)⟩⟩]
def state55 : List Endpoint := [⟨36, false, (49143/100000)⟩, ⟨345, false, (147487/500000)⟩, ⟨135, false, (174007/200000)⟩, ⟨13, true, (86927/500000)⟩, ⟨248, true, (86637/500000)⟩, ⟨789, true, (73599/250000)⟩, ⟨578, true, (321529/1000000)⟩, ⟨158, true, (11959/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [64, 77, 14, 21, 3, 2], ⟨136, false, (469361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [61, 28, 19, 15, 87, 72, 39], ⟨169, true, (11603/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [62, 8, 33, 89, 66, 39], ⟨357, false, (137851/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 8, 33, 34, 46, 77, 76], ⟨457, true, (186777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 40, 15, 86, 88, 82, 44], ⟨368, true, (122569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 38, 29, 17, 89, 83, 45], ⟨378, true, (46573/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [55, 78, 25, 88, 89, 39], ⟨146, true, (170643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [56, 79, 26, 89, 49, 80, 54], ⟨569, true, (153497/1000000)⟩⟩]
def state56 : List Endpoint := [⟨569, true, (153497/1000000)⟩, ⟨146, true, (170643/1000000)⟩, ⟨378, true, (46573/250000)⟩, ⟨368, true, (122569/1000000)⟩, ⟨457, true, (186777/1000000)⟩, ⟨357, false, (137851/250000)⟩, ⟨169, true, (11603/62500)⟩, ⟨136, false, (469361/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [63, 13, 88, 37, 12, 64], ⟨247, false, (470713/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [64, 14, 89, 38, 55, 44], ⟨479, true, (129307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 3, 18, 33, 101, 54, 100], ⟨26, true, (93/500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 33, 87, 20, 12, 61], ⟨457, false, (27059/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 32, 38, 89, 90, 86, 51], ⟨468, true, (13071/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 83, 39, 89, 92, 6], ⟨147, true, (171321/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 84, 40, 90, 55, 85, 6], ⟨579, true, (19217/125000)⟩⟩, ⟨.polynomial 62, [100, 41], ⟨35, true, (353263/500000)⟩⟩]
def state57 : List Endpoint := [⟨35, true, (353263/500000)⟩, ⟨579, true, (19217/125000)⟩, ⟨147, true, (171321/1000000)⟩, ⟨468, true, (13071/100000)⟩, ⟨457, false, (27059/100000)⟩, ⟨26, true, (93/500)⟩, ⟨479, true, (129307/500000)⟩, ⟨247, false, (470713/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 63, [88, 41], ⟨249, true, (354123/500000)⟩⟩, ⟨.polynomial 64, [36, 84], ⟨289, true, (353633/500000)⟩⟩, ⟨.polynomial 65, [38, 88], ⟨135, true, (141183/200000)⟩⟩, ⟨.polynomial 66, [8, 108, 101], ⟨24, true, (93/250)⟩⟩, ⟨.polynomial 68, [108, 107, 16], ⟨45, true, (372777/1000000)⟩⟩, ⟨.polynomial 103, [109, 53, 7], ⟨14, true, (395801/1000000)⟩⟩, ⟨.polynomial 69, [111, 40, 9], ⟨48, true, (219179/500000)⟩⟩, ⟨.polynomial 70, [111, 53, 13], ⟨49, true, (492717/1000000)⟩⟩]
def state58 : List Endpoint := [⟨49, true, (492717/1000000)⟩, ⟨48, true, (219179/500000)⟩, ⟨14, true, (395801/1000000)⟩, ⟨45, true, (372777/1000000)⟩, ⟨24, true, (93/250)⟩, ⟨135, true, (141183/200000)⟩, ⟨289, true, (353633/500000)⟩, ⟨249, true, (354123/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨49, true, (492717/1000000)⟩, ⟨48, true, (219179/500000)⟩, ⟨14, true, (395801/1000000)⟩, ⟨45, true, (372777/1000000)⟩, ⟨24, true, (93/250)⟩, ⟨135, true, (141183/200000)⟩, ⟨289, true, (353633/500000)⟩, ⟨249, true, (354123/500000)⟩, ⟨35, true, (353263/500000)⟩, ⟨579, true, (19217/125000)⟩, ⟨147, true, (171321/1000000)⟩, ⟨468, true, (13071/100000)⟩, ⟨457, false, (27059/100000)⟩, ⟨479, true, (129307/500000)⟩, ⟨247, false, (470713/1000000)⟩, ⟨569, true, (153497/1000000)⟩, ⟨378, true, (46573/250000)⟩, ⟨368, true, (122569/1000000)⟩, ⟨169, true, (11603/62500)⟩, ⟨136, false, (469361/1000000)⟩, ⟨36, false, (49143/100000)⟩, ⟨345, false, (147487/500000)⟩, ⟨789, true, (73599/250000)⟩, ⟨578, true, (321529/1000000)⟩, ⟨158, true, (11959/25000)⟩, ⟨136, true, (73169/250000)⟩, ⟨128, true, (24291/50000)⟩, ⟨247, true, (36677/125000)⟩, ⟨18, true, (221407/500000)⟩, ⟨56, true, (58413/200000)⟩, ⟨34, true, (480613/1000000)⟩, ⟨34, false, (12506/15625)⟩, ⟨36, true, (261623/1000000)⟩, ⟨157, true, (106601/500000)⟩, ⟨345, true, (25993/200000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 22, 23, 24, 25, 29, 30, 31, 32, 34, 36, 37, 38, 40, 41, 45, 46, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 72, [66, 65, 9], ⟨259, true, (42467/125000)⟩⟩, ⟨.polynomial 74, [63, 61, 16], ⟨359, true, (339497/1000000)⟩⟩, ⟨.polynomial 75, [63, 18, 55], ⟨138, true, (93073/250000)⟩⟩, ⟨.polynomial 76, [60, 14, 55], ⟨478, true, (31671/100000)⟩⟩, ⟨.polynomial 79, [58, 22, 55], ⟨189, true, (5807/15625)⟩⟩, ⟨.polynomial 14, [39, 2, 68, 10, 44], ⟨358, true, (130103/1000000)⟩⟩, ⟨.polynomial 80, [74, 63, 73, 16, 20], ⟨146, true, (170963/1000000)⟩⟩, ⟨.polynomial 81, [66, 20, 65, 3, 19], ⟨489, true, (39547/200000)⟩⟩]
def state59 : List Endpoint := [⟨489, true, (39547/200000)⟩, ⟨146, true, (170963/1000000)⟩, ⟨358, true, (130103/1000000)⟩, ⟨189, true, (5807/15625)⟩, ⟨478, true, (31671/100000)⟩, ⟨138, true, (93073/250000)⟩, ⟨359, true, (339497/1000000)⟩, ⟨259, true, (42467/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 106, [16, 67, 11, 2, 53], ⟨345, true, (130299/1000000)⟩⟩, ⟨.polynomial 83, [73, 64, 70, 2, 28], ⟨147, true, (34277/200000)⟩⟩, ⟨.polynomial 85, [83, 76, 82, 37, 22], ⟨27, true, (16601/125000)⟩⟩, ⟨.polynomial 86, [84, 44, 83, 1, 23], ⟨17, true, (6609/50000)⟩⟩, ⟨.polynomial 87, [85, 35, 84, 8, 24], ⟨78, true, (109679/500000)⟩⟩, ⟨.polynomial 88, [86, 22, 85, 26, 25], ⟨79, true, (141721/1000000)⟩⟩, ⟨.polynomial 89, [36, 18, 20, 87, 79, 15, 60], ⟨278, true, (52561/200000)⟩⟩, ⟨.polynomial 107, [20, 89, 40, 18, 77, 17, 46], ⟨156, true, (132163/500000)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (132163/500000)⟩, ⟨278, true, (52561/200000)⟩, ⟨79, true, (141721/1000000)⟩, ⟨78, true, (109679/500000)⟩, ⟨17, true, (6609/50000)⟩, ⟨27, true, (16601/125000)⟩, ⟨147, true, (34277/200000)⟩, ⟨345, true, (130299/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 114, [78, 17, 33, 19, 10, 90, 47], ⟨568, true, (61569/500000)⟩⟩, ⟨.polynomial 90, [42, 90, 72, 47, 78, 91, 65], ⟨367, true, (106993/1000000)⟩⟩, ⟨.polynomial 91, [70, 18, 40, 92, 69, 91, 65], ⟨679, true, (1087/10000)⟩⟩, ⟨.polynomial 92, [47, 84, 14, 8, 90, 4, 62], ⟨127, true, (65591/500000)⟩⟩, ⟨.polynomial 108, [23, 37, 79, 52, 21, 82, 65], ⟨346, true, (79/625)⟩⟩, ⟨.polynomial 32, [29, 76, 83, 9, 50, 82, 41], ⟨157, true, (213991/1000000)⟩⟩, ⟨.polynomial 93, [30, 76, 84, 50, 51, 19, 58], ⟨36, true, (32817/125000)⟩⟩, ⟨.polynomial 94, [52, 76, 93, 47, 95, 77, 67], ⟨567, true, (106639/1000000)⟩⟩]
def state61 : List Endpoint := [⟨567, true, (106639/1000000)⟩, ⟨36, true, (32817/125000)⟩, ⟨157, true, (213991/1000000)⟩, ⟨346, true, (79/625)⟩, ⟨127, true, (65591/500000)⟩, ⟨679, true, (1087/10000)⟩, ⟨367, true, (106993/1000000)⟩, ⟨568, true, (61569/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 95, [91, 77, 81, 50, 51, 78, 61], ⟨267, true, (6733/62500)⟩⟩, ⟨.polynomial 96, [28, 77, 97, 36, 98, 8, 37], ⟨68, true, (107683/500000)⟩⟩, ⟨.polynomial 110, [75, 29, 47], ⟨34, false, (199673/250000)⟩⟩, ⟨.polynomial 111, [4, 101, 6], ⟨34, true, (30121/62500)⟩⟩, ⟨.polynomial 43, [102, 2, 39], ⟨48, true, (109769/250000)⟩⟩, ⟨.polynomial 44, [101, 99, 5], ⟨56, true, (292639/1000000)⟩⟩, ⟨.polynomial 45, [18, 17, 83], ⟨18, true, (222269/500000)⟩⟩, ⟨.polynomial 46, [98, 6, 88], ⟨247, true, (9179/31250)⟩⟩]
def state62 : List Endpoint := [⟨247, true, (9179/31250)⟩, ⟨18, true, (222269/500000)⟩, ⟨56, true, (292639/1000000)⟩, ⟨48, true, (109769/250000)⟩, ⟨34, true, (30121/62500)⟩, ⟨34, false, (199673/250000)⟩, ⟨68, true, (107683/500000)⟩, ⟨267, true, (6733/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 99, [12, 7, 87], ⟨126, true, (33191/100000)⟩⟩, ⟨.polynomial 112, [13, 18, 86], ⟨128, true, (486987/1000000)⟩⟩, ⟨.polynomial 100, [96, 16, 10], ⟨357, true, (38329/125000)⟩⟩, ⟨.polynomial 51, [96, 17, 90], ⟨136, true, (292993/1000000)⟩⟩, ⟨.polynomial 113, [20, 19, 90], ⟨158, true, (30029/62500)⟩⟩, ⟨.polynomial 101, [13, 20, 89], ⟨578, true, (322777/1000000)⟩⟩, ⟨.polynomial 55, [90, 19, 89], ⟨789, true, (2947/10000)⟩⟩, ⟨.polynomial 56, [10, 89], ⟨248, true, (173607/1000000)⟩⟩]
def state63 : List Endpoint := [⟨248, true, (173607/1000000)⟩, ⟨789, true, (2947/10000)⟩, ⟨578, true, (322777/1000000)⟩, ⟨158, true, (30029/62500)⟩, ⟨136, true, (292993/1000000)⟩, ⟨357, true, (38329/125000)⟩, ⟨128, true, (486987/1000000)⟩, ⟨126, true, (33191/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨248, true, (173607/1000000)⟩, ⟨789, true, (2947/10000)⟩, ⟨578, true, (322777/1000000)⟩, ⟨158, true, (30029/62500)⟩, ⟨136, true, (292993/1000000)⟩, ⟨357, true, (38329/125000)⟩, ⟨128, true, (486987/1000000)⟩, ⟨126, true, (33191/100000)⟩, ⟨247, true, (9179/31250)⟩, ⟨18, true, (222269/500000)⟩, ⟨56, true, (292639/1000000)⟩, ⟨34, true, (30121/62500)⟩, ⟨34, false, (199673/250000)⟩, ⟨68, true, (107683/500000)⟩, ⟨267, true, (6733/62500)⟩, ⟨567, true, (106639/1000000)⟩, ⟨36, true, (32817/125000)⟩, ⟨157, true, (213991/1000000)⟩, ⟨346, true, (79/625)⟩, ⟨127, true, (65591/500000)⟩, ⟨679, true, (1087/10000)⟩, ⟨367, true, (106993/1000000)⟩, ⟨568, true, (61569/500000)⟩, ⟨278, true, (52561/200000)⟩, ⟨79, true, (141721/1000000)⟩, ⟨78, true, (109679/500000)⟩, ⟨17, true, (6609/50000)⟩, ⟨147, true, (34277/200000)⟩, ⟨345, true, (130299/1000000)⟩, ⟨489, true, (39547/200000)⟩, ⟨146, true, (170963/1000000)⟩, ⟨358, true, (130103/1000000)⟩, ⟨189, true, (5807/15625)⟩, ⟨478, true, (31671/100000)⟩, ⟨138, true, (93073/250000)⟩, ⟨359, true, (339497/1000000)⟩, ⟨259, true, (42467/125000)⟩, ⟨45, true, (372777/1000000)⟩, ⟨24, true, (93/250)⟩, ⟨135, true, (141183/200000)⟩, ⟨249, true, (354123/500000)⟩, ⟨579, true, (19217/125000)⟩, ⟨247, false, (470713/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 45, 47, 49, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 57, [9, 46], ⟨13, true, (17453/100000)⟩⟩, ⟨.polynomial 61, [29], ⟨135, false, (869701/1000000)⟩⟩, ⟨.polynomial 61, [41], ⟨345, false, (58817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [60, 72, 13, 19, 60], ⟨36, false, (61357/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [61, 73, 14, 20, 3, 2], ⟨136, false, (468533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 27, 18, 15, 83, 69, 37], ⟨169, true, (186033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [59, 8, 31, 85, 63, 37], ⟨357, false, (137583/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 8, 31, 32, 44, 74, 73], ⟨457, true, (46767/250000)⟩⟩]
def state64 : List Endpoint := [⟨457, true, (46767/250000)⟩, ⟨357, false, (137583/250000)⟩, ⟨169, true, (186033/1000000)⟩, ⟨136, false, (468533/1000000)⟩, ⟨36, false, (61357/125000)⟩, ⟨345, false, (58817/200000)⟩, ⟨135, false, (869701/1000000)⟩, ⟨13, true, (17453/100000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 38, 15, 82, 84, 78, 42], ⟨368, true, (61317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 36, 28, 17, 85, 79, 43], ⟨378, true, (37319/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [52, 75, 24, 84, 85, 37], ⟨146, true, (5343/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [53, 76, 25, 85, 47, 77, 52], ⟨569, true, (38437/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [60, 13, 84, 35, 12, 61], ⟨247, false, (235187/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [61, 14, 85, 36, 53, 42], ⟨479, true, (259111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 3, 18, 32, 97, 52, 96], ⟨26, true, (186263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 32, 83, 20, 12, 58], ⟨457, false, (270347/1000000)⟩⟩]
def state65 : List Endpoint := [⟨457, false, (270347/1000000)⟩, ⟨26, true, (186263/1000000)⟩, ⟨479, true, (259111/1000000)⟩, ⟨247, false, (235187/500000)⟩, ⟨569, true, (38437/250000)⟩, ⟨146, true, (5343/31250)⟩, ⟨378, true, (37319/200000)⟩, ⟨368, true, (61317/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 31, 37, 85, 86, 83, 49], ⟨468, true, (32701/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 80, 38, 85, 88, 6], ⟨147, true, (17169/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 81, 39, 86, 53, 82, 6], ⟨579, true, (30797/200000)⟩⟩, ⟨.polynomial 62, [96, 40], ⟨35, true, (706843/1000000)⟩⟩, ⟨.polynomial 63, [85, 40], ⟨249, true, (14171/20000)⟩⟩, ⟨.polynomial 64, [35, 81], ⟨289, true, (353789/500000)⟩⟩, ⟨.polynomial 65, [37, 85], ⟨135, true, (706489/1000000)⟩⟩, ⟨.polynomial 66, [8, 104, 97], ⟨24, true, (372263/1000000)⟩⟩]
def state66 : List Endpoint := [⟨24, true, (372263/1000000)⟩, ⟨135, true, (706489/1000000)⟩, ⟨289, true, (353789/500000)⟩, ⟨249, true, (14171/20000)⟩, ⟨35, true, (706843/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨147, true, (17169/100000)⟩, ⟨468, true, (32701/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨24, true, (372263/1000000)⟩, ⟨135, true, (706489/1000000)⟩, ⟨289, true, (353789/500000)⟩, ⟨249, true, (14171/20000)⟩, ⟨35, true, (706843/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨147, true, (17169/100000)⟩, ⟨468, true, (32701/250000)⟩, ⟨457, false, (270347/1000000)⟩, ⟨479, true, (259111/1000000)⟩, ⟨247, false, (235187/500000)⟩, ⟨378, true, (37319/200000)⟩, ⟨368, true, (61317/500000)⟩, ⟨457, true, (46767/250000)⟩, ⟨169, true, (186033/1000000)⟩, ⟨136, false, (468533/1000000)⟩, ⟨36, false, (61357/125000)⟩, ⟨345, false, (58817/200000)⟩, ⟨789, true, (2947/10000)⟩, ⟨578, true, (322777/1000000)⟩, ⟨158, true, (30029/62500)⟩, ⟨136, true, (292993/1000000)⟩, ⟨128, true, (486987/1000000)⟩, ⟨247, true, (9179/31250)⟩, ⟨18, true, (222269/500000)⟩, ⟨56, true, (292639/1000000)⟩, ⟨34, true, (30121/62500)⟩, ⟨34, false, (199673/250000)⟩, ⟨68, true, (107683/500000)⟩, ⟨36, true, (32817/125000)⟩, ⟨157, true, (213991/1000000)⟩, ⟨79, true, (141721/1000000)⟩, ⟨17, true, (6609/50000)⟩, ⟨345, true, (130299/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 18, 19, 20, 21, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 40, 41, 48, 50, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [70, 69, 13], ⟨45, true, (93267/250000)⟩⟩, ⟨.polynomial 103, [71, 33, 7], ⟨14, true, (39687/100000)⟩⟩, ⟨.polynomial 69, [73, 30, 9], ⟨48, true, (43917/100000)⟩⟩, ⟨.polynomial 70, [73, 34, 12], ⟨49, true, (61729/125000)⟩⟩, ⟨.polynomial 75, [62, 15, 56], ⟨138, true, (74519/200000)⟩⟩, ⟨.polynomial 76, [60, 12, 56], ⟨478, true, (79201/250000)⟩⟩, ⟨.polynomial 79, [59, 20, 56], ⟨189, true, (372033/1000000)⟩⟩, ⟨.polynomial 14, [40, 2, 67, 8, 45], ⟨358, true, (130351/1000000)⟩⟩]
def state67 : List Endpoint := [⟨358, true, (130351/1000000)⟩, ⟨189, true, (372033/1000000)⟩, ⟨478, true, (79201/250000)⟩, ⟨138, true, (74519/200000)⟩, ⟨49, true, (61729/125000)⟩, ⟨48, true, (43917/100000)⟩, ⟨14, true, (39687/100000)⟩, ⟨45, true, (93267/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 80, [73, 63, 72, 14, 18], ⟨146, true, (171159/1000000)⟩⟩, ⟨.polynomial 81, [66, 18, 65, 3, 17], ⟨489, true, (49529/250000)⟩⟩, ⟨.polynomial 106, [14, 67, 9, 2, 54], ⟨345, true, (130481/1000000)⟩⟩, ⟨.polynomial 83, [72, 65, 69, 2, 26], ⟨147, true, (171727/1000000)⟩⟩, ⟨.polynomial 85, [82, 75, 81, 35, 20], ⟨27, true, (26607/200000)⟩⟩, ⟨.polynomial 86, [83, 43, 82, 1, 21], ⟨17, true, (132687/1000000)⟩⟩, ⟨.polynomial 87, [84, 33, 83, 8, 22], ⟨78, true, (220017/1000000)⟩⟩, ⟨.polynomial 88, [85, 20, 84, 24, 23], ⟨79, true, (28421/200000)⟩⟩]
def state68 : List Endpoint := [⟨79, true, (28421/200000)⟩, ⟨78, true, (220017/1000000)⟩, ⟨17, true, (132687/1000000)⟩, ⟨27, true, (26607/200000)⟩, ⟨147, true, (171727/1000000)⟩, ⟨345, true, (130481/1000000)⟩, ⟨489, true, (49529/250000)⟩, ⟨146, true, (171159/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 89, [34, 16, 18, 86, 78, 13, 61], ⟨278, true, (65791/250000)⟩⟩, ⟨.polynomial 107, [18, 88, 38, 16, 76, 15, 44], ⟨156, true, (66333/250000)⟩⟩, ⟨.polynomial 114, [77, 15, 30, 17, 10, 89, 45], ⟨568, true, (123597/1000000)⟩⟩, ⟨.polynomial 90, [40, 89, 73, 45, 77, 90, 66], ⟨367, true, (26799/250000)⟩⟩, ⟨.polynomial 91, [71, 16, 38, 91, 70, 90, 66], ⟨679, true, (27219/250000)⟩⟩, ⟨.polynomial 92, [45, 83, 14, 8, 89, 4, 63], ⟨127, true, (131557/1000000)⟩⟩, ⟨.polynomial 108, [21, 34, 79, 51, 19, 81, 66], ⟨346, true, (126651/1000000)⟩⟩, ⟨.polynomial 32, [27, 77, 82, 9, 48, 81, 39], ⟨157, true, (107253/500000)⟩⟩]
def state69 : List Endpoint := [⟨157, true, (107253/500000)⟩, ⟨346, true, (126651/1000000)⟩, ⟨127, true, (131557/1000000)⟩, ⟨679, true, (27219/250000)⟩, ⟨367, true, (26799/250000)⟩, ⟨568, true, (123597/1000000)⟩, ⟨156, true, (66333/250000)⟩, ⟨278, true, (65791/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 93, [28, 77, 83, 48, 49, 19, 59], ⟨36, true, (52627/200000)⟩⟩, ⟨.polynomial 94, [50, 77, 92, 45, 94, 78, 68], ⟨567, true, (10697/100000)⟩⟩, ⟨.polynomial 95, [90, 78, 81, 48, 49, 79, 62], ⟨267, true, (10791/100000)⟩⟩, ⟨.polynomial 96, [26, 78, 96, 34, 97, 8, 35], ⟨68, true, (4317/20000)⟩⟩, ⟨.polynomial 110, [76, 27, 45], ⟨34, false, (99689/125000)⟩⟩, ⟨.polynomial 111, [4, 100, 6], ⟨34, true, (241393/500000)⟩⟩, ⟨.polynomial 43, [101, 2, 37], ⟨48, true, (219827/500000)⟩⟩, ⟨.polynomial 44, [100, 98, 5], ⟨56, true, (29297/100000)⟩⟩]
def state70 : List Endpoint := [⟨56, true, (29297/100000)⟩, ⟨48, true, (219827/500000)⟩, ⟨34, true, (241393/500000)⟩, ⟨34, false, (99689/125000)⟩, ⟨68, true, (4317/20000)⟩, ⟨267, true, (10791/100000)⟩, ⟨567, true, (10697/100000)⟩, ⟨36, true, (52627/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨56, true, (29297/100000)⟩, ⟨48, true, (219827/500000)⟩, ⟨34, true, (241393/500000)⟩, ⟨34, false, (99689/125000)⟩, ⟨68, true, (4317/20000)⟩, ⟨267, true, (10791/100000)⟩, ⟨567, true, (10697/100000)⟩, ⟨36, true, (52627/200000)⟩, ⟨157, true, (107253/500000)⟩, ⟨346, true, (126651/1000000)⟩, ⟨127, true, (131557/1000000)⟩, ⟨679, true, (27219/250000)⟩, ⟨367, true, (26799/250000)⟩, ⟨568, true, (123597/1000000)⟩, ⟨156, true, (66333/250000)⟩, ⟨278, true, (65791/250000)⟩, ⟨79, true, (28421/200000)⟩, ⟨78, true, (220017/1000000)⟩, ⟨17, true, (132687/1000000)⟩, ⟨147, true, (171727/1000000)⟩, ⟨345, true, (130481/1000000)⟩, ⟨489, true, (49529/250000)⟩, ⟨146, true, (171159/1000000)⟩, ⟨358, true, (130351/1000000)⟩, ⟨478, true, (79201/250000)⟩, ⟨138, true, (74519/200000)⟩, ⟨45, true, (93267/250000)⟩, ⟨24, true, (372263/1000000)⟩, ⟨135, true, (706489/1000000)⟩, ⟨249, true, (14171/20000)⟩, ⟨247, false, (235187/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 31, 32, 33, 35, 42, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 45, [18, 17, 49], ⟨18, true, (55713/125000)⟩⟩, ⟨.polynomial 46, [61, 6, 53], ⟨247, true, (29391/100000)⟩⟩, ⟨.polynomial 99, [12, 7, 53], ⟨126, true, (332467/1000000)⟩⟩, ⟨.polynomial 112, [13, 18, 52], ⟨128, true, (487721/1000000)⟩⟩, ⟨.polynomial 100, [60, 16, 10], ⟨357, true, (153583/500000)⟩⟩, ⟨.polynomial 51, [60, 17, 56], ⟨136, true, (73299/250000)⟩⟩, ⟨.polynomial 113, [20, 19, 56], ⟨158, true, (481929/1000000)⟩⟩, ⟨.polynomial 101, [13, 20, 55], ⟨578, true, (323567/1000000)⟩⟩]
def state71 : List Endpoint := [⟨578, true, (323567/1000000)⟩, ⟨158, true, (481929/1000000)⟩, ⟨136, true, (73299/250000)⟩, ⟨357, true, (153583/500000)⟩, ⟨128, true, (487721/1000000)⟩, ⟨126, true, (332467/1000000)⟩, ⟨247, true, (29391/100000)⟩, ⟨18, true, (55713/125000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 55, [56, 19, 55], ⟨789, true, (73719/250000)⟩⟩, ⟨.polynomial 56, [10, 55], ⟨248, true, (34767/200000)⟩⟩, ⟨.polynomial 57, [9, 44], ⟨13, true, (43747/250000)⟩⟩, ⟨.polynomial 61, [31], ⟨135, false, (869519/1000000)⟩⟩, ⟨.polynomial 61, [40], ⟨345, false, (293511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [58, 69, 13, 20, 58], ⟨36, false, (19621/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [59, 70, 14, 21, 3, 2], ⟨136, false, (234027/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [56, 7, 32, 79, 60, 38], ⟨357, false, (549647/1000000)⟩⟩]
def state72 : List Endpoint := [⟨357, false, (549647/1000000)⟩, ⟨136, false, (234027/500000)⟩, ⟨36, false, (19621/40000)⟩, ⟨345, false, (293511/1000000)⟩, ⟨135, false, (869519/1000000)⟩, ⟨13, true, (43747/250000)⟩, ⟨248, true, (34767/200000)⟩, ⟨789, true, (73719/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 7, 32, 33, 42, 70, 69], ⟨457, true, (93611/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 39, 14, 77, 79, 74, 42], ⟨368, true, (61333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 37, 28, 16, 80, 75, 43], ⟨378, true, (37351/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [49, 71, 24, 79, 80, 38], ⟨146, true, (171167/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [56, 11, 79, 35, 10, 57], ⟨247, false, (235087/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [57, 12, 80, 36, 50, 42], ⟨479, true, (64849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [57, 2, 16, 31, 90, 49, 89], ⟨26, true, (11651/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [11, 31, 78, 18, 10, 54], ⟨457, false, (270191/1000000)⟩⟩]
def state73 : List Endpoint := [⟨457, false, (270191/1000000)⟩, ⟨26, true, (11651/62500)⟩, ⟨479, true, (64849/250000)⟩, ⟨247, false, (235087/500000)⟩, ⟨146, true, (171167/1000000)⟩, ⟨378, true, (37351/200000)⟩, ⟨368, true, (61333/500000)⟩, ⟨457, true, (93611/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨457, false, (270191/1000000)⟩, ⟨26, true, (11651/62500)⟩, ⟨479, true, (64849/250000)⟩, ⟨247, false, (235087/500000)⟩, ⟨146, true, (171167/1000000)⟩, ⟨378, true, (37351/200000)⟩, ⟨368, true, (61333/500000)⟩, ⟨457, true, (93611/500000)⟩, ⟨357, false, (549647/1000000)⟩, ⟨136, false, (234027/500000)⟩, ⟨36, false, (19621/40000)⟩, ⟨789, true, (73719/250000)⟩, ⟨578, true, (323567/1000000)⟩, ⟨158, true, (481929/1000000)⟩, ⟨136, true, (73299/250000)⟩, ⟨128, true, (487721/1000000)⟩, ⟨247, true, (29391/100000)⟩, ⟨18, true, (55713/125000)⟩, ⟨56, true, (29297/100000)⟩, ⟨34, true, (241393/500000)⟩, ⟨34, false, (99689/125000)⟩, ⟨68, true, (4317/20000)⟩, ⟨267, true, (10791/100000)⟩, ⟨567, true, (10697/100000)⟩, ⟨157, true, (107253/500000)⟩, ⟨367, true, (26799/250000)⟩, ⟨79, true, (28421/200000)⟩, ⟨345, true, (130481/1000000)⟩, ⟨478, true, (79201/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742927687/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 20, 22, 23, 24, 26, 27, 28, 29, 30, 32, 36, 40, 44, 48, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 23, 25, 51, 52, 49, 28], ⟨468, true, (130867/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 48, 26, 51, 54, 5], ⟨147, true, (2686/15625)⟩⟩, ⟨.polynomial 62, [59, 27], ⟨35, true, (353523/500000)⟩⟩, ⟨.polynomial 64, [25, 47], ⟨289, true, (8847/12500)⟩⟩, ⟨.polynomial 65, [27, 51], ⟨135, true, (35341/50000)⟩⟩, ⟨.polynomial 66, [6, 65, 60], ⟨24, true, (5819/15625)⟩⟩, ⟨.polynomial 68, [65, 64, 13], ⟨45, true, (186611/500000)⟩⟩, ⟨.polynomial 69, [67, 28, 6], ⟨48, true, (439717/1000000)⟩⟩]
def state74 : List Endpoint := [⟨48, true, (439717/1000000)⟩, ⟨45, true, (186611/500000)⟩, ⟨24, true, (5819/15625)⟩, ⟨135, true, (35341/50000)⟩, ⟨289, true, (8847/12500)⟩, ⟨35, true, (353523/500000)⟩, ⟨147, true, (2686/15625)⟩, ⟨468, true, (130867/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 70, [67, 34, 10], ⟨49, true, (494501/1000000)⟩⟩, ⟨.polynomial 75, [59, 14, 54], ⟨138, true, (74551/200000)⟩⟩, ⟨.polynomial 76, [58, 9, 54], ⟨478, true, (316867/1000000)⟩⟩, ⟨.polynomial 14, [38, 1, 63, 6, 44], ⟨358, true, (130487/1000000)⟩⟩, ⟨.polynomial 80, [68, 60, 67, 10, 15], ⟨146, true, (6851/40000)⟩⟩, ⟨.polynomial 106, [10, 62, 6, 1, 50], ⟨345, true, (130583/1000000)⟩⟩, ⟨.polynomial 83, [67, 61, 64, 1, 23], ⟨147, true, (6877/40000)⟩⟩, ⟨.polynomial 86, [74, 39, 73, 0, 15], ⟨17, true, (133009/1000000)⟩⟩]
def state75 : List Endpoint := [⟨17, true, (133009/1000000)⟩, ⟨147, true, (6877/40000)⟩, ⟨345, true, (130583/1000000)⟩, ⟨146, true, (6851/40000)⟩, ⟨358, true, (130487/1000000)⟩, ⟨478, true, (316867/1000000)⟩, ⟨138, true, (74551/200000)⟩, ⟨49, true, (494501/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 87, [75, 28, 74, 5, 16], ⟨78, true, (220437/1000000)⟩⟩, ⟨.polynomial 89, [28, 11, 13, 76, 71, 9, 55], ⟨278, true, (263381/1000000)⟩⟩, ⟨.polynomial 114, [69, 10, 24, 11, 6, 78, 38], ⟨568, true, (61949/500000)⟩⟩, ⟨.polynomial 90, [33, 78, 66, 38, 69, 79, 59], ⟨367, true, (53663/500000)⟩⟩, ⟨.polynomial 91, [64, 11, 31, 80, 63, 79, 59], ⟨679, true, (5449/50000)⟩⟩, ⟨.polynomial 32, [18, 68, 72, 5, 39, 71, 31], ⟨157, true, (214813/1000000)⟩⟩, ⟨.polynomial 93, [19, 68, 73, 39, 40, 12, 52], ⟨36, true, (131749/500000)⟩⟩, ⟨.polynomial 94, [41, 68, 80, 36, 81, 69, 59], ⟨567, true, (13399/125000)⟩⟩]
def state76 : List Endpoint := [⟨567, true, (13399/125000)⟩, ⟨36, true, (131749/500000)⟩, ⟨157, true, (214813/1000000)⟩, ⟨679, true, (5449/50000)⟩, ⟨367, true, (53663/500000)⟩, ⟨568, true, (61949/500000)⟩, ⟨278, true, (263381/1000000)⟩, ⟨78, true, (220437/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨567, true, (13399/125000)⟩, ⟨36, true, (131749/500000)⟩, ⟨157, true, (214813/1000000)⟩, ⟨679, true, (5449/50000)⟩, ⟨367, true, (53663/500000)⟩, ⟨568, true, (61949/500000)⟩, ⟨278, true, (263381/1000000)⟩, ⟨78, true, (220437/1000000)⟩, ⟨17, true, (133009/1000000)⟩, ⟨147, true, (6877/40000)⟩, ⟨345, true, (130583/1000000)⟩, ⟨358, true, (130487/1000000)⟩, ⟨478, true, (316867/1000000)⟩, ⟨45, true, (186611/500000)⟩, ⟨135, true, (35341/50000)⟩, ⟨468, true, (130867/1000000)⟩, ⟨457, false, (270191/1000000)⟩, ⟨247, false, (235087/500000)⟩, ⟨128, true, (487721/1000000)⟩, ⟨247, true, (29391/100000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77980428332669/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38811760783279/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 23, 24, 27, 39, 40, 53, 55, 56, 58, 59, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 95, [40, 30, 33, 18, 19, 31, 21], ⟨267, true, (108023/1000000)⟩⟩, ⟨.polynomial 96, [14, 30, 44, 16, 45, 6, 17], ⟨68, true, (216153/1000000)⟩⟩, ⟨.polynomial 43, [47, 0, 17], ⟨48, true, (22001/50000)⟩⟩, ⟨.polynomial 44, [46, 45, 3], ⟨56, true, (36649/125000)⟩⟩, ⟨.polynomial 45, [12, 11, 34], ⟨18, true, (223223/500000)⟩⟩, ⟨.polynomial 100, [41, 9, 5], ⟨357, true, (153759/500000)⟩⟩, ⟨.polynomial 101, [6, 11, 35], ⟨578, true, (32409/100000)⟩⟩, ⟨.polynomial 55, [36, 10, 35], ⟨789, true, (14749/50000)⟩⟩]
def state77 : List Endpoint := [⟨789, true, (14749/50000)⟩, ⟨578, true, (32409/100000)⟩, ⟨357, true, (153759/500000)⟩, ⟨18, true, (223223/500000)⟩, ⟨56, true, (36649/125000)⟩, ⟨48, true, (22001/50000)⟩, ⟨68, true, (216153/1000000)⟩, ⟨267, true, (108023/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 56, [5, 35], ⟨248, true, (8699/50000)⟩⟩, ⟨.polynomial 57, [4, 31], ⟨13, true, (2191/12500)⟩⟩, ⟨.polynomial 61, [20], ⟨135, false, (869417/1000000)⟩⟩, ⟨.polynomial 61, [25], ⟨345, false, (14659/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [38, 48, 8, 13, 2, 1], ⟨136, false, (233873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [38, 6, 20, 56, 39, 24], ⟨357, false, (137303/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [31, 47, 13, 54, 55, 23], ⟨146, true, (171279/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [38, 7, 54, 21, 6, 39], ⟨247, false, (235027/500000)⟩⟩]
def state78 : List Endpoint := [⟨247, false, (235027/500000)⟩, ⟨146, true, (171279/1000000)⟩, ⟨357, false, (137303/250000)⟩, ⟨136, false, (233873/500000)⟩, ⟨345, false, (14659/50000)⟩, ⟨135, false, (869417/1000000)⟩, ⟨13, true, (2191/12500)⟩, ⟨248, true, (8699/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨247, false, (235027/500000)⟩, ⟨146, true, (171279/1000000)⟩, ⟨357, false, (137303/250000)⟩, ⟨136, false, (233873/500000)⟩, ⟨345, false, (14659/50000)⟩, ⟨135, false, (869417/1000000)⟩, ⟨578, true, (32409/100000)⟩, ⟨357, true, (153759/500000)⟩, ⟨267, true, (108023/1000000)⟩, ⟨567, true, (13399/125000)⟩, ⟨157, true, (214813/1000000)⟩, ⟨367, true, (53663/500000)⟩, ⟨478, true, (316867/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 9, 10, 15, 16, 18, 20, 28, 36, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [5, 10, 19, 7, 4, 13], ⟨457, false, (270101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 10, 12, 21, 22, 19, 13], ⟨468, true, (32727/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 18, 13, 21, 24, 3], ⟨147, true, (172039/1000000)⟩⟩, ⟨.polynomial 62, [28, 14], ⟨35, true, (88397/125000)⟩⟩, ⟨.polynomial 64, [12, 18], ⟨289, true, (707873/1000000)⟩⟩, ⟨.polynomial 65, [14, 21], ⟨135, true, (353521/500000)⟩⟩, ⟨.polynomial 76, [23, 4, 20], ⟨478, true, (79227/250000)⟩⟩, ⟨.polynomial 80, [31, 24, 30, 4, 7], ⟨146, true, (34269/200000)⟩⟩]
def state79 : List Endpoint := [⟨146, true, (34269/200000)⟩, ⟨478, true, (79227/250000)⟩, ⟨135, true, (353521/500000)⟩, ⟨289, true, (707873/1000000)⟩, ⟨35, true, (88397/125000)⟩, ⟨147, true, (172039/1000000)⟩, ⟨468, true, (32727/250000)⟩, ⟨457, false, (270101/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 83, [30, 24, 27, 0, 11], ⟨147, true, (43013/250000)⟩⟩, ⟨.polynomial 86, [36, 19, 35, 0, 8], ⟨17, true, (133203/1000000)⟩⟩, ⟨.polynomial 87, [37, 16, 36, 3, 9], ⟨78, true, (44141/200000)⟩⟩, ⟨.polynomial 45, [1, 0, 26], ⟨18, true, (111727/250000)⟩⟩]
def state80 : List Endpoint := [⟨18, true, (111727/250000)⟩, ⟨78, true, (44141/200000)⟩, ⟨17, true, (133203/1000000)⟩, ⟨147, true, (43013/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-88397/125000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-111727/250000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-707873/1000000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-353521/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (88397/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((88397/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (111727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((111727/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (707873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((707873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (353521/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((353521/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(429587/1000000)), ((31/251),(422619/1000000)), ((579659/1000000),(220/251)), ((281869/500000),(220/251)), ((23177/40000),(220/251)), ((570413/1000000),(220/251)), ((115879/250000),(156699/200000)), ((339831/1000000),(343373/500000)), ((43301/200000),(134121/250000)), ((172101/500000),(344091/500000)), ((415689/500000),1), ((31/251),(218131/500000)), ((31/251),(42093/100000)), ((163501/200000),1)]

def cutGroup0 : List Cut := [⟨0,2,true,(579639/1000000)⟩, ⟨1,0,false,(429587/1000000)⟩, ⟨1,5,true,(570413/1000000)⟩, ⟨2,1,false,(422619/1000000)⟩, ⟨2,10,true,(415689/500000)⟩, ⟨3,4,true,(23177/40000)⟩, ⟨0,2,true,(579659/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  exact coordinate_bounds p hbox hs hstate80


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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmpppmmp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpppmmpp
